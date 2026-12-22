module

public import CountingColoring.OperationCount

/-!
# Tabulation and weighted execution of the rational recursion

Rows with distinct reveal orders can share a child. A table is built only
on reachable prefixes, once per distinct tuple (cell, sites, next, color).
Charges are in the explicit dense-tableau model described below. Returning
the charge alongside the interval is for analysis and can be erased.
-/

@[expose] public section
namespace CountingColoring.Memo
open Finset Complexity

variable {n q : ℕ} {S : Finset (Fin n)}

abbrev Input (S : Finset (Fin n)) (q : ℕ) := FM.Data (S → Fin q) S (Fin q)
abbrev Result := (ℚ × ℚ) × ℕ
abbrev Table (S : Finset (Fin n)) (q : ℕ) := List (Index S q × Result)

def keys (D : Input S q) : List (Index S q) :=
  ((D.prefixes (Exec.order S) (List.finRange q) D.sites.card).flatMap fun z =>
    (Exec.order S).flatMap fun i =>
      (List.finRange q).map fun c => (z.1,z.2,i,c)).dedup

theorem keys_nodup (D : Input S q) : (keys D).Nodup := List.nodup_dedup _

theorem keys_iff (D : Input S q) (u : Index S q) :
    u ∈ keys D ↔ Sphere.Prefix D.coord D.states D.sites u.1 u.2.1 := by
  obtain ⟨s,J,i,c⟩ := u
  rw [keys,List.mem_dedup]
  constructor
  · intro h
    obtain ⟨⟨s',J'⟩,he,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨i',_,hc⟩ := List.mem_flatMap.mp hi
    obtain ⟨c',_,h⟩ := List.mem_map.mp hc
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,_,_⟩ := h
    exact D.mem_sound _ _ he
  intro hp
  exact List.mem_flatMap.mpr ⟨(s,J),
    D.mem_complete _ _ (Exec.order_mem S) List.mem_finRange hp _ (by omega),
    List.mem_flatMap.mpr ⟨i,Exec.order_mem _ _,List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩⟩⟩

def tabulate (D : Input S q) (f : Index S q → Result) : Table S q :=
  (keys D).map fun u => (u,f u)

def read (tbl : Table S q) (u : Index S q) : ℚ × ℚ :=
  ((tbl.lookup u).getD ((0,0),0)).1

theorem read_tabulate (D : Input S q) (f : Index S q → Result) (u : Index S q)
    (hu : u ∈ keys D) : read (tabulate D f) u = (f u).1 := by
  unfold tabulate
  suffices h : ∀ l : List (Index S q), u ∈ l → read (l.map (fun j => (j,f j))) u = (f u).1 from
    h _ hu
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro ha
    by_cases he : u = a
    · simp [read,he]
    simpa only [read,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr he] using
      ih ((List.mem_cons.mp ha).resolve_left he)

def withTable (D : Input S q) (tbl : Table S q) : Input S q :=
  { D with l := fun s J i c => (read tbl (s,J,i,c)).1
           u := fun s J i c => (read tbl (s,J,i,c)).2 }

def subcost (tbl : Table S q) := (tbl.map fun x => x.2.2).sum

theorem subcost_eq (D : Input S q) (f : Index S q → Result) :
    subcost (tabulate D f) = ∑ u ∈ (keys D).toFinset, (f u).2 := by
  rw [subcost,tabulate,List.map_map,List.sum_toFinset _ (keys_nodup D)]
  rfl

/-- The model charges a graph scan and a rational operation in blocks.
A graph block allows four nested scans over vertices, e.g. two vertices,
a scan for a pin, and a lookup in an assignment. The arithmetic block
charges cubic bit cost, including reduction of a fraction. A fourth factor allows a linear
number of iterations such as the search for the depth. -/
def block (n b : ℕ) := (n+1)^4 * (b+1)^4

/-- Upper allocation per local call. The terms account for BFS and pins,
local tests of candidate assignments in the interior and sphere, generating
and deduplicating variables and prefix keys, building the tableau by linear
lookup in the table, and the arithmetic elimination passes. The final
term also charges full replay of the tree of coefficient reads at each
elimination operation, including rebuilding any local leaf coefficient.
This allows either a dense implementation or a functional row. -/
def units (q D k m u v p r o : ℕ) :=
  let candidates := q^u
  let table := p*m*q
  32*(1+q+D+k) +
    16*(v+1)*(candidates+1)^2*(u+1)^2 +
    16*(v+1)^2*(m+1)^2 +
    16*(table+1)^2*(v+1)*(m+1) +
    16*(r+1)*(v+2)*(table+1)*(v+1)*(m+1) +
    16*o*5^v*(table+1)*(v+1)*(m+1)*(candidates+1)^2*(u+1)^2

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q} (A : Program G L)

def shellInput (R : Exec.Raw n q) := Exec.data A R (fun _ => (0,0))

def sub (R : Exec.Raw n q) (u : Index (A.S R.r) q) :=
  Exec.child R (A.S R.r) u.1 u.2.1 u.2.2.1 u.2.2.2

def solve (k b : ℕ) (R : Exec.Raw n q) (tbl : Table (A.S R.r) q) : Result :=
  let D := withTable (shellInput A R) tbl
  let V := Exec.vars (A.hs.trans_le A.hq) (A.S R.r)
  let is := Exec.order (A.S R.r)
  let cs := List.finRange q
  let rows := D.rows is cs
  let z := FM.solve V rows
  let cost := units q A.D k (A.S R.r).card (A.U R.r ∪ A.S R.r).card V.length
    (D.prefixes is cs D.sites.card).length rows.length (FM.ops V rows)
  ((max A.ratBase.1 z.1,min A.ratBase.2 z.2),cost*block n b + subcost tbl)

def run (k b : ℕ) : ℕ → Exec.Raw n q → Result
  | d,R =>
    let small := 32*(1+q+A.D+k)*block n b
    if Local.active G L R.P R.σ R.r R.a then
      match d with
      | 0 => (A.ratBase,small)
      | d+1 =>
        let f := fun u => run k b d (sub A R u)
        solve A k b R (tabulate (shellInput A R) f)
    else
      let x : ℚ := if R.r ∈ R.P ∧ R.σ R.r = R.a then 1 else 0
      ((x,x),small)

theorem table_rows (R : Exec.Raw n q) (p : Exec.Raw n q → Result) :
    (withTable (shellInput A R)
      (tabulate (shellInput A R) (fun u => p (sub A R u)))).rows
        (Exec.order (A.S R.r)) (List.finRange q) =
    (Exec.data A R (fun t => (p t).1)).rows (Exec.order (A.S R.r)) (List.finRange q) := by
  refine FM.Data.rows_ext _ _ _ _ ?_ ?_ ?_ ?_ ?_ <;> try rfl
  intro s J hp i c
  have he := read_tabulate (shellInput A R) (fun u => p (sub A R u))
    (s,J,i,c) ((keys_iff _ _).mpr hp)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem run_eq (k b d : ℕ) (R : Exec.Raw n q) :
    (run A k b d R).1 = Exec.run A d R := by
  induction d generalizing R with
  | zero =>
    rw [run,Exec.run]
    split <;> rfl
  | succ d ih =>
    rw [run,Exec.run]
    split
    · simp only [solve,table_rows,Exec.optimize,FM.Data.optimize,ih]
    rfl

end CountingColoring.Memo
