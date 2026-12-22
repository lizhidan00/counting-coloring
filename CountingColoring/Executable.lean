module

public import CountingColoring.LocalEnumeration
public import CountingColoring.RationalSearch
public import CountingColoring.Greedy
public import Mathlib.Data.Finset.Sort

/-!
# Executable graph recursion

Partial assignments store arbitrary values on unpinned sites. No witness
extension is computed for child queries. The code reads the values of
revealed coordinates from the current cell, where they are constant.
-/

@[expose] public section
namespace CountingColoring
open Finset

namespace FM.Data

variable {Ω I C : Type} [DecidableEq Ω] [DecidableEq I] [DecidableEq C]

theorem rows_ext (A B : Data Ω I C) (is : List I) (cs : List C)
    (hs : A.states = B.states) (hj : A.sites = B.sites) (he : A.coord = B.coord)
    (hf : A.f = B.f)
    (h : ∀ s J, Sphere.Prefix B.coord B.states B.sites s J → ∀ i c,
      A.l s J i c = B.l s J i c ∧ A.u s J i c = B.u s J i c) :
    A.rows is cs = B.rows is cs := by
  have hpre (d : ℕ) : A.prefixes is cs d = B.prefixes is cs d := by
    induction d with
    | zero => simp only [prefixes,hs,hj]
    | succ d ih => simp only [prefixes,ih,he]
  rw [rows,rows,hpre,hj]
  congr 1
  · rw [baseRows,baseRows,hs,hf]
  apply List.flatMap_congr
  rintro ⟨s,J⟩ hz
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro c _
  obtain ⟨hl,hu⟩ := h s J (B.mem_sound is cs hz) i c
  simp only [pair,he,hl,hu]

end FM.Data

namespace Exec

variable {n q : ℕ} {ι : Type} [DecidableEq ι]

def functions (hq : 0 < q) : List ι → List (ι → Fin q)
  | [] => [fun _ => ⟨0,hq⟩]
  | i::is => (functions hq is).flatMap fun f =>
      (List.finRange q).map fun c => Function.update f i c

theorem functions_complete (hq : 0 < q) (is : List ι) (f : ι → Fin q) :
    ∃ g ∈ functions hq is, ∀ i ∈ is, g i = f i := by
  induction is with
  | nil => exact ⟨_,List.mem_singleton_self _,fun i hi => False.elim (List.not_mem_nil hi)⟩
  | cons i is ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨Function.update g i (f i),List.mem_flatMap.mpr ⟨g,hg,
      List.mem_map.mpr ⟨f i,List.mem_finRange _,rfl⟩⟩,?_⟩
    intro j hj
    by_cases h : j = i
    · simp [h]
    rw [Function.update_of_ne h]
    exact he j ((List.mem_cons.mp hj).resolve_left h)

def order (S : Finset (Fin n)) := (univ : Finset S).sort (· ≤ ·)

theorem order_mem (S : Finset (Fin n)) (i : S) : i ∈ order S :=
  (mem_sort _).mpr (mem_univ _)

def vars (hq : 0 < q) (S : Finset (Fin n)) := (functions hq (order S)).dedup

theorem vars_all (hq : 0 < q) (S : Finset (Fin n)) : (vars hq S).toFinset = univ := by
  ext f
  obtain ⟨g,hg,he⟩ := functions_complete hq (order S) f
  have hgf : g = f := funext fun i => he i (order_mem S i)
  rw [← hgf]
  exact iff_of_true (List.mem_toFinset.mpr (List.mem_dedup.mpr hg)) (mem_univ _)

structure Raw (n q : ℕ) where
  P : Finset (Fin n)
  σ : Coloring n q
  r : Fin n
  a : Fin q

def child (R : Raw n q) (S : Finset (Fin n)) (T : Finset (S → Fin q))
    (J : Finset S) (i : S) (c : Fin q) : Raw n q :=
  if h : T.Nonempty then
    let σ := fun j => if hj : j ∈ S then
        if (⟨j,hj⟩ : S) ∈ J then R.σ j
        else (T.image fun ξ => ξ ⟨j,hj⟩).min' (h.image _)
      else R.σ j
    ⟨R.P ∪ Pins.extra S J,σ,i.val,c⟩
  else R

variable {G : SimpleGraph (Fin n)} {L : Lists n q}

def Match (R : Raw n q) (Q : Query G L) : Prop :=
  R.P = Q.pins ∧ R.r = Q.r ∧ R.a = Q.a ∧ ∀ i ∈ R.P, R.σ i = Q.σ i

theorem child_match {R : Raw n q} {Q : Query G L} (hm : Match R Q)
    (S : Finset (Fin n)) {T : Finset (S → Fin q)} {J : Finset S}
    (hp : Sphere.Prefix (fun ξ i => ξ i) (Separation.states G Q.lists S) univ T J)
    (i : S) (c : Fin q) :
    Match (child R S T J i c) (Q.next S T J i c) := by
  unfold child Query.next
  by_cases ht : T.Nonempty
  · rw [dite_eq_left ht,dite_eq_left (And.intro hp ht)]
    let e := Pins.child G L Q.pins Q.σ S hp ht
    let τ := e.choose
    have hτ : τ ∈ Separation.selected G Q.lists S T := by
      change τ ∈ Separation.selected G (Pins.restrict L Q.pins Q.σ) S T
      rw [← e.choose_spec.2]
      exact (Pins.mem_restrict _ _ _ _).mpr ⟨e.choose_spec.1,fun _ _ => rfl⟩
    obtain ⟨hv,hw⟩ := mem_filter.mp hτ
    have ha := ((Pins.mem_restrict G L Q.pins Q.σ).mp hv).2
    refine ⟨congrArg (· ∪ Pins.extra S J) hm.1, rfl,rfl,?_⟩
    intro j hj
    have old (hn : j ∉ Pins.extra S J) : R.σ j = τ j := by
      have h := (mem_union.mp hj).resolve_right hn
      exact (hm.2.2.2 j h).trans (ha j (hm.1 ▸ h)).symm
    dsimp only
    split
    · rename_i hjS
      split
      · rename_i hk
        exact old (fun h => Pins.mem_extra.mp h hk)
      rename_i hk
      obtain ⟨ξ,hξ,he⟩ := mem_image.mp
        (min'_mem (T.image fun x => x ⟨j,hjS⟩) (ht.image _))
      rw [← he]
      exact (Pins.prefix_iff hp _ hw _ (Separation.prefix_subset G Q.lists S hp hξ)).mp
        hξ ⟨j,hjS⟩ hk
    rename_i hs
    apply old
    intro h
    obtain ⟨a,_,he⟩ := mem_image.mp h
    exact hs (he ▸ a.property)
  rw [dite_eq_right ht,dite_eq_right (show ¬ (_ ∧ T.Nonempty) from fun h => ht h.2)]
  exact hm

variable [DecidableRel G.Adj] (A : Program G L)

def data (R : Raw n q) (prev : Raw n q → ℚ × ℚ) :
    FM.Data (A.S R.r → Fin q) (A.S R.r) (Fin q) where
  states := Local.choices G L R.P R.σ (A.S R.r)
  sites := univ
  coord ξ i := ξ i
  f := Local.score G L R.P R.σ (A.U R.r) (A.S R.r) R.r (A.inside _) R.a
  l s J i c := (prev (child R (A.S R.r) s J i c)).1
  u s J i c := (prev (child R (A.S R.r) s J i c)).2

def optimize (R : Raw n q) (prev : Raw n q → ℚ × ℚ) :=
  (data A R prev).optimize (order (A.S R.r)) (List.finRange q)
    (vars (A.hs.trans_le A.hq) (A.S R.r))

def run : ℕ → Raw n q → ℚ × ℚ
  | d, R =>
    if Local.active G L R.P R.σ R.r R.a then
      match d with
      | 0 => A.ratBase
      | d+1 =>
        let v := optimize A R (run d)
        (max A.ratBase.1 v.1, min A.ratBase.2 v.2)
    else
      let x : ℚ := if R.r ∈ R.P ∧ R.σ R.r = R.a then 1 else 0
      (x,x)

omit [DecidableRel G.Adj] in
theorem restrict_eq {σ : Coloring n q} (Q : Query G L)
    (h : ∀ i ∈ Q.pins, σ i = Q.σ i) :
    Pins.restrict L Q.pins σ = Q.lists := by
  funext i
  unfold Query.lists Pins.restrict
  split
  · rw [h i (by assumption)]
  rfl

omit [DecidableRel G.Adj] in
theorem fixed {σ : Coloring n q} (Q : Query G L)
    (h : ∀ i ∈ Q.pins, σ i = Q.σ i) :
    (if Q.r ∈ Q.pins ∧ σ Q.r = Q.a then (1 : ℚ) else 0) = Program.ratFixed Q := by
  unfold Program.ratFixed
  by_cases hr : Q.r ∈ Q.pins
  · rw [h Q.r hr]
  simp [hr]

include A in
theorem active_iff {σ : Coloring n q} (Q : Query G L)
    (h : ∀ i ∈ Q.pins, σ i = Q.σ i) :
    Local.active G L Q.pins σ Q.r Q.a ↔ Q.Active := by
  rw [Local.active_iff _ _ _ _ A.site_slack,restrict_eq Q h]
  rfl

theorem optimize_eq {σ : Coloring n q} (Q : Query G L)
    (h : ∀ i ∈ Q.pins, σ i = Q.σ i) (ha : Q.Active) (d : ℕ)
    (ih : ∀ R Q, Match R Q → run A d R = A.runRat d Q) :
    optimize A ⟨Q.pins,σ,Q.r,Q.a⟩ (run A d) = A.ratOpt Q (A.runRat d) := by
  let R : Raw n q := ⟨Q.pins,σ,Q.r,Q.a⟩
  let B := A.ratData Q (A.runRat d)
  let S := A.S Q.r
  let hq := A.hs.trans_le A.hq
  have e₁ : (data A R (run A d)).states = B.states := by
    dsimp only [R,data,B,Program.ratData]
    rw [Local.choices_eq _ _ _ _ _ A.site_slack,restrict_eq Q h]
  have e₂ : (data A R (run A d)).f = B.f := by
    funext ξ
    change Local.score G L Q.pins σ (A.U Q.r) (A.S Q.r) Q.r (A.inside _) Q.a ξ = _
    rw [Local.score,Local.choices_eq _ _ _ _ _ A.site_slack,
      Local.completions_eq _ _ _ _ _ _ A.site_slack,restrict_eq Q h]
    dsimp only
    rw [filter_image]
    rfl
  have er := FM.Data.rows_ext (data A R (run A d)) B (order S) (List.finRange q)
    e₁ rfl rfl e₂ (by
      intro s J hp i c
      have he := ih _ _ (child_match (R := R) (Q := Q) ⟨rfl,rfl,rfl,h⟩ S hp i c)
      exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩)
  let T := A.call Q ha (A.run d)
  let e : T.Encoding := {
    f := B.f
    l := B.l
    u := B.u
    hf := by
      intro j
      change ((A.ratData Q (A.runRat d)).f j : ℝ) =
        Separation.extend (A.S Q.r) (Separation.states G Q.lists (A.S Q.r))
          (Separation.rooted G Q.lists (A.U Q.r) (A.S Q.r) Q.r Q.a /
            Separation.inside G Q.lists (A.U Q.r) (A.S Q.r)) j
      simp only [Program.ratData,Separation.extend]
      split <;> simp only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
      rfl
    hl := fun s J i c => (A.runRat_cast (Q.next _ s J i c) d).1
    hu := fun s J i c => (A.runRat_cast (Q.next _ s J i c) d).2 }
  have he := @Node.Encoding.optimize_extrema T e
    (inferInstance : DecidableEq (S → Fin q)) (inferInstance : Fintype (S → Fin q))
    (vars hq S) (order S) (List.finRange q) (List.nodup_dedup (functions hq (order S)))
    (vars_all hq S) (order_mem S) (List.mem_finRange)
    (A.call_nonempty Q ha d)
  have ht := A.ratOpt_cast Q ha d (fun x => A.runRat_cast x d)
  change FM.solve (vars hq S) ((data A R (run A d)).rows (order S) (List.finRange q)) = _
  rw [er]
  exact Prod.ext (Rat.cast_inj.mp (he.1.trans ht.1.symm))
    (Rat.cast_inj.mp (he.2.trans ht.2.symm))

theorem run_eq (d : ℕ) : ∀ R Q, Match R Q → run A d R = A.runRat d Q := by
  induction d with
  | zero =>
    rintro ⟨P,σ,r,a⟩ Q ⟨hP,hr,ha,h⟩
    dsimp only at hP hr ha h
    subst P r a
    rw [run,Program.runRat]
    by_cases he : Q.Active
    · simp only [ite_eq_left he,ite_eq_left ((active_iff A Q h).mpr he)]
    simp only [ite_eq_right he,ite_eq_right (mt (active_iff A Q h).mp he),fixed Q h]
  | succ d ih =>
    rintro ⟨P,σ,r,a⟩ Q ⟨hP,hr,ha,h⟩
    dsimp only at hP hr ha h
    subst P r a
    rw [run,Program.runRat]
    by_cases he : Q.Active
    · simp only [ite_eq_left he,ite_eq_left ((active_iff A Q h).mpr he),optimize_eq A Q h he d ih]
    simp only [ite_eq_right he,ite_eq_right (mt (active_iff A Q h).mp he),fixed Q h]

def seq (σ : Coloring n q) (d i : ℕ) : ℚ × ℚ :=
  if hi : i < n then
    run A d ⟨univ.filter (fun j => j.val < i),σ,⟨i,hi⟩,σ ⟨i,hi⟩⟩
  else (1,1)

theorem seq_eq {σ : Coloring n q} (legal : σ ∈ solutions G L) (d i : ℕ) :
    seq A σ d i = A.ratIntervals legal d i := by
  rw [seq,Program.ratIntervals]
  split
  · exact run_eq A _ _ _ ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  rfl

variable {D : ℕ} {δ : ℚ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)

def interval (k : ℕ) : ℚ × ℚ :=
  let v := seq (Adaptive.program G hd hq k)
    (Greedy.witness G ((Nat.zero_le D).trans_lt hq)) (Adaptive.depthRat n D q hδ)
  (1 / ∏ i ∈ range n, (v i).2, 1 / ∏ i ∈ range n, (v i).1)

theorem interval_eq :
    interval G hd hq hδ =
      Adaptive.countPair G hd hq (Greedy.witness_valid G hd hq) hδ := by
  funext k
  unfold interval Adaptive.countPair Program.ratLower Program.ratUpper
  simp only [seq_eq _ (Greedy.witness_valid G hd hq)]

include hδ' in
theorem exists_test :
    ∃ k, (interval G hd hq hδ k).2 ≤ (1+δ) * (interval G hd hq hδ k).1 := by
  rw [interval_eq]
  exact Adaptive.search_exists _ _ _ _ _ hδ'

def index : ℕ :=
  Adaptive.search δ (interval G hd hq hδ) (exists_test G hd hq hδ hδ')

/-- Executable estimator for proper colorings. Proof arguments are erased. -/
def estimate : ℚ := (interval G hd hq hδ (index G hd hq hδ hδ')).2

theorem index_eq : index G hd hq hδ hδ' =
    Adaptive.searchIndex G hd hq (Greedy.witness_valid G hd hq) hδ hδ' := by
  unfold index Adaptive.searchIndex
  exact congrArg (fun x : {v : ℕ → ℚ × ℚ // ∃ k, (v k).2 ≤ (1+δ) * (v k).1} =>
    Adaptive.search δ x.1 x.2)
    (Subtype.ext (interval_eq G hd hq hδ) :
      (⟨interval G hd hq hδ,exists_test G hd hq hδ hδ'⟩ :
        {v : ℕ → ℚ × ℚ // ∃ k, (v k).2 ≤ (1+δ) * (v k).1}) =
      ⟨Adaptive.countPair G hd hq (Greedy.witness_valid G hd hq) hδ,
        Adaptive.search_exists G hd hq (Greedy.witness_valid G hd hq) hδ hδ'⟩)

theorem estimate_eq : estimate G hd hq hδ hδ' =
    Adaptive.answer G hd hq (Greedy.witness_valid G hd hq) hδ hδ' := by
  rw [estimate,index_eq,interval_eq]
  rfl

theorem correct :
    index G hd hq hδ hδ' ≤ n ∧
    ((solutions G (Adaptive.full n q)).card : ℚ) ≤ estimate G hd hq hδ hδ' ∧
    estimate G hd hq hδ hδ' ≤ (1+δ) * (solutions G (Adaptive.full n q)).card := by
  rw [estimate_eq,index_eq]
  exact Adaptive.answer_correct G hd hq (Greedy.witness_valid G hd hq) hδ hδ'

end Exec
end CountingColoring
