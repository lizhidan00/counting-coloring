module

public import CountingColoring.Adaptive
public import CountingColoring.RationalNode

/-!
# A rational realization of the interval recursion

The bounds and the LP steps use rational arithmetic. The query interface
still uses the mathematical witness and set operations of Program. Equality
is established at every depth, for all queries and both endpoints.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Program
open Finset Separation Classical

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {L : Lists n q}
    [DecidableRel G.Adj] (A : Program G L) (Q : Query G L)

def ratBase : ℚ × ℚ :=
  ((1/q : ℚ) * (A.s/(A.s+1) : ℚ)^A.D, 1/A.s)

def ratData (prev : Query G L → ℚ × ℚ) :
    FM.Data (A.S Q.r → Fin q) (A.S Q.r) (Fin q) where
  states := states G Q.lists (A.S Q.r)
  sites := univ
  coord ξ i := ξ i
  f ξ :=
    if ξ ∈ states G Q.lists (A.S Q.r) then
      let Z := fiber G Q.lists (A.S Q.r) ξ
      (((pinned Z Q.r Q.a).image (part (A.U Q.r))).card : ℚ) /
        (Z.image (part (A.U Q.r))).card
    else 1
  l s J i c := (prev (Q.next (A.S Q.r) s J i c)).1
  u s J i c := (prev (Q.next (A.S Q.r) s J i c)).2

def ratOpt (prev : Query G L → ℚ × ℚ) :=
  (A.ratData Q prev).optimize univ.toList univ.toList univ.toList

/-- An inactive query is either impossible, or its site has been fixed
and its color matches the pin. -/
def ratFixed (Q : Query G L) : ℚ :=
  if Q.r ∈ Q.pins ∧ Q.σ Q.r = Q.a then 1 else 0

omit [DecidableRel G.Adj] in
lemma ratFixed_cast (h : ¬ Q.Active) : (ratFixed Q : ℝ) = Q.prob := by
  unfold ratFixed
  split
  · rename_i hm
    obtain ⟨x, hx⟩ := Q.live
    have he : pinned (solutions G Q.lists) Q.r Q.a = solutions G Q.lists := by
      apply filter_true_of_mem
      intro y hy
      exact (((Pins.mem_restrict G L Q.pins Q.σ).mp hy).2 _ hm.1).trans hm.2
    rw [Query.prob, he, div_self (Nat.cast_ne_zero.mpr (card_pos.mpr Q.live).ne'), Rat.cast_one]
  rename_i hn
  have hem : pinned (solutions G Q.lists) Q.r Q.a = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨x,hx⟩
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hr : Q.r ∈ Q.pins := by by_contra hf; exact h ⟨hf,x,hx,he⟩
    exact hn ⟨hr, (((Pins.mem_restrict G L Q.pins Q.σ).mp hx).2 _ hr).symm.trans he⟩
  simp [Query.prob, hem]

def runRat : ℕ → Query G L → ℚ × ℚ
  | 0, Q => if Q.Active then A.ratBase else (ratFixed Q,ratFixed Q)
  | d+1, Q =>
    if Q.Active then
      let v := A.ratOpt Q (runRat d)
      (max A.ratBase.1 v.1, min A.ratBase.2 v.2)
    else (ratFixed Q,ratFixed Q)

/-- The true feasible vector exists at each LP invoked by the recursion. -/
theorem call_nonempty (h : Q.Active) (d : ℕ) :
    (A.call Q h (A.run d)).values.Nonempty := by
  refine ⟨_, Node.mem_values _ ?_⟩
  intro Z J hp ht i _ c
  have eq := node_child G Q.lists _ _ Q.live (A.sep Q.r) (A.positive Q h)
    (fun Z J i c => (A.run d (Q.next (A.S Q.r) Z J i c)).1)
    (fun Z J i c => (A.run d (Q.next (A.S Q.r) Z J i c)).2)
    (prefix_subset G Q.lists (A.S Q.r) hp) i c
  have ht' := (A.run_trace (Q.next (A.S Q.r) Z J i c) (fun h : A.Good => h) d).enclosure
  rw [Q.next_prob (A.S Q.r) hp ht i c, ← eq] at ht'
  exact ht'

theorem ratOpt_cast (h : Q.Active) (d : ℕ)
    (ih : ∀ R, ((A.runRat d R).1 : ℝ) = (A.run d R).1 ∧
      ((A.runRat d R).2 : ℝ) = (A.run d R).2) :
    ((A.ratOpt Q (A.runRat d)).1 : ℝ) = sInf (A.call Q h (A.run d)).values ∧
    ((A.ratOpt Q (A.runRat d)).2 : ℝ) = sSup (A.call Q h (A.run d)).values := by
  let T := A.call Q h (A.run d)
  let Z := A.ratData Q (A.runRat d)
  let e : T.Encoding := {
    f := Z.f
    l := Z.l
    u := Z.u
    hf := by
      intro j
      change ((A.ratData Q (A.runRat d)).f j : ℝ) =
        extend (A.S Q.r) (states G Q.lists (A.S Q.r))
          (rooted G Q.lists (A.U Q.r) (A.S Q.r) Q.r Q.a /
            Separation.inside G Q.lists (A.U Q.r) (A.S Q.r)) j
      simp only [ratData,extend]
      split <;> simp only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
      rfl
    hl := fun s J i c => (ih (Q.next _ s J i c)).1
    hu := fun s J i c => (ih (Q.next _ s J i c)).2 }
  exact @Node.Encoding.optimize_extrema T e
    (inferInstance : DecidableEq (A.S Q.r → Fin q))
    (inferInstance : Fintype (A.S Q.r → Fin q))
    (univ : Finset (A.S Q.r → Fin q)).toList (univ : Finset (A.S Q.r)).toList
    (univ : Finset (Fin q)).toList (nodup_toList _)
    (toList_toFinset (univ : Finset (A.S Q.r → Fin q)))
    (fun i => mem_toList.mpr (mem_univ (α := A.S Q.r) i))
    (fun c => mem_toList.mpr (mem_univ (α := Fin q) c))
    (A.call_nonempty Q h d)

theorem runRat_cast (d : ℕ) :
    ((A.runRat d Q).1 : ℝ) = (A.run d Q).1 ∧
    ((A.runRat d Q).2 : ℝ) = (A.run d Q).2 := by
  have hbase : (A.ratBase.1 : ℝ) = A.b ∧ (A.ratBase.2 : ℝ) = A.top := by
    simp [ratBase,b,top]
  induction d generalizing Q with
  | zero =>
    rw [runRat,run]
    by_cases h : Q.Active
    · simpa only [ite_eq_left h] using hbase
    simp only [ite_eq_right h,ratFixed_cast Q h,and_self]
  | succ d ih =>
    rw [runRat,run]
    by_cases h : Q.Active
    · obtain ⟨hl,hu⟩ := A.ratOpt_cast Q h d ih
      simp only [ite_eq_left h,dite_eq_left h,Rat.cast_max,Rat.cast_min,
        hbase.1,hbase.2,hl,hu,and_self]
    simp only [ite_eq_right h,dite_eq_right h,ratFixed_cast Q h,and_self]

variable {σ : Coloring n q} (legal : σ ∈ solutions G L)

def ratIntervals (d i : ℕ) : ℚ × ℚ :=
  if h : i < n then A.runRat d (ordered legal ⟨i,h⟩) else (1,1)

theorem ratIntervals_cast (d i : ℕ) :
    ((A.ratIntervals legal d i).1 : ℝ) = (A.intervals legal d i).1 ∧
    ((A.ratIntervals legal d i).2 : ℝ) = (A.intervals legal d i).2 := by
  rw [ratIntervals,intervals]
  split
  · exact A.runRat_cast _ _
  simp

def ratUpper (d : ℕ) := 1 / ∏ i ∈ range n, (A.ratIntervals legal d i).1
def ratLower (d : ℕ) := 1 / ∏ i ∈ range n, (A.ratIntervals legal d i).2

lemma cast_product (f : ℕ → ℚ) (s : Finset ℕ) :
    ((∏ i ∈ s, f i : ℚ) : ℝ) = ∏ i ∈ s, (f i : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,Rat.cast_mul,ih]

theorem ratUpper_cast (d : ℕ) : (A.ratUpper legal d : ℝ) = A.upper legal d := by
  rw [ratUpper, Rat.cast_div, Rat.cast_one, cast_product]
  exact congrArg (fun z => 1 / z) (prod_congr rfl
    (fun i _ => (A.ratIntervals_cast legal d i).1))

theorem ratLower_cast (d : ℕ) : (A.ratLower legal d : ℝ) = A.lower legal d := by
  rw [ratLower, Rat.cast_div, Rat.cast_one, cast_product]
  exact congrArg (fun z => 1 / z) (prod_congr rfl
    (fun i _ => (A.ratIntervals_cast legal d i).2))

end CountingColoring.Program

namespace CountingColoring.Adaptive

variable {n q D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    {σ : Coloring n q} (legal : σ ∈ solutions G (full n q))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

def rational_estimate : ℚ :=
  (program G hd hq (first G hd hq legal hε hε')).ratUpper legal (depth n D q hε)

theorem rational_estimate_cast :
    (rational_estimate G hd hq legal hε hε' : ℝ) = estimate G hd hq legal hε hε' :=
  Program.ratUpper_cast _ _ _

theorem rational_correct :
    ((solutions G (full n q)).card : ℝ) ≤ (rational_estimate G hd hq legal hε hε' : ℝ) ∧
      (rational_estimate G hd hq legal hε hε' : ℝ) ≤
        (1+ε) * (solutions G (full n q)).card := by
  rw [rational_estimate_cast]
  exact (correct G hd hq legal hε hε').2

end CountingColoring.Adaptive
