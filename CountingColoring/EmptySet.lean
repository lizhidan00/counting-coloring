module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Evaluating the hard-core generator at the empty set

The inputs to the finite inequality below are the mass, moment, and
deletion-flow data of Section 5. Nonempty states carry *unnormalized*
weights. The missing empty state has weight one and generator value
−F. Deletion edges may have a different index type for each site.
-/

@[expose] public section

namespace CountingColoring.EmptySet

open Finset
noncomputable section

/-- Equation (5.2) after clearing the inner denominators.
Division by zero is zero, so this also gives ψ 0 0 = 0. -/
def ψ (t n : ℝ) : ℝ := t * (3*n - 2*t) / (t * (3*n - 2*t) + (2*n - t))

@[simp] theorem ψ_zero (n : ℝ) : ψ 0 n = 0 := by simp [ψ]

private theorem denom_pos {t n : ℝ} (ht : 0 ≤ t) (htn : t ≤ n) (hn : 0 < n) :
    0 < t * (3*n - 2*t) + (2*n - t) :=
  add_pos_of_nonneg_of_pos (mul_nonneg ht (by linarith)) (by linarith)

/-- Agreement with the original formula, also on the boundary n = t. -/
theorem ψ_formula {t n : ℝ} (ht : 0 ≤ t) (htn : t ≤ n) :
    ψ t n = t / (t + 1 - (1 - t/n)/(1 + 2*(1 - t/n))) := by
  rcases ht.eq_or_lt with he | hp
  · simp [← he]
  have hn : 0 < n := hp.trans_le htn
  have hd : 0 < 3*n - 2*t := by linarith
  have hfrac : 0 < 1 + 2*(1 - t/n) := by
    have : t/n ≤ 1 := (div_le_one hn).mpr htn
    linarith
  have heq : t + 1 - (1 - t/n)/(1 + 2*(1 - t/n)) =
      (t * (3*n - 2*t) + (2*n - t)) / (3*n - 2*t) := by
    have hf : (1 - t/n)/(1 + 2*(1 - t/n)) = (n - t)/(3*n - 2*t) := by
      apply (div_eq_div_iff hfrac.ne' hd.ne').2
      field_simp
      ring
    rw [hf, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [heq, div_div_eq_mul_div, ψ]

/-- Monotonicity in nonempty mass at fixed activity. -/
theorem ψ_mono_mass {t n m : ℝ} (ht : 0 ≤ t) (htn : t ≤ n) (hnm : n ≤ m) :
    ψ t n ≤ ψ t m := by
  rcases ht.eq_or_lt with he | hp
  · simp [← he]
  have hn := hp.trans_le htn
  apply (div_le_div_iff₀ (denom_pos ht htn hn)
    (denom_pos ht (htn.trans hnm) (hn.trans_le hnm))).2
  linarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hnm)]

/-- Monotonicity in activity at fixed nonempty mass. -/
theorem ψ_mono_activity {s t n : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htn : t ≤ n) :
    ψ s n ≤ ψ t n := by
  have ht := hs.trans hst
  rcases (ht.trans htn).eq_or_lt with he | hn
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simp [hs0, ht0]
  have hsn := hst.trans htn
  apply (div_le_div_iff₀ (denom_pos hs hsn hn) (denom_pos ht htn hn)).2
  have hsd := sub_nonneg.mpr hsn
  have htd := sub_nonneg.mpr htn
  have hst' := sub_nonneg.mpr hst
  have hx : 0 ≤ (t-s) * (n*(n-t) + n*(n-s) + (n-s)*(n-t)) := by positivity
  linarith only [hx]

section Finite
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {D : ι → Type*} [∀ i, Fintype (D i)]

/-- Expand the nonnegative weighted square of x G − a − b A on the nonempty states. -/
private theorem state_square (w G A : Ω → ℝ) (hw : ∀ j, 0 ≤ w j)
    (x a b : ℝ) :
    0 ≤ (∑ j, w j * G j ^ 2) * (x*x)
      - 2*x*a * (∑ j, w j * G j) - 2*x*b * (∑ j, w j * G j * A j)
      + (∑ j, w j) * a^2 + 2*a*b * (∑ j, w j * A j) + b^2 * (∑ j, w j * A j^2) := by
  simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_nonneg
  intro j _
  convert mul_nonneg (hw j) (sq_nonneg (x*G j - a - b*A j)) using 1
  ring

/-- The complementary square on the deletion edges. Here ρ is the mass
of the state before a deletion, p the probability of using that edge,
and d the corresponding mixed difference. -/
private theorem edge_square (activity γ : ι → ℝ) (ρ p d : ∀ i, D i → ℝ)
    (ha : ∀ i, 0 ≤ activity i) (hγ : ∀ i, 0 < γ i) (hρ : ∀ i j, 0 < ρ i j)
    (x b : ℝ) :
    0 ≤ (∑ i, γ i * (∑ j, activity i * ρ i j * d i j ^ 2)) * (x*x)
      + 2*x*b * (∑ i, activity i * ∑ j, p i j * d i j)
      + b^2 * (∑ i, activity i * ((∑ j, p i j ^ 2 / ρ i j) / γ i)) := by
  simp only [sum_mul, mul_sum, sum_div, ← sum_add_distrib]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  have hg := hγ i
  have hr := hρ i j
  convert mul_nonneg (ha i)
    (div_nonneg (sq_nonneg (x*γ i*ρ i j*d i j + b*p i j)) (mul_pos hg hr).le) using 1
  field_simp
  ring


/-- Two weighted square expansions with opposite cross terms. Choosing
a = t and b = 2(n−t) eliminates δ and gives the exact constant by a
discriminant argument, without taking any square roots. -/
private theorem evaluate_squares {F n t H P δ W M : ℝ}
    (hn : 0 < n) (ht : 0 ≤ t) (htn : t ≤ n)
    (hs : ∀ x a b : ℝ, 0 ≤ H*(x*x) - 2*x*a*F - 2*x*b*(F+δ)
        + n*a^2 + 2*a*b*t + b^2*P)
    (he : ∀ x b : ℝ, 0 ≤ M*(x*x) + 2*x*b*δ + b^2*W)
    (hbudget : P + W ≤ 3*t/2) :
    F^2 ≤ ψ t n * (F^2 + H + M) := by
  have hquad : ∀ x : ℝ, 0 ≤ (H+M)*(x*x) + (-2*(2*n-t)*F)*x
      + (2*n-t)*(t*(3*n-2*t)) := by
    intro x
    linarith only [hs x t (2*(n-t)), he x (2*(n-t)),
      mul_le_mul_of_nonneg_left hbudget (sq_nonneg (2*(n-t)))]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hlin : (2*n-t)*F^2 ≤ t*(3*n-2*t)*(H+M) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*n-t by linarith)
    linarith only [hd]
  rw [ψ, div_mul_eq_mul_div, le_div_iff₀ (denom_pos ht htn hn)]
  linarith only [hlin]

/-- Finite-moment version of Lemma 5.2.
* Ω indexes nonempty configurations. Their weights w sum to n = Z−1.
* The unnormalized projection moments are hA and hA₂. Centering the
  generator, with its value −F at the empty state, gives hG.
* D i indexes the possible deletions for the i-th gradient. The identity
  hGA is the transition identity followed by telescoping along the flow.
* hcost is the per-site conclusion of Lemma 5.1.

The term in parentheses on the right is the full unnormalized energy
of G, including the empty state, plus the weighted mixed energies. -/
theorem empty_set_estimate
    (w G A : Ω → ℝ) (activity γ u Z : ι → ℝ) (ρ p d : ∀ i, D i → ℝ)
    {F t n : ℝ} (hw : ∀ j, 0 ≤ w j) (ha : ∀ i, 0 ≤ activity i)
    (hγ : ∀ i, 0 < γ i) (hρ : ∀ i j, 0 < ρ i j)
    (hmass : ∑ j, w j = n) (htotal : ∑ i, activity i = t) (htn : t ≤ n)
    (hG : ∑ j, w j * G j = F) (hA : ∑ j, w j * A j = t)
    (hA₂ : ∑ j, w j * A j ^ 2 ≤ ∑ i, activity i * ((1+u i)/Z i))
    (hGA : ∑ j, w j * G j * A j = F + ∑ i, activity i * ∑ j, p i j * d i j)
    (hcost : ∀ i, (1 + u i)/Z i + (∑ j, p i j ^ 2 / ρ i j) / γ i ≤ 3/2) :
    F^2 ≤ ψ t n * (F^2 + (∑ j, w j * G j ^ 2)
        + ∑ i, γ i * (∑ j, activity i * ρ i j * d i j ^ 2)) := by
  have ht : 0 ≤ t := htotal ▸ sum_nonneg (fun i _ => ha i)
  rcases (ht.trans htn).eq_or_lt with hn | hn
  · have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp (hmass.trans hn.symm)
    have hF : F = 0 := hG.symm.trans (sum_eq_zero (fun j hj => by rw [hz j hj, zero_mul]))
    have ht0 : t = 0 := by linarith
    simp [ht0, hF]
  refine evaluate_squares (P := ∑ j, w j * A j ^ 2) hn ht htn ?_ (edge_square activity γ ρ p d ha hγ hρ) ?_
  · intro x a b
    simpa only [hG, hGA, hmass, hA] using state_square w G A hw x a b
  · apply le_trans (add_le_add_left hA₂ _)
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ i, activity i * (3/2) := by
        apply sum_le_sum
        intro i _
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hcost i) (ha i)
      _ = 3*t/2 := by rw [← sum_mul, htotal]; ring

/-- The nonempty-state projection A₀ of Section 5.2. Here X i j records
the occupancy of site i in configuration j. -/
def projection (X : ι → Ω → ℝ) (Z : ι → ℝ) (j : Ω) : ℝ := ∑ i, X i j / Z i

private theorem projection_sum (w G : Ω → ℝ) (X : ι → Ω → ℝ) (Z : ι → ℝ) :
    (∑ j, w j * G j * projection X Z j)
      = ∑ i, (∑ j, w j * G j * X i j) / Z i := by
  simp only [projection, mul_sum, sum_div, ← mul_div_assoc]
  rw [sum_comm]

/-- The first and second moments of A₀ follow from single-site masses,
idempotence of occupancies and the pair-mass bound.
T i is the set of nonneighbors of i other than i. -/
theorem projection_moments [DecidableEq ι]
    (w : Ω → ℝ) (X : ι → Ω → ℝ) (activity Z : ι → ℝ) (T : ι → Finset ι)
    (ha : ∀ i, 0 ≤ activity i) (hZ : ∀ i, 0 < Z i)
    (hX : ∀ i j, X i j * X i j = X i j)
    (hsingle : ∀ i, ∑ j, w j * X i j = activity i * Z i)
    (hpair : ∀ i k, k ≠ i → ∑ j, w j * X i j * X k j ≤
      activity i * Z k * (if k ∈ T i then activity k else 0)) :
    (∑ j, w j * projection X Z j = ∑ i, activity i) ∧
    (∑ j, w j * projection X Z j ^ 2
      ≤ ∑ i, activity i * ((1 + ∑ k ∈ T i, activity k) / Z i)) := by
  constructor
  · simpa only [mul_one, hsingle, fun i => mul_div_cancel_right₀ (activity i) (hZ i).ne']
      using projection_sum w (fun _ => 1) X Z
  simp only [sq, ← mul_assoc, projection_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (hZ i)]
  have swap : ∀ j, w j * projection X Z j * X i j =
      w j * X i j * projection X Z j := fun _ => by ring
  simp_rw [swap]
  rw [projection_sum]
  calc
    _ ≤ ∑ k, activity i * ((if k = i then 1 else 0) +
        (if k ∈ T i then activity k else 0)) := by
      apply sum_le_sum
      intro k _
      by_cases hk : k = i
      · subst k
        simp only [mul_assoc, hX, hsingle, mul_div_cancel_right₀ _ (hZ i).ne', ite_true]
        exact le_mul_of_one_le_right (ha i) (le_add_of_nonneg_right (by split <;> simp [ha]))
      · rw [ite_eq_right hk, zero_add, div_le_iff₀ (hZ k)]
        exact (hpair i k hk).trans_eq (by ring)
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter (fun k => k ∈ T i)]
      simp

/-- Integration by parts for an arbitrary finite flow. A deletion edge
contributes its probability once at its source and once with opposite
sign at its destination. All the flow ends at the empty configuration. -/
theorem deletion_telescope {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (src dst : E → S) (empty : S) (p : E → ℝ) (μ g : S → ℝ)
    (hflow : ∀ y, (∑ e, if src e = y then p e else 0)
      - (∑ e, if dst e = y then p e else 0) = μ y - if empty = y then 1 else 0) :
    ∑ y, μ y * g y = g empty + ∑ e, p e * (g (src e) - g (dst e)) := by
  have balance (f : E → S) :
      ∑ y, (∑ e, if f e = y then p e else 0) * g y = ∑ e, p e * g (f e) := by
    simp only [sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun y _ => congrArg (fun z : ℝ => z * g y) (hflow y))
  simp only [sub_mul, sum_sub_distrib, balance, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    ↓reduceIte] at h
  simp only [mul_sub, sum_sub_distrib]
  linarith


/-- Local form of the evaluation bound (5.3). Here S i indexes the
configurations on T i, including the empty set, while D i indexes the
deletion edges. The input hbalance is flow conservation at each state.
The mixed differences in the result are actual differences of g.

The graph-dependent inputs are the one-site and two-site mass formulas,
the centered generator and its single-site transition identity, the
deletion flow and its per-site cost bound (5.1). -/
theorem empty_set_from_deletions [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (w G : Ω → ℝ) (X : ι → Ω → ℝ) (activity γ Z : ι → ℝ) (T : ι → Finset ι)
    (src dst : ∀ i, D i → S i) (empty : ∀ i, S i)
    (ρ p : ∀ i, D i → ℝ) (μ g : ∀ i, S i → ℝ)
    {F : ℝ} (hw : ∀ j, 0 ≤ w j) (ha : ∀ i, 0 ≤ activity i)
    (hγ : ∀ i, 0 < γ i) (hρ : ∀ i j, 0 < ρ i j) (hZ : ∀ i, 0 < Z i)
    (htn : ∑ i, activity i ≤ ∑ j, w j)
    (hX : ∀ i j, X i j * X i j = X i j)
    (hsingle : ∀ i, ∑ j, w j * X i j = activity i * Z i)
    (hpair : ∀ i k, k ≠ i → ∑ j, w j * X i j * X k j ≤
      activity i * Z k * (if k ∈ T i then activity k else 0))
    (hG : ∑ j, w j * G j = F) (hF : ∑ i, activity i * g i (empty i) = F)
    (htransition : ∀ i, ∑ j, w j * G j * X i j =
      (activity i * ∑ y, μ i y * g i y) * Z i)
    (hbalance : ∀ i y, (∑ e, if src i e = y then p i e else 0)
      - (∑ e, if dst i e = y then p i e else 0) = μ i y - if empty i = y then 1 else 0)
    (hcost : ∀ i, (1 + ∑ k ∈ T i, activity k)/Z i + (∑ j, p i j ^ 2 / ρ i j) / γ i ≤ 3/2) :
    F^2 ≤ ψ (∑ i, activity i) (∑ j, w j) * (F^2 + (∑ j, w j * G j ^ 2)
      + ∑ i, γ i * ∑ j, activity i * ρ i j * (g i (src i j) - g i (dst i j)) ^ 2) := by
  obtain ⟨hA, hA₂⟩ := projection_moments w X activity Z T ha hZ hX hsingle hpair
  refine empty_set_estimate w G (projection X Z) activity γ (fun i => ∑ k ∈ T i, activity k) Z
    ρ p (fun i j => g i (src i j) - g i (dst i j)) hw ha hγ hρ rfl rfl htn hG hA hA₂ ?_ hcost
  rw [projection_sum, ← hF, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [htransition, mul_div_cancel_right₀ _ (hZ i).ne',
    deletion_telescope (src i) (dst i) (empty i) (p i) (μ i) (g i) (hbalance i), mul_add]

end Finite
end
end CountingColoring.EmptySet
