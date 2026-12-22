module

public import CountingColoring.Sphere
public import CountingColoring.Inverse
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# From signed responses to the maximum-norm inverse

Finite, quantitative version of the final step of Lemma 3.3 and of the
contradiction at the end of §6. The response R used below is already
divided by the diverging supremum in the paper. The two approximation
errors α and ε and the single-layer bound are explicit inputs. There
are no limits in the Lean statements.
-/

@[expose] public section
noncomputable section

namespace CountingColoring.Response

open Finset
variable {Ω V C : Type*}

/-- The centered conditional mean has weighted sum zero, including
when a color is unavailable. The scalar M is the normalizing constant. -/
theorem centered [Fintype C] [DecidableEq C] (S : Finset Ω) (coord : Ω → V → C)
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hS : 0 < Sphere.mass S w)
    (g : Ω → ℝ) (M : ℝ) (i : V) :
    ∑ c, Sphere.marginal S coord w i c *
      ((Sphere.mean (Sphere.cell S coord i c) w g - Sphere.mean S w g) / M) = 0 := by
  simp_rw [← mul_div_assoc, mul_sub]
  rw [← sum_div, sum_sub_distrib, ← sum_mul, Sphere.split_mean S coord hw g i,
    Sphere.marginal_sum S coord hS i, one_mul, sub_self, zero_div]

/-- Tilting by the number k of available colors shifts the mean of an
anchored function g by Cov(g,k) / E[k]. -/
theorem tilt (S : Finset Ω) {w k : Ω → ℝ} (g : Ω → ℝ)
    (hw : 0 < Sphere.mass S w) (hk : 0 < Sphere.mass S (w * k)) :
    Sphere.mean S (w * k) g - Sphere.mean S w g =
    (Sphere.mean S w (k * g) - Sphere.mean S w k * Sphere.mean S w g) / Sphere.mean S w k := by
  unfold Sphere.mean
  rw [← mul_assoc w k g]
  field_simp

/-- Removing a single color with probability p and conditional mean a
from a law with mean m. For p = 0 this also gives zero shift. -/
theorem ban_shift {p : ℝ} (hp : p < 1) (m a : ℝ) :
    (m - p * a) / (1 - p) - m = -(p / (1 - p) * (a - m)) := by
  have h : 0 < 1 - p := sub_pos.mpr hp
  field_simp
  ring

/-- Telescoping the bans in (3.2). The two anchor replacements
contribute at most two to the unscaled response. -/
theorem cavity_shift (d : ℕ) (p a m : ℕ → ℝ) (pre post U : ℝ)
    (hp : ∀ j ∈ range d, p j < 1)
    (hm : ∀ j ∈ range d, m (j+1) = (m j - p j * a j) / (1 - p j))
    (hpre : |pre - (m 0 + U)| ≤ 1) (hpost : |post - m d| ≤ 1) :
    ∃ err : ℝ, |err| ≤ 2 ∧ post - pre =
      -U - (∑ j ∈ range d, p j / (1 - p j) * (a j - m j)) + err := by
  have ht : m d - m 0 = -∑ j ∈ range d, p j / (1 - p j) * (a j - m j) := by
    rw [← sum_range_sub m, ← sum_neg_distrib]
    exact sum_congr rfl fun j hj => by rw [hm j hj, ban_shift (hp j hj)]
  refine ⟨(post - m d) - (pre - (m 0 + U)), ?_, ?_⟩
  · exact (abs_sub _ _).trans (by linarith)
  linarith

variable [Fintype C]

/-- Total variation in ℓ¹ units. A uniform α/D per-color error and
at most 2D colors give a dimension-free 2α error. -/
theorem marginal_error {p π : C → ℝ} {D α : ℝ}
    (hD : 0 < D) (hq : (Fintype.card C : ℝ) ≤ 2 * D) (hα : 0 ≤ α)
    (h : ∀ c, D * |p c - π c| ≤ α) : ∑ c, |p c - π c| ≤ 2 * α := by
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : C, α := sum_le_sum fun c _ => h c
    _ = (Fintype.card C : ℝ) * α := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ 2 * D * α := mul_le_mul_of_nonneg_right hq hα
    _ = _ := by ring

/-- The ideal layer masses need not sum to one exactly. -/
theorem layer_mass {p π : C → ℝ} {τ : ℝ}
    (hp : ∑ c, p c = 1) (h : ∑ c, |p c - π c| ≤ τ) :
    |1 - ∑ c, π c| ≤ τ := by
  rw [← hp, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans h

/-- Here X c is the entry (Aᶜ H)ᵢ. The hypothesis on zero mass is exactly
the zero padding off V_c. Signed comparison is needed only on the support. -/
theorem residual {p π R X : C → ℝ} {τ ε : ℝ}
    (hp : ∑ c, p c = 1) (hπ : ∀ c, 0 ≤ π c)
    (hc : ∑ c, p c * R c = 0) (hR : ∀ c, |R c| ≤ 1)
    (hzero : ∀ c, π c = 0 → X c = 0)
    (hε : 0 ≤ ε) (h : ∑ c, |p c - π c| ≤ τ)
    (hsigned : ∀ c, 0 < π c → |R c + X c / π c| ≤ ε) :
    |∑ c, X c| ≤ (1 + τ) * ε + τ := by
  have hmass : (∑ c, π c) ≤ 1 + τ := by
    linarith [(abs_sub_le_iff.mp (layer_mass hp h)).2]
  have hdecomp (c : C) : X c + p c * R c =
      π c * (R c + X c / π c) + (p c - π c) * R c := by
    rcases (hπ c).eq_or_lt with hz | hpos
    · simp [hzero c hz.symm, ← hz]
    rw [mul_add, mul_div_cancel₀ _ hpos.ne']
    ring
  have hpoint (c : C) : |X c + p c * R c| ≤ π c * ε + |p c - π c| := by
    rw [hdecomp]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (hπ c)]
    apply add_le_add _ (mul_le_of_le_one_right (abs_nonneg _) (hR c))
    rcases (hπ c).eq_or_lt with hz | hpos
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (hsigned c hpos) hpos.le
  calc
    _ = |∑ c, (X c + p c * R c)| := by rw [sum_add_distrib, hc, add_zero]
    _ ≤ ∑ c, (π c * ε + |p c - π c|) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => hpoint c)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hmass hε) h

variable [Fintype V]

/-- A color layer is represented by its matrix indexed by the vertices.
The application takes these matrices to be hard-core covariances. -/
def layer (A : C → V → V → ℝ) (H : V → ℝ) (i : V) (c : C) : ℝ :=
  ∑ j, A c i j * H j

/-- The matrix-vector product for the sum of the layers. -/
def total (A : C → V → V → ℝ) (H : V → ℝ) (i : V) : ℝ :=
  ∑ j, (∑ c, A c i j) * H j

theorem total_eq (A : C → V → V → ℝ) (H : V → ℝ) (i : V) :
    total A H i = ∑ c, layer A H i c := by
  unfold total layer
  simp_rw [sum_mul]
  rw [sum_comm]

/-- Input estimates in the normalized contradiction sequence. In particular
this does not assert the analytic approximation bounds themselves. -/
structure Comparison (A : C → V → V → ℝ) (H : V → ℝ) (p π R : V → C → ℝ)
    (D α ε : ℝ) : Prop where
  degree : 0 < D
  colors : (Fintype.card C : ℝ) ≤ 2 * D
  marginal_nonneg : 0 ≤ α
  signed_nonneg : 0 ≤ ε
  prob : ∀ i, ∑ c, p i c = 1
  occupancy : ∀ i c, 0 ≤ π i c
  centered : ∀ i, ∑ c, p i c * R i c = 0
  normalized : ∀ i c, |R i c| ≤ 1
  padded : ∀ i c, π i c = 0 → layer A H i c = 0
  marginal : ∀ i c, D * |p i c - π i c| ≤ α
  signed : ∀ i c, 0 < π i c → |R i c + layer A H i c / π i c| ≤ ε

/-- The explicit error propagated from the two comparisons. -/
def budget (α ε : ℝ) : ℝ := (1 + 2 * α) * ε + 2 * α

variable {A : C → V → V → ℝ} {H : V → ℝ} {p π R : V → C → ℝ} {D α ε : ℝ}

theorem Comparison.total_bound (h : Comparison A H p π R D α ε) (i : V) :
    |total A H i| ≤ budget α ε := by
  rw [total_eq]
  exact residual (h.prob i) (h.occupancy i) (h.centered i) (h.normalized i)
    (h.padded i) h.signed_nonneg
    (marginal_error h.degree h.colors h.marginal_nonneg (h.marginal i)) (h.signed i)

theorem Comparison.budget_nonneg (h : Comparison A H p π R D α ε) :
    0 ≤ budget α ε := by
  have := h.marginal_nonneg
  have := h.signed_nonneg
  unfold budget
  positivity

/-- Individual layer estimate (7.2), stated for the particular source H.
The scalar r is any upper bound for its maximum norm. -/
def LayerBound (A : C → V → V → ℝ) (H : V → ℝ) (π : V → C → ℝ) (L : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → (∀ j, |H j| ≤ r) →
    ∀ i c, 0 < π i c → |layer A H i c / π i c| ≤ L * r

/-- A quantitative maximum-norm inverse bound at the source H turns
the residual estimate into a bound on every allowed response. -/
theorem Comparison.response_bound {K L : ℝ} (h : Comparison A H p π R D α ε)
    (hK : 0 ≤ K)
    (inv : ∀ r : ℝ, 0 ≤ r → (∀ j, |total A H j| ≤ r) → ∀ i, |H i| ≤ K * r)
    (single : LayerBound A H π L) (i : V) (c : C) (hc : 0 < π i c) :
    |R i c| ≤ ε + L * (K * budget α ε) := by
  have hl := single _ (mul_nonneg hK h.budget_nonneg)
    (inv _ h.budget_nonneg h.total_bound) i c hc
  have hs := h.signed i c hc
  calc
    _ = |(R i c + layer A H i c / π i c) - layer A H i c / π i c| := by rw [add_sub_cancel_right]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hs hl)

open Inverse

/-- The contradiction at the end of §6. The analytic star and witness
bounds for the Poisson rows are explicit hypotheses. The inverse bound
itself follows here from the weighted-row theorem. -/
theorem no_large_witness [DecidableEq V] {Q : V → V → ℝ} {N : V → Finset V}
    {t : V → ℝ} {K L : ℝ} (h : Comparison A H p π R D α ε)
    (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (hs : ∀ i, negative Q i ⊆ N i) (hq : ∀ i, 0 ≤ Q i i)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (hK : 0 ≤ K) (hw : ∀ i, ∃ j, (H i) ^ 2 ≤ K * Q j j)
    (hr : ∀ i, (∑ j, Q i j) = H i * total A H i)
    (star : StarBounds Q N D (fun i => paletteWeight (t i)) (1999 / 2000))
    (single : LayerBound A H π L)
    (small : ε + L * (11998 * K * budget α ε) < 1 / 2) :
    ¬ ∃ i c, 0 < π i c ∧ 1 / 2 ≤ |R i c| := by
  rintro ⟨i, c, hc, hlarge⟩
  have hbound := h.response_bound (K := 11998 * K) (by positivity)
    (fun _ hR hX => inverse_bound h.degree hd hs hq ht ht' hK hR hX hw hr star)
    single i c hc
  exact (not_lt_of_ge (hlarge.trans hbound)) small

end CountingColoring.Response
end

namespace CountingColoring.Response
open Finset
variable {ι : Type*}

/-- The product estimate used to prove (3.4), before taking square roots.
The upper bound only uses the exact avoidance product and κ > 0. -/
theorem cavity_product (S : Finset ι) {p : ι → ℝ} {v κ : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j ∈ S, p j ≤ 1)
    (hκ : 0 < κ) (hv : v = (∏ j ∈ S, (1 - p j)) / κ) :
    v * ∑ j ∈ S, p j ≤ 1 / (Real.exp 1 * κ) := by
  let t := ∑ j ∈ S, p j
  have ht : 0 ≤ t := sum_nonneg fun j _ => hp j
  have hprod : (∏ j ∈ S, (1 - p j)) ≤ Real.exp (-t) := by
    unfold t
    rw [← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun j hj => sub_nonneg.mpr (hp' j hj))
      (fun j _ => by linarith [Real.add_one_le_exp (-p j)])
  have hmax : Real.exp (-t) * t ≤ 1 / Real.exp 1 := by
    have h := Real.add_one_le_exp (t - 1)
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    rw [Real.exp_sub] at h
    rw [div_mul_eq_mul_div, one_mul]
    linarith
  rw [hv, div_mul_eq_mul_div, ← div_div]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hprod ht).trans hmax) hκ.le

/-- Square-root coordinate row contraction (3.4). Here a = 1/s is the
uniform upper bound on each child probability. -/
theorem sqrt_row (S : Finset ι) {p : ι → ℝ} {v κ a θ : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hcap : ∀ j ∈ S, p j ≤ a) (ha : a < 1)
    (hκ : 0 < κ) (hv : v = (∏ j ∈ S, (1 - p j)) / κ)
    (hθ : 0 ≤ θ) (hrow : (S.card : ℝ) / (Real.exp 1 * κ) ≤ θ ^ 2) :
    (∑ j ∈ S, √(v * p j) / (1 - p j)) ≤ θ / (1 - a) := by
  have hp' : ∀ j ∈ S, p j ≤ 1 := fun j hj => (hcap j hj).trans ha.le
  have hv' : 0 ≤ v := by
    rw [hv]
    exact div_nonneg (prod_nonneg fun j hj => sub_nonneg.mpr (hp' j hj)) hκ.le
  have hab : 0 < 1 - a := sub_pos.mpr ha
  have hs : (∑ j ∈ S, √(v * p j)) ^ 2 ≤ θ ^ 2 := by
    have hsq := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => √(v * p j))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (mul_nonneg hv' (hp _)), ← mul_sum] at hsq
    refine hsq.trans ?_
    apply le_trans _ hrow
    rw [← mul_one_div (S.card : ℝ)]
    exact mul_le_mul_of_nonneg_left (cavity_product S hp hp' hκ hv) (by positivity)
  have hroot : (∑ j ∈ S, √(v * p j)) ≤ θ := by nlinarith
  calc
    _ ≤ ∑ j ∈ S, √(v * p j) / (1 - a) := by
      exact sum_le_sum fun j hj => div_le_div_of_nonneg_left
        (Real.sqrt_nonneg _) hab (sub_le_sub_left (hcap j hj) 1)
    _ ≤ _ := by rw [← sum_div]; exact div_le_div_of_nonneg_right hroot hab.le

end CountingColoring.Response
