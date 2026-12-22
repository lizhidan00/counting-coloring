module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The palette flow in Section 4

The flow derivative is reduced to a sum of nonnegative terms over pairs
of vertices. We work at one time. The identities and monotonicities of
the scalar functions and the mixed moments are separated from the
algebraic estimates. No ODE solution is assumed.
-/

@[expose] public section

namespace CountingColoring.Palette

open Finset
noncomputable section

/-- At a site, z is the total activity on its closed neighborhood,
u = log(1+z)/z with u(0)=1, f=(1+z)u and d=f'(z). -/
structure Profile where
  z : ℝ
  u : ℝ
  f : ℝ
  d : ℝ
  lo : 0 ≤ z
  hi : z ≤ 4
  value : f = (1 + z) * u
  deriv : z * d = 1 - u
  d_nonneg : 0 ≤ d
  f_ge_one : 1 ≤ f

/-- The concrete profile in the manuscript, extended at zero. -/
def logProfile (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 4) : Profile := by
  by_cases he : z = 0
  · exact ⟨z, 1, 1, 1 / 2, hz, hz', by rw [he]; ring, by rw [he]; ring,
      by norm_num, le_rfl⟩
  have hp : 0 < z := lt_of_le_of_ne hz (Ne.symm he)
  have h1 : 0 < 1 + z := by positivity
  let u := Real.log (1 + z) / z
  refine ⟨z, u, (1 + z) * u, (1 - u) / z, hz, hz', rfl, ?_, ?_, ?_⟩
  · field_simp
  · refine div_nonneg (sub_nonneg.mpr ?_) hz
    exact (div_le_iff₀ hp).mpr (by linarith only [Real.log_le_sub_one_of_pos h1])
  · have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1) h1.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ h1.ne'] at h
    unfold u
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [h]

/-- The discriminant is z(z-4), nonpositive throughout the full range. -/
lemma discriminant_bound {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 4) (u : ℝ) :
    0 ≤ (1 + 2 * z) * u ^ 2 - (z + 2) * u + 1 := by
  have hp : 0 < 4 * (1 + 2 * z) := by positivity
  apply nonneg_of_mul_nonneg_right _ hp
  calc
    0 ≤ (2 * (1 + 2 * z) * u - (z + 2)) ^ 2 + z * (4 - z) :=
      add_nonneg (sq_nonneg _) (mul_nonneg hz (sub_nonneg.mpr hz'))
    _ = _ := by ring

/-- At z = 0 the derivative relation forces u = 1 and hence f = 1. -/
lemma Profile.endpoint (a : Profile) : 0 ≤ a.u ^ 2 - a.d * (a.f - 1) := by
  rcases a.lo.eq_or_lt with hz | hz
  · have hu : a.u = 1 := by
      have hd := a.deriv
      rw [← hz, zero_mul] at hd
      linarith only [hd]
    rw [a.value, ← hz, hu]
    norm_num
  · apply nonneg_of_mul_nonneg_right _ hz
    rw [mul_sub, ← mul_assoc a.z a.d, a.deriv, a.value]
    linarith only [discriminant_bound a.lo a.hi a.u]

lemma Profile.bracket (a c : Profile) : 0 ≤ a.u ^ 2 + a.d * (c.f - a.f) := by
  linarith only [a.endpoint, mul_nonneg a.d_nonneg (sub_nonneg.mpr c.f_ge_one)]

lemma Profile.cancel (a : Profile) :
    2 * a.f * a.u - (1 + a.z) * a.u ^ 2 + a.z * a.d * a.f = a.f := by
  rw [a.deriv, a.value]
  ring

/-- Contribution of one oriented edge after canceling the site terms.
Here x = pᵢ λⱼ and b is the off-diagonal covariance on the edge. -/
def oriented (a c : Profile) (x b : ℝ) : ℝ :=
  x * (a.u ^ 2 + a.d * (c.f - a.f)) - b * a.u * c.u

lemma edge_decomposition (a c : Profile) (x y b : ℝ) :
    oriented a c x b + oriented c a y b =
      b * ((a.u - c.u) ^ 2 + (a.d - c.d) * (c.f - a.f)) +
      (x - b) * (a.u ^ 2 + a.d * (c.f - a.f)) +
      (y - b) * (c.u ^ 2 + c.d * (a.f - c.f)) := by
  unfold oriented
  ring

lemma edge_nonneg (a c : Profile) {x y b : ℝ} (hb : 0 ≤ b) (hx : b ≤ x)
    (hy : b ≤ y) (hconc : 0 ≤ (a.d - c.d) * (c.f - a.f)) :
    0 ≤ oriented a c x b + oriented c a y b := by
  rw [edge_decomposition]
  exact add_nonneg (add_nonneg
    (mul_nonneg hb (add_nonneg (sq_nonneg _) hconc))
    (mul_nonneg (sub_nonneg.mpr hx) (a.bracket c)))
    (mul_nonneg (sub_nonneg.mpr hy) (c.bracket a))

variable {V : Type*} [Fintype V]

/-- Exact per-site identity, before summing the two orientations of
each edge. The vector w is the open-neighborhood activity, zero off it. -/
lemma site_identity (a : Profile) (p l : ℝ) (w b : V → ℝ) (A : V → Profile)
    (hz : a.z = l + ∑ j, w j) :
    2 * p * a.f * a.u - p * (1 + l) * a.u ^ 2 -
      (∑ j, b j * a.u * (A j).u) +
      p * a.d * (l * a.f + ∑ j, w j * (A j).f) - p * a.f =
    ∑ j, oriented a (A j) (p * w j) (b j) := by
  have hcancel := congrArg (fun x => p * x) a.cancel
  rw [hz] at hcancel
  have he (j : V) : oriented a (A j) (p * w j) (b j) =
      (p * (a.u ^ 2 - a.d * a.f)) * w j + (p * a.d) * (w j * (A j).f) -
        b j * a.u * (A j).u := by unfold oriented; ring
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [hcancel]

/-- After pairing reverse orientations, every summand is nonnegative.
At a nonedge the application has wᵢⱼ = wⱼᵢ = bᵢⱼ = 0. -/
lemma edges_nonneg (A : V → Profile) (p : V → ℝ) (w b : V → V → ℝ)
    (hmono : ∀ i j, (A i).z ≤ (A j).z → (A i).f ≤ (A j).f)
    (hconc : ∀ i j, (A i).z ≤ (A j).z → (A j).d ≤ (A i).d)
    (hs : ∀ i j, b i j = b j i)
    (hb : ∀ i j, 0 ≤ b i j) (hbound : ∀ i j, b i j ≤ p i * w i j) :
    0 ≤ ∑ i, ∑ j, oriented (A i) (A j) (p i * w i j) (b i j) := by
  let E := fun i j => oriented (A i) (A j) (p i * w i j) (b i j)
  have hpair (i j : V) : 0 ≤ E i j + E j i := by
    unfold E
    rw [hs j i]
    apply edge_nonneg _ _ (hb i j) (hbound i j) ((hs i j).le.trans (hbound j i))
    rcases le_total (A i).z (A j).z with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hconc i j hij)) (sub_nonneg.mpr (hmono i j hij))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hconc j i hji)) (sub_nonpos.mpr (hmono j i hji))
  have h : 0 ≤ ∑ i, ∑ j, (E i j + E j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hpair i j
  simp only [sum_add_distrib] at h
  change 0 ≤ ∑ i, ∑ j, E i j
  have hswap : (∑ i, ∑ j, E j i) = ∑ i, ∑ j, E i j := sum_comm
  rw [hswap] at h
  linarith only [h]

/-- Algebraic lower bound on fᵀ Cov(X) f using the auxiliary variables h.
The two sums are 2 Cov(∑ fᵢXᵢ, ∑ uᵢhᵢ) and the diagonal part of
Var(∑ uᵢhᵢ), followed by its off-diagonal part. -/
def varianceLower (A : V → Profile) (p l : V → ℝ) (b : V → V → ℝ) : ℝ :=
  (∑ i, 2 * p i * (A i).f * (A i).u) -
    (∑ i, p i * (1 + l i) * (A i).u ^ 2) -
    ∑ i, ∑ j, b i j * (A i).u * (A j).u

/-- The derivative of ∑ pᵢ fᵢ - log Z along the activity flow, given
its differentiated expression. The scalar F denotes fᵀ Cov(X) f. -/
def derivative (A : V → Profile) (p l : V → ℝ) (w : V → V → ℝ) (F : ℝ) : ℝ :=
  F + (∑ i, p i * (A i).d * (l i * (A i).f + ∑ j, w i j * (A j).f)) -
    ∑ i, p i * (A i).f

/-- Substituting the covariance lower bound leaves exactly the sum of
the oriented edge contributions. -/
theorem derivative_decomposition (A : V → Profile) (p l : V → ℝ) (w b : V → V → ℝ)
    (hz : ∀ i, (A i).z = l i + ∑ j, w i j) :
    derivative A p l w (varianceLower A p l b) =
      ∑ i, ∑ j, oriented (A i) (A j) (p i * w i j) (b i j) := by
  unfold derivative varianceLower
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => site_identity (A i) (p i) (l i) (w i) (b i) A (hz i)

/-- The scalar part of the flow argument, conditional on the variance
lower bound, covariance entries, and the shape of the scalar function. -/
theorem derivative_nonneg (A : V → Profile) (p l : V → ℝ) (w b : V → V → ℝ) (F : ℝ)
    (hz : ∀ i, (A i).z = l i + ∑ j, w i j)
    (hmono : ∀ i j, (A i).z ≤ (A j).z → (A i).f ≤ (A j).f)
    (hconc : ∀ i j, (A i).z ≤ (A j).z → (A j).d ≤ (A i).d)
    (hs : ∀ i j, b i j = b j i)
    (hb : ∀ i j, 0 ≤ b i j) (hbound : ∀ i j, b i j ≤ p i * w i j)
    (hvar : varianceLower A p l b ≤ F) :
    0 ≤ derivative A p l w F := by
  calc
    0 ≤ ∑ i, ∑ j, oriented (A i) (A j) (p i * w i j) (b i j) :=
      edges_nonneg A p w b hmono hconc hs hb hbound
    _ = derivative A p l w (varianceLower A p l b) :=
      (derivative_decomposition A p l w b hz).symm
    _ ≤ derivative A p l w F := by unfold derivative; linarith only [hvar]

variable {Ω : Type*} [Fintype Ω]

/-- Second moments, applied below to centered variables. -/
def moment (μ X Y : Ω → ℝ) : ℝ := ∑ ω, μ ω * X ω * Y ω

def weighted (a : V → ℝ) (X : V → Ω → ℝ) (ω : Ω) := ∑ i, a i * X i ω

lemma moment_weighted (μ : Ω → ℝ) (X Y : V → Ω → ℝ) (a c : V → ℝ) :
    moment μ (weighted a X) (weighted c Y) =
      ∑ i, ∑ j, moment μ (X i) (Y j) * a i * c j := by
  calc
    moment μ (weighted a X) (weighted c Y) =
        ∑ ω, ∑ i, ∑ j, μ ω * X i ω * Y j ω * a i * c j := by
      refine sum_congr rfl ?_
      intro ω _
      unfold weighted
      rw [mul_sum _ _ (μ ω), sum_mul]
      refine sum_congr rfl ?_
      intro i _
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i _
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j _
      unfold moment
      rw [sum_mul, sum_mul]

lemma variance_comparison (μ X Y : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) :
    2 * moment μ X Y - moment μ Y Y ≤ moment μ X X := by
  unfold moment
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum ?_
  intro ω _
  linarith only [mul_nonneg (hμ ω) (sq_nonneg (X ω - Y ω))]

variable [DecidableEq V]

/-- The lower bound on the covariance quadratic form from the mixed
moment identities. Xᵢ is the centered occupancy and Yᵢ is the auxiliary
variable hᵢ. The diagonal of b is zero in the application. -/
theorem variance_lower (A : V → Profile) (p l : V → ℝ) (b : V → V → ℝ)
    (μ : Ω → ℝ) (X Y : V → Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hxy : ∀ i j, moment μ (X i) (Y j) = if j = i then p i else 0)
    (hyy : ∀ i j, moment μ (Y i) (Y j) =
        (if j = i then p i * (1 + l i) else 0) + b i j) :
    varianceLower A p l b ≤
      moment μ (weighted (fun i => (A i).f) X) (weighted (fun i => (A i).f) X) := by
  let f := fun i => (A i).f
  let u := fun i => (A i).u
  have h1 : 2 * moment μ (weighted f X) (weighted u Y) =
      ∑ i, 2 * p i * (A i).f * (A i).u := by
    rw [moment_weighted, mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_eq_single i]
    · rw [hxy, ite_eq_left rfl]
      unfold f u
      ring
    · intro j _ hj
      rw [hxy, ite_eq_right hj, zero_mul, zero_mul]
    · simp
  have h2 : moment μ (weighted u Y) (weighted u Y) =
      (∑ i, p i * (1 + l i) * (A i).u ^ 2) +
      ∑ i, ∑ j, b i j * (A i).u * (A j).u := by
    rw [moment_weighted, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    simp_rw [hyy, add_mul, sum_add_distrib]
    apply congrArg (· + ∑ j, b i j * (A i).u * (A j).u)
    rw [sum_eq_single i]
    · rw [ite_eq_left rfl]
      unfold u
      ring
    · intro j _ hj
      rw [ite_eq_right hj, zero_mul, zero_mul]
    · simp
  have h := variance_comparison μ (weighted f X) (weighted u Y) hμ
  rw [h1, h2, ← sub_sub] at h
  exact h

/-- Combining the moment calculation and the edge comparison. -/
theorem derivative_of_moments (A : V → Profile) (p l : V → ℝ) (w b : V → V → ℝ)
    (μ : Ω → ℝ) (X Y : V → Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hxy : ∀ i j, moment μ (X i) (Y j) = if j = i then p i else 0)
    (hyy : ∀ i j, moment μ (Y i) (Y j) =
        (if j = i then p i * (1 + l i) else 0) + b i j)
    (hz : ∀ i, (A i).z = l i + ∑ j, w i j)
    (hmono : ∀ i j, (A i).z ≤ (A j).z → (A i).f ≤ (A j).f)
    (hconc : ∀ i j, (A i).z ≤ (A j).z → (A j).d ≤ (A i).d)
    (hs : ∀ i j, b i j = b j i)
    (hb : ∀ i j, 0 ≤ b i j) (hbound : ∀ i j, b i j ≤ p i * w i j) :
    0 ≤ derivative A p l w
      (moment μ (weighted (fun i => (A i).f) X) (weighted (fun i => (A i).f) X)) :=
  derivative_nonneg A p l w b _ hz hmono hconc hs hb hbound
    (variance_lower A p l b μ X Y hμ hxy hyy)

end
end CountingColoring.Palette
