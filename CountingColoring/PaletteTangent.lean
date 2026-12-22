module

public import CountingColoring.Star
public import CountingColoring.Flow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Supporting lines for the profile, including the endpoint at zero,
and the additive error budget under exponentiation. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Scalar
open Real

private theorem chord {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    df b * (b-a) ≤ f b - f a ∧ f b - f a ≤ df a * (b-a) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f df hab
    (f_cont.mono (fun _ h => ha.trans h.1)) (fun _ h => f_deriv (ha.trans_lt h.1))
  have hp := sub_pos.mpr hab
  rw [eq_div_iff hp.ne'] at he
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right (df_mono (ha.trans hc.1.le) hc.2.le) hp.le,
    mul_le_mul_of_nonneg_right (df_mono ha hc.1.le) hp.le⟩

theorem f_tangent {x w e : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (he : 0 ≤ e) :
    f (x+e) ≤ f w + df w * (x-w) + e := by
  have hd : df w ≤ 1 := (df_mono le_rfl hw).trans (by norm_num [df])
  have hab := mul_le_mul_of_nonneg_right hd he
  rcases lt_trichotomy (x+e) w with h|h|h
  · linarith only [(chord (add_nonneg hx he) h).1,hab]
  · rw [h,show x-w = -e by linarith]
    linarith only [hab]
  linarith only [(chord hw h).2,hab]

theorem palette_tol {a y z : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    L a y z ≤ (r+a)*Real.exp (-(a*(f (a*(y*z/r)) + tol)/(r+a))) + tol := by
  let w := a*(y*z/r)
  let p := a*f w/(r+a)
  let e := a*tol/(r+a)
  have hr := rp
  have ha' := ha.1
  have hw : 0 ≤ w := mul_nonneg ha' (div_nonneg (mul_nonneg hy.1 hz.1) hr.le)
  have hf := (show (0:ℝ) ≤ 1 by norm_num).trans (f_one hw)
  have hp : 0 ≤ p := by unfold p; positivity
  have ht : 0 < tol := by norm_num [tol]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-e)) (exp_pos (-p)).le
  rw [← exp_add] at hh
  have h₁ : (r+a)*exp (-p) ≤ (r+a)*exp (-e + -p) + (r+a)*e*exp (-p) := by
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ r+a by positivity)]
  have h₂ : (r+a)*e*exp (-p) ≤ tol := by
    rw [show (r+a)*e = a*tol by unfold e; rw [mul_div_cancel₀ _ (by positivity : r+a ≠ 0)]]
    exact (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hp))).trans (mul_le_of_le_one_left ht.le ha.2)
  have he : -(a*(f w + tol)/(r+a)) = -e + -p := by unfold e p; ring
  change (r+a)*exp (-p) ≤ (r+a)*exp (-(a*(f w + tol)/(r+a))) + tol
  rw [he]
  exact h₁.trans (add_le_add le_rfl h₂)

end CountingColoring.Scalar
