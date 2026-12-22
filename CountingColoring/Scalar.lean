module

public import CountingColoring.Pade
public import CountingColoring.EmptySet
public import CountingColoring.Inverse

/-! Real inequalities for the four-variable test in Section 6. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Scalar
open Real Inverse EmptySet

def r : ℝ := 11 / 25
theorem rp : 0 < r := by norm_num [r]

def f (x : ℝ) := if x = 0 then 1 else (1+x)*log (1+x)/x

theorem f_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : f a ≤ f b := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rcases hab.eq_or_lt with h|h
    · rw [h]
    have hl := one_sub_inv_le_log_of_pos (show 0 < 1+b by positivity)
    simp [f, h.ne']
    rw [le_div_iff₀ h]
    have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+b by positivity)
    rw [mul_sub, mul_inv_cancel₀ (by positivity : (1+b) ≠ 0)] at hm
    linarith
  have hb := h.trans_le hab
  simp only [f, ite_eq_right h.ne', ite_eq_right hb.ne']
  apply rising (fun x => (1+x)*log (1+x)/x) hab
  intro x hx _
  have hx' := h.trans_le hx
  have one := (hasDerivAt_id' x).const_add 1
  refine ⟨_, (one.mul (one.log (by dsimp; positivity))).div (hasDerivAt_id' x) hx'.ne', ?_⟩
  simp only [Pi.mul_apply]
  field_simp
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+x)]

theorem f_bound {w : ℝ} (hw : 0 ≤ w) : f w ≤ (1+w)*fn w / fd w := by
  rcases hw.eq_or_lt with hw|hw
  · subst w; norm_num [f, fn, fd]
  rw [f, ite_eq_right hw.ne', div_le_iff₀ hw]
  exact (mul_le_mul_of_nonneg_left (log_bound hw.le) (by positivity : 0 ≤ 1+w)).trans_eq
    (by ring)

theorem profile_deriv {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    HasDerivAt (fun t => t * f (t*c)) (1 + log (1+x*c)) x := by
  rcases hc.eq_or_lt with he|hc
  · subst c; simpa [f] using hasDerivAt_id' x
  have heq : (fun t => t * f (t*c)) = fun t => (1+t*c) * log (1+t*c) / c := by
    funext t
    by_cases ht : t = 0
    · simp [ht]
    rw [f, ite_eq_right (mul_ne_zero ht hc.ne')]
    field_simp
  rw [heq]
  have lin := ((hasDerivAt_id' x).mul_const c).const_add 1
  convert (lin.mul (lin.log (by dsimp; positivity))).div_const c using 1
  field_simp
  ring

def palette (a c : ℝ) := (r+a)*exp (-(a*f (a*c)/(r+a)))

theorem palette_mono {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcr : r*c ≤ 1) :
    palette a c ≤ palette b c := by
  have hr := rp
  have hrise := rising (fun t => log (r+t) - t*f (t*c)/(r+t)) hab (by
    intro x hx _
    have h := ha.trans hx
    have hp : 0 < r+x := by positivity
    have lin := (hasDerivAt_id' x).const_add r
    refine ⟨_, (lin.log hp.ne').sub ((profile_deriv hc h).div lin hp.ne'), ?_⟩
    rw [f]
    split
    · rename_i hz
      rw [hz, add_zero, log_one]
      field_simp
      linarith
    · rename_i hn
      have hp' := lt_of_le_of_ne (mul_nonneg h hc) (Ne.symm hn)
      have hx' : 0 < x := lt_of_le_of_ne h (fun e => hn (by rw [← e, zero_mul]))
      have hc' : 0 < c := lt_of_le_of_ne hc (fun e => hn (by rw [← e, mul_zero]))
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hcr)
        (log_nonneg (by linarith : 1 ≤ 1+x*c))])
  have hex := exp_le_exp.mpr hrise
  rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add,
    exp_log (by positivity : 0 < r+a), exp_log (by linarith : 0 < r+b)] at hex
  exact hex

def mass (x : ℝ) := exp x - 1 - x
theorem mass_pos (x : ℝ) : 0 ≤ mass x := by unfold mass; linarith [add_one_le_exp x]
theorem mass_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : mass x ≤ mass y := by
  apply rising mass hxy
  intro t ht _
  refine ⟨_, ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t), ?_⟩
  linarith [add_one_le_exp t]

def den (v : ℝ) := v * paletteWeight (r/v)
theorem den_eq {v : ℝ} (hv : 0 < v) :
    den v = v - r/3 - 11/4 * max (r-77/100*v) 0 ^ 2 / v := by
  have eq : max (r/v-77/100) 0 = max (r-77/100*v) 0 / v := by
    rw [← max_div_div_right hv.le, zero_div, sub_div, mul_div_cancel_right₀ _ hv.ne']
  rw [den, paletteWeight, eq]
  field_simp

theorem den_mono {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) : den v ≤ den w := by
  rw [den_eq hv, den_eq (hv.trans_le hvw)]
  apply sub_le_sub (by linarith)
  apply div_le_div₀ (by positivity) _ hv hvw
  gcongr

theorem den_pos {v : ℝ} (hv : 2/5 ≤ v) : 0 < den v :=
  lt_of_lt_of_le (by norm_num [den, r, paletteWeight, max_def]) (den_mono (by norm_num) hv)

end CountingColoring.Scalar
