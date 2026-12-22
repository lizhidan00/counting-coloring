module

public import CountingColoring.Star

/-! Uniform error from inflating the two arguments of the star bound.
The estimate is also valid at zero activity. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Scalar
open Real EmptySet

private theorem exp_four : exp 4 ≤ 256 := by
  have h : exp (1/2) ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-(1/2))) (exp_pos (1/2)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hh
    linarith
  have h' := pow_le_pow_left₀ (exp_pos _).le h 8
  rw [← Real.exp_natCast_mul] at h'
  norm_num at h'
  convert h' using 2

private theorem mass_increment {x y : ℝ} (h : x ≤ y) (hy : y ≤ 4) :
    mass y - mass x ≤ 256 * (y-x) := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,sub_add_cancel] at hh
  have he : exp y ≤ 256 := (exp_le_exp.mpr hy).trans exp_four
  unfold mass
  linarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h)]

/-- The cleared numerator of the difference has one nonpositive term,
so the bound does not require dividing by a lower bound on t. -/
theorem psi_increment {a b m n : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hab : a ≤ b) (hmn : m ≤ n) :
    ψ b (b+n) ≤ ψ a (a+m) + (2*(b-a) + (n-m)) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [ψ_zero,zero_add]
    rcases hab.eq_or_lt with h|h
    · subst b
      rw [ψ_zero]
      linarith
    have hn := hm.trans hmn
    have h₁ : 0 < b * (3*(b+n)-2*b) + (2*(b+n)-b) :=
      add_pos_of_nonneg_of_pos (mul_nonneg h.le (by linarith)) (by linarith)
    apply le_trans (b := 2*b) _ (by linarith)
    rw [ψ,div_le_iff₀ h₁]
    linarith only [mul_nonneg h.le
      (show 0 ≤ 2*(b*(b+3*n))+(b+n) by positivity)]
  have hb := h.trans_le hab
  have hn := hm.trans hmn
  let A := a*(a+3*m)+(a+2*m)
  let B := b*(b+3*n)+(b+2*n)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hAm : a+2*m ≤ A := le_add_of_nonneg_left (by positivity)
  have hBn : b+3*n ≤ 2*B := by unfold B; nlinarith
  have hAa : a ≤ A := le_trans (by linarith) hAm
  have hBa : a ≤ B :=
    hab.trans (le_trans (by linarith : b ≤ b+2*n) (le_add_of_nonneg_left (by positivity)))
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul hBn hAm (by positivity) (by positivity)) (sub_nonneg.mpr hab)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hBa hAa ha hB.le) (sub_nonneg.mpr hmn)
  have h₃ := mul_nonneg (mul_nonneg ha hm) (sub_nonneg.mpr hab)
  simp only [ψ,show 3*(a+m)-2*a = a+3*m by ring,show 3*(b+n)-2*b = b+3*n by ring,
    show 2*(a+m)-a = a+2*m by ring,show 2*(b+n)-b = b+2*n by ring]
  rw [div_add' _ _ _ hA.ne',div_le_div_iff₀ hB hA]
  unfold A B at *
  linarith only [h₁,h₂,h₃]

theorem psi_error {D t x : ℝ} (hd : 1000000000000 ≤ D)
    (ht : t ∈ Set.Icc (0:ℝ) 3) (hx : x ∈ Set.Icc (0:ℝ) 3) :
    let s := 1+4/D
    EmptySet.ψ (s*t) (s*t + mass (s*x)) ≤ EmptySet.ψ t (t+mass x) + tol := by
  let s := 1+4/D
  have hp : 0 < D := by linarith
  have hs : 0 ≤ (4:ℝ)/D := by positivity
  have he : 4/D ≤ 1/100000000000 := (div_le_iff₀ hp).mpr (by linarith)
  have grow (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 3) :
      z ≤ s*z ∧ s*z-z ≤ 3/100000000000 := by
    unfold s
    exact ⟨le_mul_of_one_le_left hz.1 (by linarith),
      by linarith only [mul_le_mul he hz.2 hz.1 (by norm_num)]⟩
  obtain ⟨ht₁,ht₂⟩ := grow t ht
  obtain ⟨hx₁,hx₂⟩ := grow x hx
  have h := mass_increment hx₁ (by linarith [hx.2])
  refine (psi_increment ht.1 (mass_pos x) ht₁ (mass_mono hx.1 hx₁)).trans ?_
  unfold tol
  linarith

end CountingColoring.Scalar
