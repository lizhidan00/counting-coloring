module

public import CountingColoring.Rounding

/-! Upper and lower endpoints of the factors of the scalar test. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Boxes
open Scalar Real EmptySet Inverse

def amplitude (a : ℝ) := 4*a/(1+a)^2
def bcap (a A y p z Z : ℝ) :=
  1-p/3 - a*y/2*(1-Z/3) - 11/4*y*(1-A/2)*max (z-77/100) 0 ^ 2

theorem b_cast {a A y p z Z : ℕ} (ha : A ≤ N) (hp : p ≤ N) (hz : Z ≤ N) :
    bcap (v a) (v A) (v y) (v p) (v z) (v Z) ≤ (bnum a A y p z Z : ℝ)/(240000*N^4) := by
  have hn := pN
  have eq : max (v z-77/100) 0 = (↑(100*z-77*N):ℝ)/(100*N) := by
    rw [sat]
    push_cast
    rw [← max_div_div_right (by positivity), zero_div]
    unfold v
    congr 1
    field_simp
  unfold bnum bcap
  rw [eq]
  conv_rhs => rw [sat]
  apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  push_cast
  rw [Nat.cast_sub (show p ≤ 3*N by omega), Nat.cast_sub (show Z ≤ 3*N by omega),
    Nat.cast_sub (show A ≤ 2*N by omega)]
  push_cast
  unfold v
  apply le_of_eq
  field_simp
  ring

theorem ell_cast {e : ℕ} (he : 2/5 ≤ v e) :
    (lnum e : ℝ)/(120000*e*N) = den (v e) := by
  have hn := pN
  have hp : 0 < v e := by linarith
  have ep : (0:ℝ) < e := (div_pos_iff_of_pos_right hn).mp hp
  have eq : max (r-77/100*v e) 0 = (↑(44*N-77*e):ℝ)/(100*N) := by
    rw [sat]
    push_cast
    rw [← max_div_div_right (by positivity), zero_div]
    unfold v r
    congr 1
    field_simp
    ring
  unfold lnum
  rw [sat, ← max_div_div_right (by positivity), zero_div]
  conv_rhs => rw [← max_eq_left (den_pos he).le]
  congr 1
  rw [den_eq hp, eq]
  push_cast
  unfold r v
  field_simp
  ring

theorem psi_cast {t m : ℕ} (ht : 0 < t) :
    ψ (v t) (v t + v m) = ((t:ℝ)*(t+3*m)) / (t*(t+3*m)+N*(t+2*m) : ℝ) := by
  have hn := pN
  unfold ψ
  rw [show 3*(v t + v m) - 2*v t = v t + 3*v m by ring,
      show 2*(v t + v m) - v t = v t + 2*v m by ring]
  unfold v
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp

theorem compare_sound {A b e t m : ℕ} (he : 2/5 ≤ v e) (ht : 0 < t)
    (h : compare A b e t m = true) :
    amplitude (v A) * ψ (v t) (v t + v m) * ((b:ℝ)/(240000*N^4)) ≤ 999/1000 * den (v e) := by
  have hn := pN
  have hep : 0 < v e := by linarith
  have ep : (0:ℝ) < e := (div_pos_iff_of_pos_right hn).mp hep
  simp only [compare, decide_eq_true_eq] at h
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hc
  rw [← ell_cast he, psi_cast ht, amplitude, v]
  field_simp
  apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
  linarith only [hc]

theorem total_bound (A P : ℕ) : v A * v P / r ≤ v (total A P) := by
  have hn := pN
  apply le_trans _ (div_le_div_of_nonneg_right
    (round_up (25*A*P) (11*N) (by push_cast; positivity)) hn.le)
  unfold v r
  push_cast
  field_simp
  exact le_rfl

theorem root_bound {A y P z : ℕ} (hr : rad y P z ≤ root (rad y P z) ^ 2) :
    v A / r * √(max (v P ^ 2 - v y * max (2*v z-1) 0) 0) ≤ v (exArg A (rad y P z)) := by
  have hn := pN
  have eq : max (2*v z-1) 0 = (↑(2*z-N):ℝ)/N := by
    rw [sat, ← max_div_div_right hn.le, zero_div]
    push_cast
    unfold v
    congr 1
    field_simp
  have h : √(max (v P ^ 2 - v y * max (2*v z-1) 0) 0) ≤ v (root (rad y P z)) := by
    rw [sqrt_le_iff, eq]
    refine ⟨vn _, max_le ?_ (sq_nonneg _)⟩
    have h₁ : P^2 ≤ root (rad y P z)^2 + y*(2*z-N) := Nat.sub_le_iff_le_add.mp hr
    have h₂ := Nat.cast_le (α := ℝ) |>.mpr h₁
    push_cast at h₂
    unfold v
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left h (div_nonneg (vn A) rp.le)).trans ?_
  rw [div_mul_eq_mul_div]
  exact total_bound _ _

end CountingColoring.Boxes
