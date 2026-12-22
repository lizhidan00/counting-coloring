module

public import CountingColoring.Scalar
public import CountingColoring.Cover

/-! Exact relation of the integer bounds to their real counterparts. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Boxes
open Scalar Real EmptySet Inverse

def v (a : ℕ) := (a:ℝ) / N
theorem pN : (0:ℝ) < N := by norm_num [N]
theorem vn (a : ℕ) : 0 ≤ v a := by unfold v; positivity
@[simp] theorem vN : v N = 1 := div_self pN.ne'
@[simp] theorem v0 : v 0 = 0 := by simp [v]
theorem vm : Monotone v :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) pN.le

theorem round_up (x y : ℕ) (hy : (0:ℝ) < y) : (x:ℝ) / y ≤ ↑(x/y+1) := by
  apply (div_le_iff₀ hy).mpr
  exact_mod_cast (Nat.lt_mul_div_succ x (Nat.cast_pos.mp hy)).le.trans_eq (Nat.mul_comm _ _)
theorem round_down (x y : ℕ) (hy : (0:ℝ) < y) : (↑(x/y):ℝ) ≤ (x:ℝ)/y := by
  apply (le_div_iff₀ hy).mpr
  exact_mod_cast Nat.div_mul_le_self x y

theorem sat (x y : ℕ) : (↑(x-y):ℝ) = max ((x:ℝ)-y) 0 := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem ve3 {x : ℕ} (h : x ≤ 3*N) : v x ≤ 3 := by
  rw [v, div_le_iff₀ pN]
  exact_mod_cast h

theorem cast_ep (j : ℕ) : (ep j : ℝ) = en (v j) * N^4 := by
  have h := pN
  unfold ep en v
  push_cast
  field_simp

theorem cast_eqn {j : ℕ} (hj : j ≤ 3*N) : (eqn j : ℝ) = ed (v j) * N^3 := by
  have h := pN
  unfold eqn
  rw [sat]
  push_cast
  conv_rhs => rw [← max_eq_left (mul_nonneg (ed_pos (ve3 hj)).le (pow_nonneg h.le 3))]
  congr 1
  unfold ed v
  field_simp

theorem cast_fd (w : ℕ) : (fd w : ℝ) = Scalar.fd (v w) * N^3 := by
  have h := pN
  unfold fd Scalar.fd v
  push_cast
  field_simp

theorem cast_fw (w : ℕ) : (fw w : ℝ) = (1+v w) * fn (v w) * N^4 := by
  have h := pN
  unfold fw fn v
  push_cast
  field_simp

theorem arg_bound (a Y Z : ℕ) :
    v a * f (v a * (v Y * v Z / r)) / (r + v a) ≤ v (arg a Y Z) := by
  have hn := pN
  let w := 25*a*Y*Z / (11*N*N) + 1
  have hw : v a * (v Y * v Z / r) ≤ v w := by
    have h := round_up (25*a*Y*Z) (11*N*N) (by push_cast; positivity)
    apply le_trans _ (div_le_div_of_nonneg_right h hn.le)
    push_cast
    unfold v r
    field_simp
    exact le_rfl
  have hfd : 0 < Scalar.fd (v w) := by
    have := vn w
    unfold Scalar.fd
    positivity
  have hdiv : (0:ℝ) < ↑((11*N+25*a)*fd w) := by
    push_cast
    rw [cast_fd]
    positivity
  have fact := f_mono (mul_nonneg (vn a) (div_nonneg (mul_nonneg (vn Y) (vn Z)) rp.le)) hw
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fact.trans (f_bound (vn w))) (vn a))
    (add_nonneg rp.le (vn a))) ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (round_up (25*a*fw w) _ hdiv) hn.le)
  apply le_of_eq
  push_cast
  rw [cast_fw, cast_fd]
  unfold r
  simp only [v]
  field_simp
  ring

theorem lower_bound {a Y Z : ℕ} (hg : arg a Y Z ≤ 3*N) :
    v (lower a (arg a Y Z)) ≤ palette (v a) (v Y * v Z / r) := by
  let j := arg a Y Z
  have hn := pN
  have he : 0 < en (v j) := by have := vn j; unfold en; positivity
  have hd := ed_pos (ve3 hg)
  have h1 : (0:ℝ) < ↑(25*ep j) := by push_cast; rw [cast_ep]; positivity
  have ha := arg_bound a Y Z
  have hex := (exp_le_exp.mpr ha).trans (exp_bound (vn j) (ve3 hg))
  unfold palette
  rw [exp_neg]
  refine le_trans (div_le_div_of_nonneg_right (round_down ((11*N+25*a)*eqn j*N) _ h1) hn.le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (exp_pos _) hex) (add_nonneg rp.le (vn a)) |>.trans_eq
      (by rw [one_div]))
  apply le_of_eq
  push_cast
  rw [cast_ep, cast_eqn hg]
  unfold r
  simp only [v]
  field_simp

theorem tail_bound {x : ℕ} (hx : x ≤ 3*N) : mass (v x) ≤ v (tail x) := by
  have hn := pN
  have hden : (0:ℝ) < eqn x := by rw [cast_eqn hx]; exact mul_pos (ed_pos (ve3 hx)) (by positivity)
  have hd := ed_pos (ve3 hx)
  have he : exp (v x) ≤ v (ep x / eqn x + 1) := by
    refine (exp_bound (vn x) (ve3 hx)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (round_up (ep x) _ hden) hn.le)
    rw [cast_ep, cast_eqn hx]
    field_simp
    exact le_rfl
  unfold tail v mass at *
  rw [sat]
  apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)
  rw [Nat.cast_add N x, sub_div, add_div, div_self hn.ne']
  linarith

end CountingColoring.Boxes
