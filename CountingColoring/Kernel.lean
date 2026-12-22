module

public import CountingColoring.Deletion

/-! Exact integer evaluation of the deletion kernel on the finite grid. -/

@[expose] public section

namespace CountingColoring.Deletion

open Finset

/-- A common denominator for all terms with n,m ≤ 15. -/
def scale : ℕ := Nat.factorial 30

/-- Use factorials for kernel evaluation instead of Pascal recursion. -/
def fastChoose (k m : ℕ) : ℕ := (k + m).factorial / (k.factorial * m.factorial)

/-- The scaled sum of the deletion terms indexed by 1 ≤ k ≤ n. -/
def scaledSum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => scaledSum m k + scale / ((k+1) * fastChoose (k+1) m)

/-- Integer form of K_nm, including the level-one correction. -/
def scaledK (n m : ℕ) : ℤ :=
  (scaledSum m n : ℤ) + (if n = 0 ∧ 0 < m then (scale : ℤ) else 0) -
    (if n = 1 then ((scale / (m + 1) : ℕ) : ℤ) else 0)

theorem fastChoose_eq (k m : ℕ) : fastChoose k m = (k + m).choose k := by
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, fastChoose]

private theorem denominator_dvd {k m : ℕ} (hk : 0 < k) (hkm : k + m ≤ 30) :
    k * (k + m).choose k ∣ scale := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
  rw [Nat.add_sub_cancel_left] at h
  refine Nat.dvd_trans ?_ (Nat.factorial_dvd_factorial hkm)
  rw [← h, Nat.mul_comm k]
  exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hk le_rfl))
    (Nat.dvd_mul_right _ _)

private theorem cast_scale_div {d : ℕ} (hd : d ∣ scale) :
    ((scale / d : ℕ) : ℝ) = (scale : ℝ) / d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.factorial_pos 30)
  apply (eq_div_iff (show (d : ℝ) ≠ 0 by positivity)).mpr
  exact_mod_cast Nat.div_mul_cancel hd

theorem scaledSum_eq {n m : ℕ} (hn : n ≤ 15) (hm : m ≤ 15) :
    (scaledSum m n : ℝ) = (scale : ℝ) *
      ∑ k ∈ range n, 1 / (((k : ℝ) + 1) * ((k+1+m).choose (k+1) : ℝ)) := by
  induction n with
  | zero => simp [scaledSum]
  | succ n ih =>
    rw [scaledSum, Nat.cast_add, ih (by omega), sum_range_succ, mul_add,
      fastChoose_eq, cast_scale_div (denominator_dvd (Nat.succ_pos n) (by omega)),
      Nat.cast_mul, Nat.cast_succ, ← mul_div_assoc, mul_one]

/-- Every division in the integer evaluation is exact. The proof uses
k ∣ k! and the factorial identity for binomial coefficients. -/
theorem scaledK_eq {n m : ℕ} (hn : n ≤ 15) (hm : m ≤ 15) :
    (scaledK n m : ℝ) = scale * kernel n m := by
  have hd : m + 1 ∣ scale := Nat.dvd_factorial (Nat.succ_pos m) (by omega : m + 1 ≤ 30)
  unfold scaledK kernel
  rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, scaledSum_eq hn hm, mul_sub, mul_add]
  simp only [apply_ite ((↑) : ℤ → ℝ), Int.cast_natCast, Int.cast_zero, cast_scale_div hd,
    Nat.cast_add, Nat.cast_one, mul_ite, mul_one, mul_zero, ← mul_div_assoc]

end CountingColoring.Deletion
