module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Checking lower bounds by subtracting squares

Coefficients are in ascending order. The certificate for a polynomial
supplies two natural numbers a and b. At each Horner step the checker
extracts a nonnegative multiple of (b x - a)² and discards a nonnegative
multiple of x². All checks are made on integers.
-/

@[expose] public section

namespace CountingColoring.Squares

/-- Horner evaluation of an integer polynomial over the reals. -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: tail, x => (c : ℝ) + x * ev tail x

/-- Success and the two coefficients of an affine lower bound. -/
def lower (a b : ℕ) : List ℤ → Bool × ℤ × ℤ
  | [] => (true, 0, 0)
  | c :: tail =>
    match lower a b tail with
    | (ok, u, v) =>
      let k : ℤ := ↑(v.toNat / (b * b))
      (ok && decide (0 ≤ v), c - k * a * a, u + 2 * k * a * b)

/-- Check that the final affine bound has nonnegative coefficients. -/
def check (p : List ℤ) (a b : ℕ) : Bool :=
  match lower a b p with
  | (ok, u, v) => ok && decide (0 ≤ u) && decide (0 ≤ v)

/-- Integer division guarantees that the remaining quadratic coefficient
is nonnegative. The choice b = 0 also works, yielding k = 0. -/
lemma remainder {v : ℤ} (hv : 0 ≤ v) (b : ℕ) :
    (↑(v.toNat / (b * b)) : ℤ) * b * b ≤ v := by
  have h := Nat.div_mul_le_self v.toNat (b * b)
  have h' : (↑(v.toNat / (b * b) * (b * b)) : ℤ) ≤ ↑v.toNat := by exact_mod_cast h
  rw [Int.toNat_of_nonneg hv, Nat.cast_mul, Nat.cast_mul, ← mul_assoc] at h'
  exact h'

theorem lower_sound {p : List ℤ} {a b : ℕ} {x : ℝ} {u v : ℤ}
    (hx : 0 ≤ x) (h : lower a b p = (true, u, v)) :
    (u : ℝ) + x * v ≤ ev p x := by
  induction p generalizing u v with
  | nil =>
    simp [lower] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ev]
  | cons c t ih =>
    rcases heq : lower a b t with ⟨ok, d, e⟩
    rw [lower, heq] at h
    simp only [Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hok, he⟩, hu, hv⟩ := h
    subst ok
    subst u
    subst v
    let k : ℤ := ↑(e.toNat / (b * b))
    have hk : 0 ≤ k := by unfold k; positivity
    have hr : (k : ℝ) * b * b ≤ (e : ℝ) := by
      exact_mod_cast (remainder he b)
    have hsq := mul_nonneg (show (0 : ℝ) ≤ k by exact_mod_cast hk)
      (sq_nonneg ((b : ℝ) * x - a))
    have hrem := mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg x)
    have htail := mul_le_mul_of_nonneg_left (ih heq) hx
    change ((↑(c - k * a * a) : ℝ) + x * ↑(d + 2 * k * a * b)) ≤ _
    rw [ev]
    push_cast
    linarith only [htail, hsq, hrem]

/-- A successful check proves nonnegativity on the entire positive ray,
including zero. -/
theorem sound {p : List ℤ} {a b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : check p a b = true) : 0 ≤ ev p x := by
  rcases heq : lower a b p with ⟨ok, u, v⟩
  rw [check, heq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hu⟩, hv⟩ := h
  subst ok
  exact le_trans (by positivity) (lower_sound hx heq)

end CountingColoring.Squares
