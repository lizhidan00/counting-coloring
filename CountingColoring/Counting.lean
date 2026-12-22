module

public import CountingColoring.Colorings
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Certified intervals, stopping, and the depth budget in Section 2. -/

@[expose] public section
namespace CountingColoring
open Finset
noncomputable section
variable {n q d : ℕ} {G : SimpleGraph (Fin n)} {L : Lists n q}
    {σ : Coloring n q} {lo hi : ℕ → ℝ} {ε x B : ℝ}

/-- The reciprocal product of the lower endpoints gives the upper count, and conversely. -/
def fromEndpoints (n : ℕ) (a : ℕ → ℝ) : ℝ := 1 / ∏ i ∈ range n, a i

/-- Only enclosure is required, even when the radius is too small for contraction. -/
theorem count_enclosure (legal : σ ∈ solutions G L)
    (encl : ∀ i < n, 0 < lo i ∧ lo i ≤ marginal G L σ i ∧ marginal G L σ i ≤ hi i) :
    fromEndpoints n hi ≤ (solutions G L).card ∧
      ((solutions G L).card : ℝ) ≤ fromEndpoints n lo := by
  have lp : 0 < ∏ i ∈ range n, lo i :=
    prod_pos fun i hi' => (encl i (mem_range.mp hi')).1
  have low : (∏ i ∈ range n, lo i) ≤ ∏ i ∈ range n, marginal G L σ i :=
    prod_le_prod₀ (fun i h => (encl i (mem_range.mp h)).1.le)
      fun i h => (encl i (mem_range.mp h)).2.1
  have high : (∏ i ∈ range n, marginal G L σ i) ≤ ∏ i ∈ range n, hi i :=
    prod_le_prod₀ (fun i _ => (marginal_pos legal i).le)
      fun i h => (encl i (mem_range.mp h)).2.2
  have h := one_div_le_one_div_of_le (lp.trans_le low) high
  have l := one_div_le_one_div_of_le lp low
  rw [chain_rule legal, one_div_one_div] at h l
  exact ⟨h, l⟩

/-- A successful interval test certifies the actual number of list colorings. -/
theorem stopping_sound (legal : σ ∈ solutions G L) (hε : 0 ≤ ε)
    (encl : ∀ i < n, 0 < lo i ∧ lo i ≤ marginal G L σ i ∧ marginal G L σ i ≤ hi i)
    (stop : fromEndpoints n lo ≤ (1 + ε) * fromEndpoints n hi) :
    ((solutions G L).card : ℝ) ≤ fromEndpoints n lo ∧
      fromEndpoints n lo ≤ (1 + ε) * (solutions G L).card := by
  obtain ⟨h, l⟩ := count_enclosure legal encl
  exact ⟨l, stop.trans (mul_le_mul_of_nonneg_left h (by positivity))⟩

/-- An algebraic substitute for the logarithms in the paper.
Bernoulli gives (1-x)^n ≥ 1-ε/4, and (1-x)^n(1+x)^n ≤ 1. -/
theorem budget_ratio (hx : 0 ≤ x) (hx' : x < 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (budget : 4 * n * x ≤ ε) : (1+x)^n ≤ (1+ε) * (1-x)^n := by
  have low : 1 - ε/4 ≤ (1-x)^n := by
    have a := one_add_mul_le_pow (a := -x) (by linarith) n
    rw [← sub_eq_add_neg] at a
    linarith
  have sq : 1 - ε/2 ≤ (1-x)^n * (1-x)^n := by
    have h := mul_self_le_mul_self (show 0 ≤ 1 - ε/4 by linarith) low
    nlinarith [sq_nonneg ε]
  have h1 : 1 ≤ (1+ε) * (1-x)^n * (1-x)^n := by
    have h := mul_le_mul_of_nonneg_left sq (show 0 ≤ 1+ε by linarith)
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hε')]
  apply le_of_mul_le_mul_right _ (pow_pos (sub_pos.mpr hx') n)
  apply le_trans _ h1
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith [sq_nonneg x])

/-- The returned pair encloses the true probability and lies within relative error x. -/
def Within (p l u x : ℝ) : Prop := (1-x)*p ≤ l ∧ l ≤ p ∧ p ≤ u ∧ u ≤ (1+x)*p

theorem test_passes {p : ℕ → ℝ} (hp : ∀ i < n, 0 < p i)
    (h : ∀ i < n, Within (p i) (lo i) (hi i) x)
    (hx : 0 ≤ x) (hx' : x < 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (budget : 4 * n * x ≤ ε) :
    fromEndpoints n lo ≤ (1+ε) * fromEndpoints n hi := by
  have lp (i) (hi' : i < n) := (mul_pos (sub_pos.mpr hx') (hp i hi')).trans_le (h i hi').1
  have low : (1-x)^n * (∏ i ∈ range n, p i) ≤ ∏ i ∈ range n, lo i := by
    have hprod : (∏ i ∈ range n, (1-x)*p i) ≤ ∏ i ∈ range n, lo i :=
      prod_le_prod₀ (fun i a => mul_nonneg (by linarith) (hp i (mem_range.mp a)).le)
        fun i a => (h i (mem_range.mp a)).1
    simpa only [prod_mul_distrib, prod_const, card_range] using hprod
  have high : (∏ i ∈ range n, hi i) ≤ (1+x)^n * (∏ i ∈ range n, p i) := by
    have hprod : (∏ i ∈ range n, hi i) ≤ ∏ i ∈ range n, (1+x)*p i :=
      prod_le_prod₀ (fun i a => (hp i (mem_range.mp a)).le.trans (h i (mem_range.mp a)).2.2.1)
        fun i a => (h i (mem_range.mp a)).2.2.2
    simpa only [prod_mul_distrib, prod_const, card_range] using hprod
  have pl : 0 < ∏ i ∈ range n, lo i := prod_pos fun i a => lp i (mem_range.mp a)
  have pu : 0 < ∏ i ∈ range n, hi i :=
    prod_pos fun i a => (hp i (mem_range.mp a)).trans_le (h i (mem_range.mp a)).2.2.1
  have pp : 0 < ∏ i ∈ range n, p i := prod_pos fun i a => hp i (mem_range.mp a)
  unfold fromEndpoints
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ pl pu, one_mul]
  apply high.trans
  apply (mul_le_mul_of_nonneg_right (budget_ratio hx hx' hε hε' budget) pp.le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left low (by positivity)

/-- A local error recurrence suffices for the depth cap, expressed without real logarithms. -/
theorem depth_error {e : ℕ → ℝ} (start : e 0 ≤ B)
    (step : ∀ k < d, 2 * e (k+1) ≤ e k) : 2^d * e d ≤ B := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step d (Nat.lt_succ_self d)) (by positivity)).trans
      (ih fun k hk => step k (Nat.lt_succ_of_lt hk))

/-- Section 2, including the stopping test. The error bounds are supplied by the
marginal recursion and the depth condition is exactly the integer form of (2.8). -/
theorem count_at_depth (legal : σ ∈ solutions G L) (hn : 0 < n)
    (hε : 0 < ε) (hε' : ε ≤ 1) {e : ℕ → ℝ} (he : 0 ≤ e d) (start : e 0 ≤ B)
    (step : ∀ k < d, 2 * e (k+1) ≤ e k) (depth : 4 * n * B ≤ 2^d * ε)
    (marg : ∀ i < n, Within (marginal G L σ i) (lo i) (hi i) (e d)) :
    fromEndpoints n lo ≤ (1 + ε) * fromEndpoints n hi ∧
      ((solutions G L).card : ℝ) ≤ fromEndpoints n lo ∧
      fromEndpoints n lo ≤ (1 + ε) * (solutions G L).card := by
  have budget : 4 * n * e d ≤ ε := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^d by positivity)
    calc
      _ = 4 * n * (2^d * e d) := by ring
      _ ≤ 4 * n * B := mul_le_mul_of_nonneg_left (depth_error start step) (by positivity)
      _ ≤ _ := depth
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have lt : e d < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') he]
  have stop := test_passes (fun i _ => marginal_pos legal i) marg he lt hε.le hε' budget
  refine ⟨stop, stopping_sound legal hε.le (fun i ai => ?_) stop⟩
  obtain ⟨l, a, b, _⟩ := marg i ai
  exact ⟨(mul_pos (sub_pos.mpr lt) (marginal_pos legal i)).trans_le l, a, b⟩

end
end CountingColoring
