module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# The finite sign reduction in the deletion estimate (Lemma 5.1)

The argument uses summation by parts in each coordinate. This is the
dual version of the truncated Poisson mixture in the paper and avoids
constructing the mixing coefficients. The polynomial signs used here are proved in
CountingColoring.Polynomial.
-/

@[expose] public section

namespace CountingColoring.Deletion

open Finset
noncomputable section

/-- Unnormalized Poisson masses. -/
def mass (x : ℝ) (n : ℕ) : ℝ := x^n / n.factorial

private theorem mass_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < mass x n := by
  have : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold mass
  positivity

private theorem ratio_step {x : ℝ} (hx : 0 < x) (p : ℕ → ℝ)
    (n : ℕ) (hr : (n+1 : ℝ) * p (n+1) ≤ x * p n) :
    p (n+1) / mass x (n+1) ≤ p n / mass x n := by
  rw [div_le_div_iff₀ (mass_pos hx _) (mass_pos hx _)]
  unfold mass
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp
  linarith only [hr]

/-- Summation by parts, starting with the equal ratios at 0 and 1. -/
theorem transfer_sign {x : ℝ} (hx : 0 < x) (p f : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hone : p 1 = x * p 0) (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n)
    {N : ℕ} (hN : 1 ≤ N)
    (htest : ∀ n, 1 ≤ n → n ≤ N → ∑ i ∈ range (n+1), mass x i * f i ≤ 0) :
    ∑ i ∈ range (N+1), p i * f i ≤ 0 := by
  have bound (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
      ∑ i ∈ range (n+1), p i * f i ≤
        p n / mass x n * ∑ i ∈ range (n+1), mass x i * f i := by
    induction n, hn using Nat.le_induction with
    | base =>
      apply le_of_eq
      simp [sum_range_succ, mass, hone]
      field_simp
    | succ n hn ih =>
      rw [sum_range_succ, sum_range_succ (fun i => mass x i * f i), mul_add]
      apply add_le_add
      · exact (ih (by omega)).trans (mul_le_mul_of_nonpos_right
          (ratio_step hx p n (hrec n)) (htest n hn (by omega)))
      · rw [← mul_assoc, div_mul_cancel₀ _ (mass_pos hx _).ne']
  exact (bound N hN le_rfl).trans (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (hp N) (mass_pos hx N).le) (htest N hN le_rfl))

/-- K_nm with the improvement on the first deletion level. -/
def kernel (n m : ℕ) : ℝ :=
  (∑ k ∈ range n, 1 / (((k:ℝ)+1) * ((k+1+m).choose (k+1) : ℝ))) +
  (if n = 0 ∧ 0 < m then 1 else 0) - (if n = 1 then 1 / ((m:ℝ)+1) else 0)

/-- Symmetrized kernel R_nm(x), subtracting the target before the tail. -/
def R (x : ℝ) (n m : ℕ) : ℝ :=
  ((if n ≤ 1 then 1 else 0) + (if m ≤ 1 then 1 else 0) : ℝ) / 2 -
    14999/10000 + (kernel n m + kernel m n) / (1 + 21*x/50)

/-- Rectangular partial sum of the bilinear form. -/
def form (x : ℝ) (p : ℕ → ℝ) (h j : ℕ) : ℝ :=
  ∑ n ∈ range (h+1), p n * ∑ m ∈ range (j+1), p m * R x n m

theorem form_symm (x : ℝ) (p : ℕ → ℝ) (h j : ℕ) :
    form x p h j = form x p j h := by
  have hsym (n m : ℕ) : R x n m = R x m n := by unfold R; ring
  unfold form
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [hsym n m, mul_left_comm]

/-- The polynomial P_hj in factored form. -/
def P (x : ℝ) (h j : ℕ) : ℝ := (1+21*x/50) * form x (mass x) h j

/-- The 120 sign tests when N = 15 suffice for every truncated
size law satisfying the marked-deletion recurrence. -/
theorem truncated_sign {x : ℝ} (hx : 0 < x) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hone : p 1 = x * p 0) (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n)
    {N : ℕ} (hN : 1 ≤ N)
    (htest : ∀ h j, 1 ≤ h → h ≤ j → j ≤ N → P x h j ≤ 0) :
    form x p N N ≤ 0 := by
  have hs (h j : ℕ) (hh : 1 ≤ h) (hj : 1 ≤ j) (hhN : h ≤ N) (hjN : j ≤ N) :
      form x (mass x) h j ≤ 0 := by
    have hpos : 0 < 1 + 21*x/50 := by positivity
    apply nonpos_of_mul_nonpos_right _ hpos
    rcases le_total h j with hle | hle
    · exact htest h j hh hle hjN
    · rw [form_symm]
      exact htest j h hj hle hhN
  unfold form
  apply transfer_sign hx p _ hp hone hrec hN
  intro h hh hhN
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [fun n m => mul_left_comm (mass x n) (p m) (R x n m), ← mul_sum]
  apply transfer_sign hx p _ hp hone hrec hN
  intro j hj hjN
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [fun n m => mul_left_comm (mass x m) (mass x n) (R x n m), ← mul_sum]
  exact hs h j hh hj hhN hjN

private theorem kernel_bound (n m : ℕ) : kernel n m ≤ n+1 := by
  have hsum : (∑ k ∈ range n, 1 / (((k:ℝ)+1) * ((k+1+m).choose (k+1) : ℝ))) ≤
      ∑ _k ∈ range n, (1:ℝ) := by
    apply sum_le_sum
    intro k _
    have hc : (1:ℝ) ≤ ((k+1+m).choose (k+1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k+1 ≤ k+1+m by omega)
    exact one_div_le_one_div_of_le (by norm_num) (one_le_mul_of_one_le_of_one_le
      (by simp) hc) |>.trans (by simp)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
  unfold kernel
  have hu : (if n = 0 ∧ 0 < m then 1 else 0 : ℝ) ≤ 1 := by split <;> norm_num
  have hv : (0:ℝ) ≤ (if n = 1 then 1 / ((m:ℝ)+1) else 0) := by split <;> positivity
  linarith

theorem R_bound {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) : R x n m ≤ n + m + 3 := by
  have h : (kernel n m + kernel m n) / (1+21*x/50) ≤ (n:ℝ) + m + 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 1 + 21*x/50)]
    exact le_trans (by linarith only [kernel_bound n m, kernel_bound m n])
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  unfold R
  split_ifs <;> linarith only [h]

private def tailTerm (p : ℕ → ℝ) (n : ℕ) : ℝ := ((n:ℝ) + 11/2) * p n

private theorem tail_step {x : ℝ} (hcap : x ≤ 5/2) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n) {n : ℕ} (hn : 16 ≤ n) :
    tailTerm p (n+1) ≤ 5/32 * tailTerm p n := by
  have hh : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hb := (hrec n).trans (mul_le_mul_of_nonneg_right hcap (hp n))
  unfold tailTerm
  push_cast
  have hprod : (16:ℝ) * (n + 13/2) ≤ ((n:ℝ)+1)*(n+11/2) := by
    nlinarith only [hh, sq_nonneg ((n:ℝ)-16)]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hprod (hp n),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (n:ℝ)+13/2 by positivity)]

private theorem tail_sum {x : ℝ} (hcap : x ≤ 5/2) (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n) (hp0 : p 0 ≤ 1)
    {N : ℕ} (hN : 16 ≤ N) :
    ∑ n ∈ Ico 16 N, tailTerm p n ≤ 1/20000 := by
  have hpbound (n : ℕ) : p n ≤ mass (5/2) n := by
    induction n with
    | zero => simpa [mass] using hp0
    | succ n ih =>
      have hratio := ratio_step (by norm_num : (0:ℝ) < 5/2) p n
        ((hrec n).trans (mul_le_mul_of_nonneg_right hcap (hp n)))
      exact (div_le_one (mass_pos (by norm_num : (0:ℝ) < 5/2) _)).mp
        (hratio.trans ((div_le_one (mass_pos (by norm_num) n)).mpr ih))
  have h16 : tailTerm p 16 ≤ (1 - 5/32) * (1/20000) := by
    unfold tailTerm
    apply le_trans (mul_le_mul_of_nonneg_left (hpbound 16) (by norm_num))
    norm_num [mass, Nat.factorial]
  have htel : (1 - 5/32) * (∑ n ∈ Ico 16 N, tailTerm p n) + tailTerm p N ≤ tailTerm p 16 := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [sum_Ico_succ_top hN]
      linarith only [ih, tail_step hcap p hp hrec hN]
  have hlast : 0 ≤ tailTerm p N := mul_nonneg (by positivity) (hp N)
  linarith only [hlast, htel, h16]

/-- The contribution of one side strip. The second index may run over
the truncated range or the whole finite support. -/
private theorem strip_bound {x : ℝ} (hx : 0 < x) (hcap : x ≤ 5/2)
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n)
    {N j : ℕ} (hN : 15 ≤ N) (hj : j ≤ N)
    (hnorm : ∑ i ∈ range (N+1), p i = 1)
    (hmean : ∑ i ∈ range (N+1), p i * i ≤ x) :
    form x p N j - form x p 15 j ≤ 1/20000 := by
  have hp0 : p 0 ≤ 1 := (single_le_sum (f := p) (fun i _ => hp i)
    (show 0 ∈ range (N+1) by simp)).trans_eq hnorm
  have hsub : range (j+1) ⊆ range (N+1) := range_mono (by omega)
  have hm : (∑ i ∈ range (j+1), p i * i) ≤ x :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mul_nonneg (hp i) (by positivity))).trans hmean
  have ht : (∑ i ∈ range (j+1), p i) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp i)).trans_eq hnorm
  unfold form
  rw [← sum_Ico_eq_sub _ (show 15+1 ≤ N+1 by omega)]
  apply le_trans _ (tail_sum hcap p hp hrec hp0 (show 16 ≤ N+1 by omega))
  apply sum_le_sum
  intro n _
  unfold tailTerm
  rw [mul_comm _ (p n)]
  apply mul_le_mul_of_nonneg_left _ (hp n)
  calc
    _ ≤ ∑ m ∈ range (j+1), (p m * ((n:ℝ)+3) + p m * m) := by
      apply sum_le_sum
      intro m _
      exact (mul_le_mul_of_nonneg_left (R_bound hx.le n m) (hp m)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (n:ℝ)+3 by positivity), hm, hcap]

/-- The full signed sum has error at most 10⁻⁴ after the finite sign test.
N bounds the support and can be increased to 15 by zero padding. -/
theorem signed_bound {x : ℝ} (hx : 0 < x) (hcap : x ≤ 5/2)
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hone : p 1 = x * p 0)
    (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n)
    {N : ℕ} (hN : 15 ≤ N) (hnorm : ∑ i ∈ range (N+1), p i = 1)
    (hmean : ∑ i ∈ range (N+1), p i * i ≤ x)
    (htest : ∀ h j, 1 ≤ h → h ≤ j → j ≤ 15 → P x h j ≤ 0) :
    form x p N N ≤ 1/10000 := by
  have hsmall := truncated_sign hx p hp hone hrec (by decide : 1 ≤ 15) htest
  have hleft := strip_bound hx hcap p hp hrec hN hN hnorm hmean
  have hright := strip_bound hx hcap p hp hrec hN le_rfl hnorm hmean
  rw [form_symm x p 15 N] at hright
  linarith only [hsmall, hleft, hright]

private def low (n : ℕ) : ℝ := if n ≤ 1 then 1 else 0

/-- The energy upper bound obtained after the level-one correction. -/
def kernelMean (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range (N+1), ∑ m ∈ range (N+1), p n * (p m * kernel n m)

private theorem form_expand {N : ℕ} (hN : 15 ≤ N)
    (p : ℕ → ℝ) (hnorm : ∑ i ∈ range (N+1), p i = 1) (x : ℝ) :
    form x p N N = p 0 + p 1 - 14999/10000 + 2 * kernelMean p N / (1 + 21*x/50) := by
  have hlow : (∑ n ∈ range (N+1), p n * low n) = p 0 + p 1 := by
    have hf : (range (N+1)).filter (fun n => n ≤ 1) = range 2 := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    simp only [low, mul_ite, mul_one, mul_zero, ← sum_filter, hf]
    simp [sum_range_succ]
  have piece (n m : ℕ) : p n * (p m * R x n m) =
      (p n * low n) * p m / 2 + (p m * low m) * p n / 2 -
      p n * p m * (14999/10000) + p n * (p m * kernel n m) / (1+21*x/50) +
      p m * (p n * kernel m n) / (1+21*x/50) := by
    unfold R low
    ring
  have hsym : (∑ n ∈ range (N+1), ∑ m ∈ range (N+1), p m * (p n * kernel m n)) =
      kernelMean p N := by rw [sum_comm]; rfl
  unfold form
  simp only [mul_sum, piece, sum_add_distrib, sum_sub_distrib, ← sum_div]
  rw [hsym]
  unfold kernelMean
  simp only [← sum_mul, ← mul_sum, hnorm, hlow, one_mul, mul_one]
  ring

private theorem mean_bound {x : ℝ} (hx : 0 ≤ x) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n)
    {N : ℕ} (hnorm : ∑ i ∈ range (N+1), p i = 1) :
    ∑ i ∈ range (N+1), p i * i ≤ x := by
  rw [sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
  calc
    _ ≤ ∑ i ∈ range N, x * p i := by
      apply sum_le_sum
      intro i _
      rw [mul_comm, Nat.cast_add, Nat.cast_one]
      exact hrec i
    _ ≤ x := by
      rw [← mul_sum]
      rw [sum_range_succ] at hnorm
      exact mul_le_of_le_one_right hx (by linarith [hp N])

/-- Conditional reduction of (5.1) to the 120 polynomial signs
and the combinatorial bound E ≤ kernelMean. The tail, normalization,
symmetrization, first moment and the degenerate case x = 0 are included. -/
theorem flow_cost {x z γ E : ℝ} (hx : 0 ≤ x) (hcap : x ≤ 5/2)
    (hγ : 1/2 + 21*x/100 ≤ γ)
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hzero : p 0 = 1/z) (hone : p 1 = x * p 0)
    (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n)
    {N : ℕ} (hN : 15 ≤ N) (hnorm : ∑ i ∈ range (N+1), p i = 1)
    (hE : 0 ≤ E) (henergy : E ≤ kernelMean p N)
    (htest : 0 < x → ∀ h j, 1 ≤ h → h ≤ j → j ≤ 15 → P x h j ≤ 0) :
    (1+x)/z + E/γ ≤ 3/2 := by
  have hbase : (1+x)/z = p 0 + p 1 := by rw [hone, hzero]; ring
  rw [hbase]
  rcases hx.eq_or_lt with h | hx'
  · subst x
    have hz (i : ℕ) : p (i+1) = 0 := by
      have hr := hrec i
      rw [zero_mul] at hr
      exact le_antisymm (nonpos_of_mul_nonpos_right hr (by positivity)) (hp _)
    have hk : kernelMean p N = 0 := by
      unfold kernelMean
      apply sum_eq_zero
      intro n _
      apply sum_eq_zero
      intro m _
      cases n <;> cases m <;> simp [hz, kernel]
    have : E = 0 := by linarith
    rw [sum_range_succ'] at hnorm
    simp [hz] at hnorm
    rw [this, zero_div, hone, zero_mul, hnorm]
    norm_num
  have hsum := signed_bound hx' hcap p hp hone hrec hN hnorm
    (mean_bound hx p hp hrec hnorm) (htest hx')
  rw [form_expand hN p hnorm x] at hsum
  have hmin : 0 < 1/2 + 21*x/100 := by positivity
  have hfrac : E / γ ≤ 2 * kernelMean p N / (1 + 21*x/50) := by
    calc
      E / γ ≤ E / (1/2 + 21*x/100) := div_le_div_of_nonneg_left hE hmin hγ
      _ ≤ kernelMean p N / (1/2 + 21*x/100) :=
        div_le_div_of_nonneg_right henergy hmin.le
      _ = _ := by
        rw [div_eq_div_iff hmin.ne' (by positivity)]
        ring
  linarith only [hsum, hfrac]

/-- The improved level-one estimate using tⱼ = z wⱼ / aⱼ. -/
theorem first_level {ι : Type*} [Fintype ι] {x z s : ℝ} (hz : 0 < z)
    (a w : ι → ℝ) (ha : ∀ i, 0 < a i) (haSum : ∑ i, a i = x)
    (hnorm : ∑ i, z * w i = z-1)
    (hl : ∀ i, 1 ≤ z*w i / a i) (hu : ∀ i, z*w i / a i ≤ z*s) :
    ∑ i, w i ^ 2 / a i ≤ s*(1-1/z) + (1/z)*(1-1/z) - s*(x/z) := by
  have hchord (i : ι) : z^2 * (w i ^ 2 / a i) ≤ (1+z*s)*(z*w i) - z*s*a i := by
    have h₁ := (le_div_iff₀ (ha i)).mp (hl i)
    have h₂ := (div_le_iff₀ (ha i)).mp (hu i)
    rw [← mul_div_assoc, div_le_iff₀ (ha i)]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hsum := sum_le_sum (s := univ) (fun i _ => hchord i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, hnorm, ← mul_sum, haSum] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < z^2 by positivity)
  exact hsum.trans_eq (by field_simp; ring)

/-- Level k counts deletions from sets of size k+1. -/
def levelFactor (k m : ℕ) : ℝ := 1 / (((k:ℝ)+1) * ((k+1+m).choose (k+1) : ℝ))

def rate (p : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ∑ m ∈ range (N+1), p m * levelFactor k m

def levelProb (p : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ∑ n ∈ range (N+1), if k < n then p n else 0

private theorem sum_levels (p : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range N, levelProb p N k * rate p N k =
      ∑ n ∈ range (N+1), ∑ m ∈ range (N+1),
        p n * (p m * ∑ k ∈ range n, levelFactor k m) := by
  simp only [levelProb, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hf : (range N).filter (fun k => k < n) = range n := by
    ext i
    simp only [mem_range, mem_filter] at *
    omega
  rw [← sum_filter, hf]
  simp only [rate, mul_sum]
  rw [sum_comm]

private theorem rate_zero (p : ℕ → ℝ) (N : ℕ) :
    rate p N 0 = ∑ m ∈ range (N+1), p m * (1 / ((m:ℝ)+1)) := by
  simp [rate, levelFactor, add_comm]

private theorem level_zero {p : ℕ → ℝ} {N : ℕ}
    (hnorm : ∑ i ∈ range (N+1), p i = 1) : levelProb p N 0 = 1 - p 0 := by
  rw [sum_range_succ'] at hnorm
  unfold levelProb
  rw [sum_range_succ']
  simp
  linarith

/-- The sum of all uncorrected levels plus the chord improvement is
exactly the expectation of K_nm for two independent size samples. -/
theorem kernelMean_eq (p : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hnorm : ∑ i ∈ range (N+1), p i = 1) :
    kernelMean p N = (∑ k ∈ range N, levelProb p N k * rate p N k)
      + p 0 * (1-p 0) - p 1 * rate p N 0 := by
  have hpos : 1-p 0 = ∑ m ∈ range (N+1), p m * (if 0 < m then 1 else 0) := by
    rw [← level_zero hnorm]
    simp [levelProb, mul_ite]
  have piece (n m : ℕ) : p n * (p m * kernel n m) =
      p n * (p m * ∑ k ∈ range n, levelFactor k m) +
      (if n = 0 then p 0 * (p m * (if 0 < m then 1 else 0)) else 0) -
      (if n = 1 then p 1 * (p m * (1 / ((m:ℝ)+1))) else 0) := by
    unfold kernel levelFactor
    by_cases hn : n = 0
    · subst n
      simp
    by_cases ho : n = 1
    · subst n
      simp [mul_sub]
    simp [hn, ho]
  rw [sum_levels, hpos, rate_zero]
  unfold kernelMean
  simp only [piece, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun n m => if n = 0 then p 0 * (p m * (if 0 < m then 1 else 0)) else 0),
      sum_comm (f := fun n m => if n = 1 then p 1 * (p m * (1 / ((m:ℝ)+1))) else 0)]
  simp [show 1 < N+1 by omega, mul_sum]


/-- Local deletion assumptions imply the energy input of flow_cost.
Here j indexes a transition at level k, ρ is the weight of its source
set, and w is the probability that the deletion path uses it.
The list of vertices of the initial hard-core graph has size at most N.
The level with k = 0 is treated by the chord estimate. -/
theorem energy_le_kernelMean {E : ℕ → Type*} [∀ k, Fintype (E k)]
    {x z : ℝ} (hz : 0 < z) (p : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hnorm : ∑ i ∈ range (N+1), p i = 1)
    (hzero : p 0 = 1/z) (hone : p 1 = x * p 0)
    (ρ w : ∀ k, E k → ℝ)
    (hρ : ∀ k j, 0 < ρ k j) (hw : ∀ k j, 0 ≤ w k j)
    (hmass : ∑ j, ρ 0 j = x)
    (hlevel : ∀ k < N, ∑ j, w k j = levelProb p N k)
    (hl : ∀ j, 1 ≤ z*w 0 j / ρ 0 j)
    (hu : ∀ k < N, ∀ j, w k j / ρ k j ≤ rate p N k) :
    ∑ k ∈ range N, ∑ j, w k j ^ 2 / ρ k j ≤ kernelMean p N := by
  have h0 : 0 < N := by omega
  have heq : ∑ j, z * w 0 j = z-1 := by
    rw [← mul_sum, hlevel 0 h0, level_zero hnorm, hzero, mul_sub, mul_one,
      ← mul_div_assoc, mul_one, div_self hz.ne']
  have hu0 (j : E 0) : z*w 0 j / ρ 0 j ≤ z * rate p N 0 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hu 0 h0 j) hz.le
  have hfirst := first_level hz (ρ 0) (w 0) (hρ 0) hmass heq hl hu0
  have hrest (k : ℕ) (hk : k < N) :
      ∑ j, w k j ^ 2 / ρ k j ≤ levelProb p N k * rate p N k := by
    rw [← hlevel k hk, sum_mul]
    apply sum_le_sum
    intro j _
    rw [sq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hu k hk j) (hw k j)
  rw [kernelMean_eq p hN hnorm]
  have hmem : 0 ∈ range N := mem_range.mpr h0
  have hle := sum_le_sum (s := (range N).erase 0)
    (fun k hk => hrest k (mem_range.mp (mem_of_mem_erase hk)))
  rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ (fun k => levelProb p N k * rate p N k) hmem]
  rw [level_zero hnorm, hone, hzero, ← mul_div_assoc, mul_one]
  linarith only [hfirst, hle]

end
end CountingColoring.Deletion
