module

public import CountingColoring.Kernel
public import CountingColoring.Squares
public import Mathlib.Data.Nat.Cast.Field

/-!
# Integer certificates for the 120 polynomial signs of Lemma 5.1

Clear all denominators in the *negative* of the paper's P. The two
coefficients at (n,m) are placed at consecutive degrees n+m and n+m+1.
Synthetic division by a square works on the entire nonnegative axis, so
this verification needs no subdivision and no external coefficient file.
-/

@[expose] public section
namespace CountingColoring.Deletion
open Finset Squares

def addPoly : List ℤ → List ℤ → List ℤ
  | [], r => r
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a+b) :: addPoly s t

def shiftPoly (p : List ℤ) : ℕ → List ℤ
  | 0 => p
  | k+1 => 0 :: shiftPoly p k

/-- Sum of x^k times the k-th polynomial, for k from zero through n inclusive. -/
def series (f : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => f 0
  | k+1 => addPoly (series f k) (shiftPoly (f (k+1)) (k+1))

def factor (n : ℕ) : ℕ := Nat.factorial 15 / n.factorial
def offset (n m : ℕ) : ℤ :=
  14999 - 5000 * ((if n ≤ 1 then 1 else 0) + (if m ≤ 1 then 1 else 0))

def entry (n m : ℕ) : List ℤ :=
  let w := (factor n : ℤ) * factor m
  let u := offset n m * scale
  [50 * w * (u - 10000 * (scaledK n m + scaledK m n)), 21 * w * u]

def rectangle (h j : ℕ) : List ℤ :=
  series (fun n => series (entry n) j) h

def signTest (h j : ℕ) : Bool :=
  let p := addPoly [-1] (rectangle h j)
  if h = 2 then
    if j ≤ 4 then check p 3 5 else check p 61 100
  else if h = 3 then check p 31 50 else check p 5 8

theorem ev_add (p q : List ℤ) (x : ℝ) :
    ev (addPoly p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [addPoly, ev]
  | cons a s ih =>
    cases q with
    | nil => simp [addPoly, ev]
    | cons b t =>
      simp only [addPoly, ev, Int.cast_add, ih]
      ring

theorem ev_shift (p : List ℤ) (n : ℕ) (x : ℝ) :
    ev (shiftPoly p n) x = x^n * ev p x := by
  induction n with
  | zero => simp [shiftPoly]
  | succ k ih =>
    simp [shiftPoly, ev, ih, pow_succ]
    ring

theorem ev_series (f : ℕ → List ℤ) (n : ℕ) (x : ℝ) :
    ev (series f n) x = ∑ k ∈ range (n+1), x^k * ev (f k) x := by
  induction n with
  | zero => simp [series]
  | succ k ih => rw [series, ev_add, ev_shift, ih, sum_range_succ _ (k+1)]

noncomputable def multiplier : ℝ :=
  500000 * scale * (Nat.factorial 15 : ℝ)^2

private theorem factor_eq {n : ℕ} (hn : n ≤ 15) :
    (factor n : ℝ) = (Nat.factorial 15 : ℝ) / n.factorial := by
  have h : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact Nat.cast_div (Nat.factorial_dvd_factorial hn) h.ne'

private theorem offset_eq (n m : ℕ) :
    (offset n m : ℝ) = 14999 - 5000 *
      ((if n ≤ 1 then 1 else 0 : ℝ) + (if m ≤ 1 then 1 else 0 : ℝ)) := by
  simp [offset, apply_ite (Int.cast : ℤ → ℝ)]

theorem ev_entry {x : ℝ} (hx : 0 ≤ x) {n m : ℕ} (hn : n ≤ 15) (hm : m ≤ 15) :
    ev (entry n m) x = -multiplier * (1 + 21*x/50) * R x n m / (n.factorial * (m.factorial : ℝ)) := by
  have ha : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hb : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hp : 0 < 1 + 21*x/50 := by positivity
  simp only [entry, ev, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, factor_eq hn, factor_eq hm, scaledK_eq hn hm, scaledK_eq hm hn,
    offset_eq, mul_zero, add_zero, R, multiplier]
  field_simp
  ring

theorem ev_rectangle {x : ℝ} (hx : 0 ≤ x) {h j : ℕ} (hh : h ≤ 15) (hj : j ≤ 15) :
    ev (rectangle h j) x = -multiplier * P x h j := by
  rw [P, ← mul_assoc, rectangle, ev_series, form, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [ev_series, mul_sum, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [ev_entry hx (by have := mem_range.mp hn; omega) (by have := mem_range.mp hm; omega),
    mass, mass]
  ring

/- All 120 checks, evaluated by the kernel on exactly the functions above.
The extra subtraction of one from the constant coefficient gives strict signs. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
theorem grid :
    ((List.range 15).all fun i => (List.range 15).all fun j =>
      decide (j < i) || signTest (i+1) (j+1)) = true := by
  decide +kernel

theorem test_passed {h j : ℕ} (hl : 1 ≤ h) (hle : h ≤ j) (hj : j ≤ 15) :
    signTest h j = true := by
  have hi := List.all_eq_true.mp grid (h-1) (List.mem_range.mpr (by omega))
  have ht := List.all_eq_true.mp hi (j-1) (List.mem_range.mpr (by omega))
  simpa only [decide_eq_false (show ¬ j-1 < h-1 by omega), Bool.false_or,
    Nat.sub_add_cancel hl, Nat.sub_add_cancel (hl.trans hle)] using ht

/-- A stronger range than the manuscript needs. The original tail estimate
still requires x ≤ 5/2, but this sign argument only needs x ≥ 0. -/
theorem polynomial_negative {x : ℝ} (hx : 0 ≤ x) (h j : ℕ)
    (hl : 1 ≤ h) (hle : h ≤ j) (hj : j ≤ 15) : P x h j < 0 := by
  have ht := test_passed hl hle hj
  have he : 0 ≤ ev (addPoly [-1] (rectangle h j)) x := by
    unfold signTest at ht
    dsimp only at ht
    split_ifs at ht <;> exact sound hx ht
  rw [ev_add, ev_rectangle hx (hle.trans hj) hj] at he
  simp only [ev, Int.cast_neg, Int.cast_one, mul_zero, add_zero] at he
  have hmul : 0 < multiplier := by
    have h₁ : (0:ℝ) < scale := by exact_mod_cast Nat.factorial_pos 30
    have h₂ : (0:ℝ) < Nat.factorial 15 := by exact_mod_cast Nat.factorial_pos 15
    unfold multiplier
    positivity
  by_contra! hp
  linarith only [he, mul_nonneg hmul.le hp]

/-- Lemma 5.1 from the size law and the upper bound on deletion energy.
The arithmetic sign test is discharged, not an input. -/
theorem certified_flow_cost {x z γ E : ℝ} (hx : 0 ≤ x) (hcap : x ≤ 5/2)
    (hγ : 1/2 + 21*x/100 ≤ γ)
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hzero : p 0 = 1/z) (hone : p 1 = x * p 0)
    (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n)
    {N : ℕ} (hN : 15 ≤ N) (hnorm : ∑ i ∈ range (N+1), p i = 1)
    (hE : 0 ≤ E) (henergy : E ≤ kernelMean p N) :
    (1+x)/z + E/γ ≤ 3/2 :=
  flow_cost hx hcap hγ p hp hzero hone hrec hN hnorm hE henergy
    (fun _ h j h₁ h₂ h₃ => (polynomial_negative hx h j h₁ h₂ h₃).le)

/-- Lemma 5.1, with the deletion energy evaluated on finite transition
sets. The remaining inputs describe the level masses, their recurrence
and local bounds on the deletion probabilities. -/
theorem flow_from_transitions {E : ℕ → Type*} [∀ k, Fintype (E k)]
    {x z γ : ℝ} (hx : 0 ≤ x) (hcap : x ≤ 5/2) (hz : 0 < z)
    (hγ : 1/2 + 21*x/100 ≤ γ)
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hzero : p 0 = 1/z) (hone : p 1 = x * p 0)
    (hrec : ∀ n : ℕ, (n+1 : ℝ) * p (n+1) ≤ x * p n)
    {N : ℕ} (hN : 15 ≤ N) (hnorm : ∑ i ∈ range (N+1), p i = 1)
    (ρ w : ∀ k, E k → ℝ)
    (hρ : ∀ k j, 0 < ρ k j) (hw : ∀ k j, 0 ≤ w k j)
    (hmass : ∑ j, ρ 0 j = x)
    (hlevel : ∀ k < N, ∑ j, w k j = levelProb p N k)
    (hl : ∀ j, 1 ≤ z*w 0 j / ρ 0 j)
    (hu : ∀ k < N, ∀ j, w k j / ρ k j ≤ rate p N k) :
    (1+x)/z + (∑ k ∈ range N, ∑ j, w k j ^ 2 / ρ k j) / γ ≤ 3/2 := by
  apply certified_flow_cost hx hcap hγ p hp hzero hone hrec hN hnorm
  · exact sum_nonneg fun _ _ => sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hρ _ k).le
  · exact energy_le_kernelMean hz p (by omega) hnorm hzero hone ρ w hρ hw hmass hlevel hl hu

end CountingColoring.Deletion
