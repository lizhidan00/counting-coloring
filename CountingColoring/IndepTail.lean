module

public import CountingColoring.GeneratorDeletion
public import CountingColoring.GeneratorRows
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential tail controlled by the weight of nonedges

Peel off two marked sites at a time. For triples, bound the square of the
common available weight by the product of the available weights at the two
sites and apply Cauchy--Schwarz. This counts ordered independent sets
directly and requires no diagonalization.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.HC
open Finset Gen

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : V → ℝ)

namespace Tail

def ordered (k : ℕ) := (k.factorial : ℝ) * Flow.mass G l k

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma ordered_nonneg (hl : ∀ i, 0 ≤ l i) (k : ℕ) : 0 ≤ ordered G l k := by
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro I _
  split
  · exact wt_nonneg G l hl _
  exact le_rfl

omit [DecidableRel G.Adj] in
lemma ordered_one : ordered G l 1 = ∑ i, l i := by simp [ordered,Flow.mass_one]

lemma ordered_rest (hl : ∀ i, 0 ≤ l i) (i : V) (k : ℕ) :
    ordered G (rest G l i) k ≤ ordered G l k := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro I _
  rw [rest_weight]
  split_ifs <;> first | exact le_rfl | exact wt_nonneg G l hl _

lemma peel (k : ℕ) :
    ordered G l (k+1) = ∑ i, l i * ordered G (rest G l i) k := by
  rw [ordered,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_comm ((k:ℝ)+1),mul_assoc,Flow.mark_mass,sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ordered,Flow.mass,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hs : S.card = k
  · simp only [hs,and_true,ite_true,rest_insert]
    ring
  simp [hs]

def deg (i : V) := ∑ j, rest G l i j

lemma deg_nonneg (hl : ∀ i, 0 ≤ l i) (i : V) : 0 ≤ deg G l i :=
  sum_nonneg fun j _ => rest_nonneg G l hl i j

lemma rest_le (hl : ∀ i, 0 ≤ l i) (i j : V) : rest G l i j ≤ l j := by
  unfold rest
  split
  · exact le_rfl
  exact hl j

lemma ordered_two : ordered G l 2 = ∑ i, l i * deg G l i := by
  rw [peel G l 1]
  simp_rw [ordered_one]
  rfl

lemma pair :
    ordered G l 2 = ∑ i, ∑ j, if j ∈ others G i then l i * l j else 0 := by
  rw [ordered_two]
  simp [deg,mul_sum,rest,mul_ite]

lemma pair_le (hl : ∀ i, 0 ≤ l i) :
    ordered G l 2 ≤ ∑ i, ∑ j, if G.Adj i j then 0 else l i * l j := by
  rw [pair]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : G.Adj i j
  · simp [h]
  rw [ite_eq_right h]
  split
  · exact le_rfl
  exact mul_nonneg (hl i) (hl j)

lemma two_step (hl : ∀ i, 0 ≤ l i) (k : ℕ) :
    ordered G l (k+2) ≤ ordered G l 2 * ordered G l k := by
  rw [peel G l (k+1),ordered_two,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [peel,mul_assoc,deg,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (hl i)
  exact mul_le_mul_of_nonneg_left
    ((ordered_rest G _ (rest_nonneg G l hl i) j k).trans (ordered_rest G l hl i k))
    (rest_nonneg G l hl i j)

lemma common_le (hl : ∀ i, 0 ≤ l i) (i j : V) :
    deg G (rest G l i) j * deg G (rest G l i) j ≤ deg G l i * deg G l j := by
  have h1 : deg G (rest G l i) j ≤ deg G l i :=
    sum_le_sum fun k _ => rest_le G _ (rest_nonneg G l hl i) j k
  have h2 : deg G (rest G l i) j ≤ deg G l j := by
    refine sum_le_sum fun k _ => ?_
    by_cases hk : k ∈ others G j
    · unfold rest; simp only [ite_eq_left hk]
      exact rest_le G l hl i k
    unfold rest; simp only [ite_eq_right hk,le_refl]
  exact mul_le_mul h1 h2 (deg_nonneg G _ (rest_nonneg G l hl i) j) (deg_nonneg G l hl i)

lemma triple (hl : ∀ i, 0 ≤ l i) :
    (ordered G l 3)^2 ≤ (ordered G l 2)^3 := by
  let w (p : V × V) := l p.1 * rest G l p.1 p.2
  let d (p : V × V) := deg G (rest G l p.1) p.2
  have hw (p : V × V) : 0 ≤ w p := mul_nonneg (hl _) (rest_nonneg G l hl _ _)
  have h2 : ∑ p, w p = ordered G l 2 := by
    rw [Fintype.sum_prod_type,ordered_two]
    simp [w,deg,mul_sum]
  have h3 : ∑ p, w p * d p = ordered G l 3 := by
    rw [Fintype.sum_prod_type,peel G l 2]
    simp only [w,d,ordered_two,mul_sum,mul_assoc]
  have hb : ∑ p, w p * (d p * d p) ≤ (ordered G l 2)^2 := by
    rw [Fintype.sum_prod_type,ordered_two,sq,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    calc
      _ ≤ (l i * l j) * (deg G l i * deg G l j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (rest_le G l hl i j) (hl i))
          (common_le G l hl i j) (mul_self_nonneg _) (mul_nonneg (hl i) (hl j))
      _ = _ := by ring
  have h := Gen.cauchy w (fun _ => 1) d hw
  simp only [mul_one,h3,h2] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hb (ordered_nonneg G l hl 2)).trans_eq (by ring))


lemma ordered_le (hl : ∀ i, 0 ≤ l i) {x : ℝ} (hx : 0 ≤ x)
    (hp : ordered G l 2 ≤ x^2) (k : ℕ) (hk : 2 ≤ k) : ordered G l k ≤ x^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases he : k = 2
    · exact he.symm ▸ hp
    by_cases ht : k = 3
    · subst k
      apply le_of_sq_le_sq _ (by positivity)
      exact (triple G l hl).trans ((pow_le_pow_left₀ (ordered_nonneg G l hl 2) hp 3).trans_eq
        (by ring))
    have hi := ih (k-2) (by omega) (by omega)
    conv => lhs; rw [show k = k-2+2 by omega]
    refine (two_step G l hl _).trans ((mul_le_mul hp hi (ordered_nonneg G l hl _) (sq_nonneg _)).trans_eq ?_)
    rw [← pow_add,show 2 + (k-2) = k by omega]

lemma mass_le (hl : ∀ i, 0 ≤ l i) {x : ℝ} (hx : 0 ≤ x)
    (hp : ordered G l 2 ≤ x^2) (k : ℕ) (hk : 2 ≤ k) :
    Flow.mass G l k ≤ x^k / (k.factorial : ℝ) := by
  have h : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [le_div_iff₀ h,mul_comm]
  exact ordered_le G l hl hx hp k hk

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma partition (hl : ∀ i, 0 ≤ l i) {N : ℕ} (hn : Fintype.card V ≤ N) :
    Z G l = ∑ n ∈ range (N+1), Flow.mass G l n := by
  have h := Flow.law_sum G l hl hn
  unfold Flow.law at h
  rw [← sum_div,div_eq_iff (Z_pos G l hl).ne',one_mul] at h
  exact h.symm

end Tail

open Tail

theorem exp_tail_of_pairs (hl : ∀ i, 0 ≤ l i) {x : ℝ} (hx : 0 ≤ x)
    (hp : ordered G l 2 ≤ x^2) :
    Z G l - 1 ≤ (∑ i, l i) + (Real.exp x - 1 - x) := by
  let N := Fintype.card V
  have hZ := partition G l hl (Nat.le_succ N)
  rw [sum_range_succ',sum_range_succ',Flow.mass_zero,Flow.mass_one] at hZ
  have he := Real.sum_le_exp_of_nonneg hx (N+1+1)
  rw [sum_range_succ',sum_range_succ'] at he
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at he
  have h := sum_le_sum (s := range N) (fun k _ => mass_le G l hl hx hp (k+1+1) (by omega))
  linarith only [hZ,he,h]

/-- Control all independent-set terms of degree at least two by the
exponential series. The hypothesis permits the diagonal pairs as well. -/
theorem exp_tail (hl : ∀ i, 0 ≤ l i) {x : ℝ} (hx : 0 ≤ x)
    (hp : (∑ i, ∑ j, if G.Adj i j then 0 else l i * l j) ≤ x^2) :
    Z G l - 1 ≤ (∑ i, l i) + (Real.exp x - 1 - x) :=
  exp_tail_of_pairs G l hl hx ((pair_le G l hl).trans hp)

end CountingColoring.HC
