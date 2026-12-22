module

public import CountingColoring.Palette
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Powerset

/-! Finite hard-core measure on a graph, allowing zero activities.
Single-site integration by parts follows by toggling the site. -/

@[expose] public section
noncomputable section
namespace CountingColoring.HC
open Finset Palette
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (l : V → ℝ)

def indep (I : Finset V) := ∀ i ∈ I, ∀ j ∈ I, ¬G.Adj i j

open Classical in
def wt (I : Finset V) : ℝ := if indep G I then ∏ i ∈ I, l i else 0

def Z := ∑ I, wt G l I
def μ (I : Finset V) := wt G l I / Z G l
def X (i : V) (I : Finset V) : ℝ := if i ∈ I then 1 else 0
def p (i : V) := ∑ I, μ G l I * X i I
def centered (i : V) (I : Finset V) := X i I - p G l i
def w (i j : V) := if G.Adj i j then l j else 0
def S (i : V) := l i + ∑ j, w G l i j
def free (i : V) (I : Finset V) := ∀ j ∈ I, ¬G.Adj i j
open Classical in
def Y (i : V) (I : Finset V) : ℝ :=
  if i ∈ I then 1 else if free G i I then -l i else 0

omit [DecidableRel G.Adj] in
section

omit [Fintype V] [DecidableEq V] in
theorem wt_nonneg (hl : ∀ i, 0 ≤ l i) (I : Finset V) : 0 ≤ wt G l I := by
  unfold wt
  split
  · exact prod_nonneg fun i _ => hl i
  exact le_rfl

omit [DecidableEq V] in
theorem Z_pos (hl : ∀ i, 0 ≤ l i) : 0 < Z G l := by
  apply sum_pos' (fun I _ => wt_nonneg G l hl I)
  exact ⟨∅,mem_univ _,by simp [wt,indep]⟩

omit [DecidableEq V] in
theorem μ_nonneg (hl : ∀ i, 0 ≤ l i) (I : Finset V) : 0 ≤ μ G l I :=
  div_nonneg (wt_nonneg G l hl _) (Z_pos G l hl).le

omit [DecidableEq V] in
theorem μ_sum (hl : ∀ i, 0 ≤ l i) : ∑ I, μ G l I = 1 := by
  unfold μ
  rw [← sum_div]
  exact div_self (Z_pos G l hl).ne'

omit [Fintype V] in
theorem insert_iff (i : V) (I : Finset V) :
    indep G (insert i I) ↔ indep G I ∧ free G i I := by
  constructor
  · exact fun h => ⟨fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk),
      fun j hj => h i (mem_insert_self _ _) j (mem_insert_of_mem hj)⟩
  rintro ⟨hI,hf⟩ j hj k hk hjk
  rcases mem_insert.mp hj with rfl|h
  · rcases mem_insert.mp hk with rfl|h
    · exact hjk.ne rfl
    exact hf _ h hjk
  rcases mem_insert.mp hk with rfl|h'
  · exact hf _ h hjk.symm
  exact hI _ h _ h' hjk

def toggle (i : V) (I : Finset V) := if i ∈ I then I.erase i else insert i I
omit [Fintype V] in
theorem toggle_twice (i : V) (I : Finset V) : toggle i (toggle i I) = I := by
  by_cases h : i ∈ I <;> simp [toggle,h]

theorem balance (i : V) (I : Finset V) :
    μ G l I * Y G l i I =
    μ G l I * X i I - μ G l (toggle i I) * X i (toggle i I) := by
  classical
  by_cases hi : i ∈ I
  · simp [Y,X,toggle,hi]
  simp only [Y, toggle, X, hi, ↓reduceIte, mem_insert_self, mul_one, mul_zero, zero_sub, μ,
    wt, insert_iff, prod_insert hi]
  split_ifs <;> first | tauto | ring

theorem by_parts (i : V) (g : Finset V → ℝ) :
    ∑ I, μ G l I * Y G l i I * g I =
      ∑ I, μ G l I * X i I * (g I - g (I.erase i)) := by
  simp_rw [balance, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  let e := Function.Involutive.toPerm (toggle i) (toggle_twice i)
  rw [← Equiv.sum_comp e (fun I => μ G l I * X i I * g (I.erase i))]
  refine sum_congr rfl fun I _ => ?_
  change _ = μ G l (toggle i I) * X i (toggle i I) * g ((toggle i I).erase i)
  by_cases h : i ∈ I <;> simp [X,toggle,h]

theorem moment_xy (i j : V) :
    moment (μ G l) (centered G l i) (Y G l j) = if j = i then p G l i else 0 := by
  unfold moment
  simp_rw [show ∀ I, μ G l I * centered G l i I * Y G l j I =
    μ G l I * Y G l j I * centered G l i I from fun I => by ring]
  rw [by_parts]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    refine sum_congr rfl fun I _ => ?_
    by_cases hi : i ∈ I <;> simp [centered,X,hi]
  simp [ite_eq_right h,centered,X,Ne.symm h]

theorem diagonal (i : V) :
    moment (μ G l) (Y G l i) (Y G l i) = p G l i * (1+l i) := by
  rw [moment, by_parts, p, sum_mul]
  refine sum_congr rfl fun I _ => ?_
  by_cases h : i ∈ I
  · by_cases hi : indep G I
    · have hf : free G i (I.erase i) := fun j hj => hi i h j (mem_of_mem_erase hj)
      simp [X,Y,h,hf]
    simp [μ,wt,hi]
  simp [X,h]

end

def b (i j : V) := if i = j then 0 else moment (μ G l) (Y G l i) (Y G l j)

theorem off (hl : ∀ i, 0 ≤ l i) (i j : V) :
    0 ≤ b G l i j ∧ b G l i j ≤ p G l i * w G l i j := by
  have hw : 0 ≤ w G l i j := by unfold w; split; exact hl _; exact le_rfl
  unfold b
  by_cases hij : i = j
  · have hp : 0 ≤ p G l i :=
      sum_nonneg fun I _ => mul_nonneg (μ_nonneg G l hl I) (by unfold X; split <;> norm_num)
    simp only [ite_eq_left hij]
    exact ⟨le_rfl,mul_nonneg hp hw⟩
  rw [ite_eq_right hij,moment,by_parts,p,sum_mul]
  have aux (I : Finset V) : 0 ≤ Y G l j I - Y G l j (I.erase i) ∧
      Y G l j I - Y G l j (I.erase i) ≤ w G l i j := by
    have hj : j ∈ I.erase i ↔ j ∈ I := by simp [Ne.symm hij]
    by_cases ht : j ∈ I
    · simpa only [Y, ite_eq_left ht, ite_eq_left (hj.mpr ht), sub_self, le_refl, true_and] using hw
    by_cases hf : free G j I
    · have he : free G j (I.erase i) := fun k hk => hf k (mem_of_mem_erase hk)
      simp [Y,hj,ht,hf,he,hw]
    by_cases he : free G j (I.erase i)
    · have hadj : G.Adj i j := by
        by_contra hn
        apply hf
        intro k hk h
        by_cases hki : k = i
        · subst k; exact hn h.symm
        exact he _ (mem_erase.mpr ⟨hki,hk⟩) h
      simp [Y,hj,ht,hf,he,w,hadj,hl]
    simp [Y,hj,ht,hf,he,hw]
  have h (I) : 0 ≤ μ G l I * X i I :=
    mul_nonneg (μ_nonneg G l hl I) (by unfold X; split <;> norm_num)
  exact ⟨sum_nonneg fun I _ => mul_nonneg (h I) (aux I).1,
    sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (aux I).2 (h I)⟩

end CountingColoring.HC
