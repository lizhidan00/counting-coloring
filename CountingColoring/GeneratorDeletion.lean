module

public import CountingColoring.DeletionLaw

/-!
# Occupied-site conditioning for the empty-set bound

Represent the hard-core model after deletion of a closed neighborhood
on the same vertex space by setting the excluded activities to zero.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.HC.Gen
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : V → ℝ)
    [DecidableRel G.Adj]

def others (i : V) := univ.filter fun j => j ≠ i ∧ ¬ G.Adj i j

@[simp] lemma mem_others (i j : V) : j ∈ others G i ↔ j ≠ i ∧ ¬ G.Adj i j := by
  simp [others]

def rest (i j : V) := if j ∈ others G i then l j else 0

lemma rest_nonneg (hl : ∀ i, 0 ≤ l i) (i j : V) : 0 ≤ rest G l i j := by
  unfold rest
  split
  · exact hl _
  exact le_rfl

lemma rest_sum (i : V) : ∑ j, rest G l i j = ∑ j ∈ others G i, l j := by
  unfold rest
  rw [← sum_filter]
  simp [others]

lemma rest_weight (i : V) (S : Finset V) :
    wt G (rest G l i) S = if S ⊆ others G i then wt G l S else 0 := by
  by_cases h : S ⊆ others G i
  · have e : ∏ j ∈ S, rest G l i j = ∏ j ∈ S, l j :=
      prod_congr rfl fun j hj => ite_eq_left (h hj)
    simp [wt,e,h]
  obtain ⟨j,hj,hj'⟩ := not_subset.mp h
  have e : rest G l i j = 0 := ite_eq_right hj'
  simp [wt,h,prod_eq_zero hj e]

lemma rest_Z (hl : ∀ i, 0 ≤ l i) (i : V) : Z G (rest G l i) ≤ Z G l := by
  apply sum_le_sum
  intro S _
  rw [rest_weight]
  split
  · exact le_rfl
  exact wt_nonneg G l hl S

lemma rest_insert (i : V) (S : Finset V) :
    (if i ∉ S then wt G l (insert i S) else 0) = l i * wt G (rest G l i) S := by
  rw [rest_weight]
  have h : S ⊆ others G i ↔ i ∉ S ∧ free G i S := by
    constructor
    · intro h
      exact ⟨fun hi => (mem_others G i i |>.mp (h hi)).1 rfl,
        fun j hj => (mem_others G i j |>.mp (h hj)).2⟩
    rintro ⟨hi,hf⟩ j hj
    exact (mem_others G i j).mpr ⟨fun e => hi (e ▸ hj),hf j hj⟩
  by_cases hi : i ∈ S
  · simp [hi,h]
  rw [ite_eq_left hi]
  by_cases hf : free G i S
  · rw [ite_eq_left (h.mpr ⟨hi,hf⟩)]
    by_cases he : indep G S
    · simp [wt, (HC.insert_iff G i S).mpr ⟨he,hf⟩,he,prod_insert hi]
    have hn : ¬indep G (insert i S) := fun e => he ((HC.insert_iff G i S).mp e).1
    simp [wt,he,hn]
  have hn : ¬indep G (insert i S) := fun e => hf ((HC.insert_iff G i S).mp e).2
  rw [ite_eq_right (fun e => hf (h.mp e).2)]
  simp [wt,hn]

lemma occupy_sum (i : V) (f : Finset V → ℝ) :
    ∑ I, wt G l I * X i I * f I =
      l i * ∑ S, wt G (rest G l i) S * f (insert i S) := by
  let e := Function.Involutive.toPerm (toggle i) (toggle_twice i)
  rw [← Equiv.sum_comp e (fun I => wt G l I * X i I * f I),mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_assoc,← rest_insert]
  change wt G l (toggle i S) * X i (toggle i S) * f (toggle i S) = _
  by_cases hi : i ∈ S <;> simp [toggle,X,hi]

lemma occupy_single (i : V) :
    ∑ I, wt G l I * X i I = l i * Z G (rest G l i) := by
  simpa [Z] using occupy_sum G l i (fun _ => 1)

lemma occupy_pair (hl : ∀ i, 0 ≤ l i) (i j : V) (hj : j ≠ i) :
    ∑ I, wt G l I * X i I * X j I ≤
      l i * Z G (rest G l j) * (if j ∈ others G i then l j else 0) := by
  have e : ∀ S, X i (insert j S) = X i S := by simp [X,hj.symm]
  have h : ∑ I, wt G l I * X i I * X j I = ∑ I, wt G l I * X j I * X i I :=
    sum_congr rfl fun _ _ => by ring
  rw [h,occupy_sum G l j (X i)]
  simp_rw [e]
  rw [occupy_single]
  have he : i ∈ others G j ↔ j ∈ others G i := by simp [hj,hj.symm,G.adj_comm]
  rw [show rest G l j i = if i ∈ others G j then l i else 0 by rfl]
  simp only [he]
  by_cases h' : j ∈ others G i
  · rw [ite_eq_left h',ite_eq_left h']
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (rest_Z G (rest G l j) (rest_nonneg G l hl j) i) (hl i)) (hl j)).trans_eq (by ring)
  rw [ite_eq_right h',ite_eq_right h']
  simp

end CountingColoring.HC.Gen
