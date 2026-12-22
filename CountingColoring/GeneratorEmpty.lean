module

public import CountingColoring.GeneratorDeletion

/-!
# Empty-set evaluation for every finite hard-core generator

All assumptions about the size law, the flow, its cost, the occupancy
moments and the single-site transition identity are discharged here.
States of zero mass occur on the same configuration space.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.HC.Gen
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : V → ℝ)

private def plusWt (I : Finset V) := if I = ∅ then 0 else wt G l I

omit [Fintype V] in
private lemma plus_nonneg (hl : ∀ i, 0 ≤ l i) (I : Finset V) :
    0 ≤ plusWt G l I := by
  unfold plusWt
  split
  · exact le_rfl
  exact wt_nonneg G l hl _

private lemma plus_sum (f : Finset V → ℝ) :
    (∑ I, plusWt G l I * f I) + f ∅ = ∑ I, wt G l I * f I := by
  have h : f ∅ = ∑ I, if I = ∅ then f I else 0 := by simp
  rw [h,← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : I = ∅ <;> simp [plusWt,hi,wt,indep]

private lemma plus_total :
    ∑ I, plusWt G l I = Z G l - 1 := by
  apply eq_sub_of_add_eq
  simpa [Z] using plus_sum G l (fun _ => 1)

private lemma plus_x (i : V) (f : Finset V → ℝ) :
    ∑ I, plusWt G l I * X i I * f I = ∑ I, wt G l I * X i I * f I := by
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : I = ∅ <;> simp [plusWt,hi,X]

private lemma plus_total_ge (hl : ∀ i, 0 ≤ l i) :
    ∑ i, l i ≤ ∑ I, plusWt G l I := by
  rw [← Flow.mass_one G l, Flow.mass]
  refine sum_le_sum fun I _ => ?_
  by_cases h : I = ∅
  · simp [h,plusWt]
  rw [plusWt,ite_eq_right h]
  split
  · exact le_rfl
  exact wt_nonneg G l hl I

theorem sum_le_Z_sub_one (hl : ∀ i, 0 ≤ l i) : (∑ i, l i) ≤ Z G l - 1 :=
  (plus_total_ge G l hl).trans_eq (plus_total G l)

omit [DecidableEq V] in
lemma raw_sum (hl : ∀ i, 0 ≤ l i) (f : Finset V → ℝ) :
    ∑ I, wt G l I * f I = (∑ I, μ G l I * f I) * Z G l := by
  rw [sum_mul]
  refine sum_congr rfl fun I _ => ?_
  rw [mul_right_comm,μ,div_mul_cancel₀ _ (Z_pos G l hl).ne']

variable (u : Finset V → ℝ)

private def totalL (I : Finset V) := ∑ i, L G l i u I

private lemma empty_value :
    ∑ i, l i * delta i u ∅ = -totalL G l u ∅ := by
  rw [totalL,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [L,rate,X,free]

private lemma plus_mean (hl : ∀ i, 0 ≤ l i) :
    ∑ I, plusWt G l I * totalL G l u I = -totalL G l u ∅ := by
  apply eq_neg_of_add_eq_zero_left
  rw [plus_sum,raw_sum G l hl]
  unfold totalL
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [mean_zero]

private lemma totalL_occupy (i : V) :
    ∑ I, μ G l I * totalL G l u I * X i I =
      ∑ I, μ G l I * X i I * delta i u I := by
  unfold totalL
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have h := dirichlet G l i u (X i)
    have e : ∀ I, delta i (X i) I = 1 := by simp [delta,X]
    simpa only [Poisson.pair,e,mul_one] using h
  intro j _ hj
  have h := dirichlet G l j u (X i)
  have e : ∀ I, delta j (X i) I = 0 := by simp [delta,X,hj.symm]
  simpa only [Poisson.pair,e,mul_zero,sum_const_zero] using h

variable [DecidableRel G.Adj]

private lemma transition (hl : ∀ i, 0 ≤ l i) (i : V) :
    ∑ I, plusWt G l I * totalL G l u I * X i I =
      (l i * ∑ J, μ G (rest G l i) J * delta i u J) * Z G (rest G l i) := by
  calc
    _ = ∑ I, wt G l I * (totalL G l u I * X i I) := by
      refine sum_congr rfl fun I _ => ?_
      by_cases hi : I = ∅ <;> simp [plusWt,hi,X]
    _ = ∑ I, wt G l I * (X i I * delta i u I) := by
      rw [raw_sum G l hl,raw_sum G l hl (fun I => X i I * delta i u I)]
      simp_rw [← mul_assoc,totalL_occupy]
    _ = _ := by
      simp_rw [← mul_assoc]
      rw [occupy_sum G l i (delta i u)]
      simp_rw [delta_insert]
      rw [raw_sum G _ (rest_nonneg G l hl i),mul_assoc]


omit [Fintype V] [DecidableRel G.Adj] in
lemma mixed_insert {i j : V} (hj : j ≠ i) (I : Finset V) :
    delta j (delta i u) (insert i I) = delta j (delta i u) I := by
  change delta i u (insert j (insert i I)) - delta i u ((insert i I).erase j) = _
  rw [insert_comm j i,erase_insert_of_ne hj.symm,delta_insert,delta_insert]
  rfl

private lemma outside_zero {i j : V} (h : j ∉ others G i) (I : Finset V) :
    wt G (rest G l i) I * X j I = 0 := by
  by_cases hj : j ∈ I
  · rw [rest_weight,ite_eq_right (fun a => h (a hj)),zero_mul]
  simp [X,hj]

private lemma mixed_energy (hl : ∀ i, 0 ≤ l i) (i : V) :
    ∑ e : Flow.Edge G (rest G l i), l i * Flow.ρ e *
      (delta i u (Flow.src e) - delta i u (Flow.dst e))^2 =
    ∑ I, wt G l I * (∑ j ∈ others G i, X i I * X j I * (delta j (delta i u) I)^2) := by
  simp only [mul_assoc (l i),← mul_sum (a := l i)]
  rw [deletion_energy G _ (delta i u) (rest_nonneg G l hl i)]
  have he : ∑ j ∈ others G i, ∑ I, wt G (rest G l i) I * X j I * (delta j (delta i u) I)^2 =
      ∑ j, ∑ I, wt G (rest G l i) I * X j I * (delta j (delta i u) I)^2 := by
    apply sum_subset (subset_univ _)
    intro j _ h
    exact sum_eq_zero fun I _ => by rw [outside_zero G l h,zero_mul]
  rw [← he,mul_sum]
  conv_rhs => simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Finset V)))]
  apply sum_congr rfl
  intro j hj
  have hne := ((mem_others G i j).mp hj).1
  have hx : ∀ I, X j (insert i I) = X j I := by simp [X,hne]
  have h := occupy_sum G l i (fun I => X j I * (delta j (delta i u) I)^2)
  simp only [mixed_insert u hne,hx,mul_assoc] at h
  simpa only [mul_assoc] using h.symm


/-- Lemma 5.2 on the full powerset with nonnegative activities. The last
sum counts ordered mixed differences in the occupied representation. -/
theorem empty (γ : V → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hcap : ∀ i, ∑ j ∈ others G i, l j ≤ 5/2)
    (hγ : ∀ i, 1/2 + 21*(∑ j ∈ others G i, l j)/100 ≤ γ i) :
    (∑ i, L G l i u ∅)^2 ≤ EmptySet.ψ (∑ i,l i) (Z G l - 1) *
      ∑ I, wt G l I * (((∑ i, L G l i u I)^2) +
        ∑ i, γ i * ∑ j ∈ others G i, X i I * X j I * (delta j (delta i u) I)^2) := by
  have hg (i : V) : 0 < γ i := by
    have hn : 0 ≤ ∑ j ∈ others G i, l j := sum_nonneg fun j _ => hl j
    linarith [hγ i]
  have hsing (i : V) : ∑ I, plusWt G l I * X i I = l i * Z G (rest G l i) := by
    simpa [occupy_single] using plus_x G l i (fun _ => 1)
  have hpair (i j : V) (h : j ≠ i) :
      ∑ I, plusWt G l I * X i I * X j I ≤
        l i * Z G (rest G l j) * (if j ∈ others G i then l j else 0) := by
    rw [plus_x G l i (X j)]
    exact occupy_pair G l hl i j h
  have hcost (i : V) :=
    Flow.cost G _ (rest_nonneg G l hl i)
      ((rest_sum G l i).trans_le (hcap i))
      (by rw [rest_sum]; exact hγ i : 1/2 + 21*(∑ j, rest G l i j)/100 ≤ γ i)
  have h := EmptySet.empty_set_from_deletions
    (D := fun i => Flow.Edge G (rest G l i)) (S := fun _ => Finset V)
    (plusWt G l) (totalL G l u) X l γ (fun i => Z G (rest G l i)) (others G)
    (fun _ => Flow.src) (fun _ => Flow.dst) (fun _ => ∅) (fun _ => Flow.ρ)
    (fun _ => Flow.prob) (fun i => μ G (rest G l i)) (fun i => delta i u)
    (plus_nonneg G l hl) hl hg (fun _ e => e.property.2)
    (fun i => Z_pos G _ (rest_nonneg G l hl i)) (plus_total_ge G l hl)
    (fun i I => by unfold X; split <;> norm_num)
    hsing hpair (plus_mean G l u hl) (empty_value G l u) (transition G l u hl)
    (fun i => Flow.balance G _ (rest_nonneg G l hl i)) (fun i => by
      simpa only [rest_sum] using hcost i)
  rw [neg_sq,plus_total,add_comm ((totalL G l u ∅)^2),plus_sum G l (fun I => totalL G l u I ^ 2)] at h
  simp_rw [mixed_energy G l u hl] at h
  refine h.trans_eq ?_
  congr 1
  conv_rhs => simp only [mul_add,sum_add_distrib]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun I _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end CountingColoring.HC.Gen
