module

public import CountingColoring.GeneratorRows

/-! Ordered mixed differences and disintegration over the exterior of T. -/

@[expose] public section
noncomputable section
namespace CountingColoring.HC.Gen
open Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (l : V → ℝ) (u : Finset V → ℝ) {i j : V}

theorem delta_swap (h : i ≠ j) (I : Finset V) :
    delta i (delta j u) I = delta j (delta i u) I := by
  simp only [delta]
  rw [erase_insert_of_ne h,erase_insert_of_ne h.symm,insert_comm i j,
    erase_right_comm (a := i) (b := j)]
  ring

lemma delta_update (h : i ≠ j) (ha : ¬G.Adj i j) (I : Finset V) :
    delta i (L G l j u) I = L G l j (delta i u) I := by
  have hn : ¬G.Adj j i := fun a => ha a.symm
  change rate G l j (insert i I) * delta j u (insert i I) -
      rate G l j (I.erase i) * delta j u (I.erase i) = rate G l j I * delta j (delta i u) I
  rw [rate_insert G l h.symm hn,rate_erase G l h.symm hn,← mul_sub,← delta_swap u h]
  rfl

variable [Fintype V]

theorem mixed_entry (h : i ≠ j) (ha : ¬G.Adj i j) :
    entry G l u i j =
      ∑ I, μ G l I * (X i I * X j I * (delta j (delta i u) I)^2) := by
  unfold entry Poisson.gram Poisson.updates
  rw [dirichlet]
  simp_rw [delta_update G l u h ha]
  have eq : (∑ I, μ G l I * X i I * (delta i u I * L G l j (delta i u) I)) =
      Poisson.pair (μ G l) (L G l j (delta i u)) (fun I => X i I * delta i u I) :=
    sum_congr rfl fun I _ => by ring
  rw [eq,dirichlet]
  apply sum_congr rfl
  intro I _
  have e : delta j (fun J => X i J * delta i u J) I = X i I * delta j (delta i u) I := by
    simp [delta,X,h,mul_sub]
  rw [e]
  ring

open Classical in
def inside (T E : Finset V) (i : V) := if i ∈ T ∧ free G i E then l i else 0

omit [Fintype V] in
lemma inside_nonneg (hl : ∀ i, 0 ≤ l i) (T E : Finset V) (i : V) :
    0 ≤ inside G l T E i := by unfold inside; split; exact hl _; exact le_rfl

omit [Fintype V] in
lemma inside_le (hl : ∀ i, 0 ≤ l i) (T E : Finset V) (i : V) :
    inside G l T E i ≤ l i := by unfold inside; split; exact le_rfl; exact hl _

omit [Fintype V] in
lemma inside_out {T : Finset V} (hi : i ∉ T) (E : Finset V) : inside G l T E i = 0 :=
  ite_eq_right (fun h => hi h.1)

def exterior (T : Finset V) := univ.filter fun E : Finset V => Disjoint E T

@[simp] lemma mem_exterior {T E : Finset V} : E ∈ exterior T ↔ Disjoint E T := by simp [exterior]

omit [Fintype V] in
lemma separate (E I : Finset V) :
    indep G (E ∪ I) ↔ indep G E ∧ indep G I ∧ ∀ i ∈ I, free G i E := by
  constructor
  · intro h
    exact ⟨fun i hi j hj => h i (mem_union_left _ hi) j (mem_union_left _ hj),
      fun i hi j hj => h i (mem_union_right _ hi) j (mem_union_right _ hj),
      fun i hi j hj => h i (mem_union_right _ hi) j (mem_union_left _ hj)⟩
  rintro ⟨he,hi,hf⟩ i hai j haj a
  rcases mem_union.mp hai with h | h <;> rcases mem_union.mp haj with h' | h'
  · exact he i h j h' a
  · exact hf j h' i h a.symm
  · exact hf i h j h' a
  exact hi i h j h' a

omit [Fintype V] in
lemma split_wt {T E I : Finset V} (he : Disjoint E T) (hi : I ⊆ T) :
    wt G l (E ∪ I) = wt G l E * wt G (inside G l T E) I := by
  by_cases hf : ∀ i ∈ I, free G i E
  · have hp : ∏ i ∈ I, inside G l T E i = ∏ i ∈ I, l i :=
      prod_congr rfl fun i h => ite_eq_left (And.intro (hi h) (hf i h))
    unfold wt
    rw [prod_union (he.mono_right hi),hp]
    by_cases h : indep G (E ∪ I)
    · obtain ⟨he',hi',_⟩ := (separate G E I).mp h
      simp [h,he',hi']
    rw [ite_eq_right h]
    split_ifs <;> first | exact False.elim (h ((separate G E I).mpr
      ⟨by assumption,by assumption,hf⟩)) | simp
  have hn : ¬indep G (E ∪ I) := fun h => hf ((separate G E I).mp h).2.2
  push Not at hf
  obtain ⟨i,hI,hf⟩ := hf
  have hz : inside G l T E i = 0 := ite_eq_right fun h => hf h.2
  unfold wt
  rw [ite_eq_right hn,prod_eq_zero hI hz]
  simp

omit [Fintype V] in
lemma inside_support {T E I : Finset V} (h : wt G (inside G l T E) I ≠ 0) :
    I ⊆ T ∧ ∀ i ∈ I, free G i E := by
  have aux (i) (hi : i ∈ I) : i ∈ T ∧ free G i E := by
    by_contra hn
    have hz : inside G l T E i = 0 := ite_eq_right hn
    apply h
    simp [wt, prod_eq_zero hi hz]
  exact ⟨fun i hi => (aux i hi).1,fun i hi => (aux i hi).2⟩

/-- Group a full unnormalized expectation by the set E outside T.
The summation over interior states I may include all subsets of V. -/
theorem disintegrate (T : Finset V) (f : Finset V → ℝ) :
    ∑ J, wt G l J * f J = ∑ E ∈ exterior T, wt G l E *
      ∑ I, wt G (inside G l T E) I * f (E ∪ I) := by
  have he : ∑ J, wt G l J * f J = ∑ E ∈ exterior T, ∑ I ∈ T.powerset, wt G l (E ∪ I) * f (E ∪ I) := by
    rw [← sum_product']
    refine sum_bij' (fun J _ => (J \ T, J ∩ T)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro J _
      exact mem_product.mpr ⟨mem_exterior.mpr sdiff_disjoint,mem_powerset.mpr inter_subset_right⟩
    · exact fun p _ => mem_univ _
    · exact fun J _ => sdiff_union_inter _ _
    · rintro ⟨E,I⟩ h
      obtain ⟨he,hi⟩ := mem_product.mp h
      have hd := disjoint_left.mp (mem_exterior.mp he)
      have hs := mem_powerset.mp hi
      apply Prod.ext
      · change (E ∪ I) \ T = E
        ext j
        simp only [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_right fun hj => h.2 (hs hj),
          fun h => ⟨Or.inl h,hd h⟩⟩
      change (E ∪ I) ∩ T = I
      ext j
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left fun hj => hd hj h.2,
        fun h => ⟨Or.inr h,hs h⟩⟩
    exact fun J _ => by simp
  rw [he]
  apply sum_congr rfl
  intro E hE
  rw [mul_sum]
  apply Eq.trans _ (sum_subset (subset_univ T.powerset) ?_)
  · exact sum_congr rfl fun I hI => by
      rw [split_wt G l (mem_exterior.mp hE) (mem_powerset.mp hI),mul_assoc]
  intro I _ hi
  have hz : wt G (inside G l T E) I = 0 := by
    by_contra hn
    exact hi (mem_powerset.mpr (inside_support G l hn).1)
  simp [hz]
end CountingColoring.HC.Gen
