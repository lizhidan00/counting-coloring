module

public import CountingColoring.GeneratorFiber
public import CountingColoring.GeneratorDeletion

/-!
# Local energy in a star

The empty-set estimate is applied separately in each exterior fiber.
An update at the center sees only the empty interior. Its Dirichlet
pairing retains one factor of the center activity after deleting it.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.HC.Gen
open Finset

variable {V C : Type} [DecidableEq V] (G : SimpleGraph V) (l : V → ℝ)
  (u : Finset V → ℝ) {i j : V} {T E I : Finset V}

def partialL (T : Finset V) (I : Finset V) := ∑ i ∈ T, L G l i u I
def mixed (i j : V) (I : Finset V) :=
  X i I * X j I * (delta j (delta i u) I)^2

lemma delta_union (hn : i ∉ E) (I : Finset V) :
    delta i (fun S => u (E ∪ S)) I = delta i u (E ∪ I) := by
  simp [delta, union_insert, erase_union_distrib, erase_eq_of_notMem hn]

lemma mixed_union (hi : i ∉ E) (hj : j ∉ E) (I : Finset V) :
    mixed (fun S => u (E ∪ S)) i j I = mixed u i j (E ∪ I) := by
  have he : delta i (fun S => u (E ∪ S)) = fun S => delta i u (E ∪ S) :=
    funext (delta_union u hi)
  simp [mixed,he,delta_union _ hj,X,hi,hj]

lemma L_union (he : Disjoint E T) (hi : i ∈ T) (hf : ∀ j ∈ I, free G j E) :
    L G (inside G l T E) i (fun S => u (E ∪ S)) I = L G l i u (E ∪ I) := by
  have hn : i ∉ E := fun h => disjoint_left.mp he h hi
  have eq : free G i (E ∪ I) ↔ free G i E ∧ free G i I := by
    simp [free, or_imp, forall_and]
  rw [L,L,delta_union _ hn]
  by_cases hi' : free G i E
  · by_cases h : free G i I
    · simp [rate,inside,hi,hi',X,hn,h,eq.mpr ⟨hi',h⟩]
    simp [rate,inside,hi,hi',X,hn,h,show ¬free G i (E ∪ I) from fun he => h (eq.mp he).2]
  have hz : i ∉ I := fun h => hi' (hf i h)
  simp [rate,inside,hi,hi',X,hn,hz,eq]

variable [Fintype V] [DecidableRel G.Adj] (γ : V → ℝ)

omit [DecidableRel G.Adj] in
lemma allL_union (he : Disjoint E T) (hI : I ⊆ T) (hf : ∀ j ∈ I, free G j E) :
    (∑ i, L G (inside G l T E) i (fun S => u (E ∪ S)) I) = partialL G l u T (E ∪ I) := by
  rw [← sum_subset (subset_univ T) (f := fun i =>
    L G (inside G l T E) i (fun S => u (E ∪ S)) I) (by
      intro i _ hi
      have hz := mt (fun h => hI h) hi
      simp [L,rate,X,hz,inside_out G l hi])]
  exact sum_congr rfl fun _ hi => L_union G l u he hi hf

def charge (T I : Finset V) := (partialL G l u T I)^2 +
  ∑ i ∈ T, γ i * ∑ j ∈ (others G i ∩ T), mixed u i j I

lemma charge_union (he : Disjoint E T) (hI : I ⊆ T) (hf : ∀ j ∈ I, free G j E) :
    (∑ i, L G (inside G l T E) i (fun S => u (E ∪ S)) I)^2 +
    (∑ i, γ i * ∑ j ∈ others G i, mixed (fun S => u (E ∪ S)) i j I) =
    charge G l u γ T (E ∪ I) := by
  rw [allL_union G l u he hI hf,charge]
  congr 1
  symm
  refine Eq.trans ?_ (sum_subset (subset_univ T) (by
    intro i _ hi
    have hz : i ∉ I := fun h => hi (hI h)
    simp [mixed,X,hz]))
  apply sum_congr rfl
  intro i hi
  congr 1
  refine Eq.trans ?_ (sum_subset inter_subset_left (by
    intro j hj hj'
    have hz : j ∉ I := fun h => hj' (mem_inter.mpr ⟨hj,hI h⟩)
    simp [mixed,X,hz]))
  exact sum_congr rfl fun j hj => (mixed_union u (fun h => disjoint_left.mp he h hi)
    (fun h => disjoint_left.mp he h (mem_inter.mp hj).2) _).symm

omit [Fintype V] [DecidableRel G.Adj] in
lemma mixed_nonneg (i j : V) (I : Finset V) : 0 ≤ mixed u i j I := by
  unfold mixed X
  split_ifs <;> positivity

lemma charge_nonneg (hg : ∀ i, 0 ≤ γ i) (T I : Finset V) : 0 ≤ charge G l u γ T I :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (hg i)
    (sum_nonneg fun j _ => mixed_nonneg u i j I))

/-- Average the conditional energy inequality over the exterior law. -/
theorem exterior_bound (hl : ∀ i, 0 ≤ l i) {P : ℝ}
    (h : ∀ E ∈ exterior T, (∑ i, L G (inside G l T E) i (fun S => u (E ∪ S)) ∅)^2 ≤
      P * ∑ I, wt G (inside G l T E) I *
        ((∑ i, L G (inside G l T E) i (fun S => u (E ∪ S)) I)^2 +
          ∑ i, γ i * ∑ j ∈ others G i, mixed (fun S => u (E ∪ S)) i j I)) :
    ∑ E ∈ exterior T, wt G l E * (partialL G l u T E)^2 ≤
      P * ∑ J, wt G l J * charge G l u γ T J := by
  rw [disintegrate G l T (charge G l u γ T),mul_sum]
  refine sum_le_sum fun E hE => ?_
  rw [mul_left_comm P]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg G l hl E)
  have he := mem_exterior.mp hE
  have h0 := h E hE
  rw [allL_union G l u he (empty_subset _) (by simp),union_empty] at h0
  refine h0.trans_eq (congrArg (P * ·) (sum_congr rfl fun I _ => ?_))
  by_cases hI : wt G (inside G l T E) I = 0
  · simp [hI]
  obtain ⟨hi,hf⟩ := inside_support G l hI
  rw [charge_union G l u γ he hi hf]

omit [DecidableRel G.Adj] in
lemma partial_pair (v : V) (T : Finset V) :
    ∑ j ∈ T, entry G l u v j = Poisson.pair (μ G l) (L G l v u) (partialL G l u T) := by
  simp only [entry,Poisson.gram,Poisson.updates,Poisson.pair,partialL,mul_sum]
  rw [sum_comm]

omit [DecidableRel G.Adj] in
lemma partial_sq (T : Finset V) :
    ∑ I, μ G l I * (partialL G l u T I)^2 = ∑ i ∈ T, ∑ j ∈ T, entry G l u i j := by
  simp only [partial_pair]
  simp only [Poisson.pair]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← sum_mul,← mul_sum,sq,← mul_assoc]
  rfl

lemma charge_avg (T : Finset V) :
    ∑ I, μ G l I * charge G l u γ T I =
      (∑ i ∈ T, ∑ j ∈ T, entry G l u i j) +
        ∑ i ∈ T, γ i * ∑ j ∈ (others G i ∩ T), entry G l u i j := by
  simp only [charge,mul_add,sum_add_distrib,partial_sq]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hne,ha⟩ := (mem_others G i j).mp (mem_inter.mp hj).1
  rw [mixed_entry G l u hne.symm ha,mul_sum]
  exact sum_congr rfl fun I _ => mul_left_comm _ _ _

variable [Fintype C] (a : C → V → ℝ) (b : C → Finset V → ℝ) {D P : ℝ}

lemma total_charge (T : Finset V)
    (hg : ∀ i, 0 ≤ Inverse.weight (fun j => G.neighborFinset j) D T i) :
    ∑ c, ∑ I, μ G (a c) I *
        charge G (a c) (b c) (Inverse.weight (fun j => G.neighborFinset j) D T) T I ≤
      Inverse.energy (Q G a b) (fun j => G.neighborFinset j) D T := by
  simp only [charge_avg,sum_add_distrib,Inverse.energy]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (hg i)
  unfold Inverse.positive
  have hs : others G i ∩ T ⊆ univ.erase i := fun j hj =>
    mem_erase.mpr ⟨((mem_others G i j).mp (mem_inter.mp hj).1).1,mem_univ _⟩
  exact (sum_le_sum fun j _ => le_max_left (Q G a b i j) 0).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => le_max_right _ _))

omit [Fintype V] [DecidableRel G.Adj] in
lemma partial_blocked {v : V} (ht : ∀ i ∈ T, G.Adj v i) (hv : v ∈ I) (hI : indep G I) :
    partialL G l u T I = 0 := by
  apply sum_eq_zero
  intro i hi
  have hn : i ∉ I := fun h => hI _ hv _ h (ht i hi)
  have hf : ¬free G i I := fun h => h v hv (ht i hi).symm
  simp [L,rate,X,hn,hf]

lemma loss_row {v : V} (ht : T ⊆ G.neighborFinset v) :
    (∑ j ∈ T, -entry G l u v j) =
      ∑ I, μ G l I * X v I * delta v u I * partialL G l u T (I.erase v) := by
  rw [sum_neg_distrib,partial_pair,dirichlet,← sum_neg_distrib]
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : indep G I
  · by_cases hv : v ∈ I
    · have h := partial_blocked G l u (fun i hi => (G.mem_neighborFinset v i).mp (ht hi)) hv hi
      simp only [delta,insert_eq_of_mem hv,h]
      ring
    simp [X,hv]
  simp [μ,wt,hi]

lemma erased_mass {v : V} (ht : T ⊆ G.neighborFinset v)
    (hl : ∀ i, 0 ≤ l i) (F : Finset V → ℝ) :
    ∑ I, wt G l I * X v I * (F (I.erase v))^2 ≤
      l v * ∑ E ∈ exterior T, wt G l E * (F E)^2 := by
  rw [occupy_sum G l v (fun I => (F (I.erase v))^2)]
  apply mul_le_mul_of_nonneg_left _ (hl v)
  rw [exterior,sum_filter]
  refine sum_le_sum fun E _ => ?_
  rw [rest_weight]
  by_cases h : E ⊆ others G v
  · have hn : v ∉ E := fun hv => ((mem_others G v v).mp (h hv)).1 rfl
    have hd : Disjoint E T := disjoint_left.mpr fun i hi hj =>
      ((mem_others G v i).mp (h hi)).2 ((G.mem_neighborFinset v i).mp (ht hj))
    simp [h,hd,hn]
  rw [ite_eq_right h,zero_mul]
  split
  · exact mul_nonneg (wt_nonneg G l hl E) (sq_nonneg _)
  exact le_rfl

lemma erased_energy {v : V} {A : ℝ} (ht : T ⊆ G.neighborFinset v)
    (hl : ∀ i, 0 ≤ l i) (hc : l v ≤ A) (hp : 0 ≤ P)
    (hg : ∀ i, 0 ≤ γ i)
    (he : ∑ E ∈ exterior T, wt G l E * (partialL G l u T E)^2 ≤
      P * ∑ J, wt G l J * charge G l u γ T J) :
    ∑ I, μ G l I * X v I * (partialL G l u T (I.erase v)*partialL G l u T (I.erase v)) ≤
      A * P * ∑ I, μ G l I * charge G l u γ T I := by
  simp only [μ,← sq,div_mul_eq_mul_div,← sum_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Z_pos G l hl).le
  refine (erased_mass G l ht hl (partialL G l u T)).trans ?_
  rw [mul_assoc A]
  exact (mul_le_mul_of_nonneg_left he (hl v)).trans (mul_le_mul_of_nonneg_right hc
    (mul_nonneg hp (sum_nonneg fun I _ =>
      mul_nonneg (wt_nonneg G l hl I) (charge_nonneg G l u γ hg T I))))

/-- One Cauchy--Schwarz bound across all layers. No comparison of the
individual positive parts of different layers is needed. -/
theorem star {v : V} {A : ℝ} (ht : T ⊆ G.neighborFinset v)
    (hl : ∀ c i, 0 ≤ a c i) (hc : ∀ c, a c v ≤ A) (ha : 0 ≤ A) (hp : 0 ≤ P)
    (hg : ∀ i, 0 ≤ Inverse.weight (fun j => G.neighborFinset j) D T i)
    (he : ∀ c, ∑ E ∈ exterior T, wt G (a c) E * (partialL G (a c) (b c) T E)^2 ≤
      P * ∑ J, wt G (a c) J * charge G (a c) (b c)
        (Inverse.weight (fun j => G.neighborFinset j) D T) T J) :
    Inverse.loss (Q G a b) v T ^ 2 ≤ Q G a b v v * (A*P) *
      Inverse.energy (Q G a b) (fun j => G.neighborFinset j) D T := by
  let W (x : C × Finset V) := μ G (a x.1) x.2 * X v x.2
  let F (x : C × Finset V) := delta v (b x.1) x.2
  let B (x : C × Finset V) := partialL G (a x.1) (b x.1) T (x.2.erase v)
  have hw (x) : 0 ≤ W x := by
    apply mul_nonneg (μ_nonneg G _ (hl _) _)
    unfold X
    split <;> norm_num
  have hr : Inverse.loss (Q G a b) v T = ∑ x, W x*F x*B x := by
    rw [Fintype.sum_prod_type,Inverse.loss]
    simp only [Q,← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => loss_row G (a c) (b c) ht
  have hF : ∑ x, W x*(F x*F x) ≤ Q G a b v v := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun c _ => energy_le G (a c) (hl c) (b c) v
  have hB : ∑ x, W x*(B x*B x) ≤ A*P *
      Inverse.energy (Q G a b) (fun j => G.neighborFinset j) D T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_charge G a b T hg) (mul_nonneg ha hp))
    rw [Fintype.sum_prod_type,mul_sum]
    exact sum_le_sum fun c _ => erased_energy G (a c) (b c) _ ht (hl c) (hc c) hp hg (he c)
  rw [hr,mul_assoc (Q G a b v v)]
  exact (cauchy W F B hw).trans (mul_le_mul hF hB
    (sum_nonneg fun x _ => mul_nonneg (hw x) (mul_self_nonneg _)) (diagonal G a b hl _))

end CountingColoring.HC.Gen
