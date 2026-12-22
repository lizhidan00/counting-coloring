module

public import CountingColoring.ErasureLaw

/-!
# Palette estimate from a deterministic envelope

A common exponential tangent is used at every color and observation.
This permits summing over *all* colors available outside the chosen set
and makes the conditioning independent of any tie-breaking convention.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Erasure
open Finset Transport Moments Real
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {T I : Sites n} {c : Fin q} {i j v : Fin n} {x τ : Coloring n q}
    {F : Fin n → Coloring n q → ℝ} {M : ℝ}

theorem flow_tangent (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, HC.S G l i ≤ 4)
    (t : ℝ) :
    ∑ I, HC.wt G l I * (1+t-∑ i ∈ I, Scalar.f (HC.S G l i)) ≤ exp t := by
  let b i := Scalar.f (HC.S G l i)
  let Z := HC.Z G l
  have hz : 0 < Z := HC.Z_pos G l hl
  have hp (i) : Z * (HC.p G l i * b i) =
      ∑ I, HC.wt G l I * (if i ∈ I then b i else 0) := by
    rw [HC.p,sum_mul,mul_sum]
    refine sum_congr rfl fun I _ => ?_
    unfold HC.μ HC.X
    change Z * (HC.wt G l I / Z * _ * _) = _
    split <;> field_simp; simp
  have hsum : Z * (∑ i, HC.p G l i * b i) =
      ∑ I, HC.wt G l I * (∑ i ∈ I, b i) := by
    rw [mul_sum,sum_congr rfl (fun i _ => hp i),sum_comm]
    refine sum_congr rfl fun I _ => ?_
    rw [← mul_sum,← sum_filter,show univ.filter (fun i => i ∈ I) = I by ext; simp]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,← hsum]
  change Z * (1+t) - Z * (∑ i, HC.p G l i * b i) ≤ _
  rw [← mul_sub]
  apply (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (HC.palette_bound G l hl hs) (1+t)) hz.le).trans
  calc
    _ ≤ Z * exp (t - log Z) := mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (t-log Z)]) hz.le
    _ = _ := by rw [exp_sub,exp_log hz,mul_div_cancel₀ _ hz.ne']

def exterior (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (T : Sites n) (v : Fin n) (x : Coloring n q) :=
  L v \ (G.neighborFinset v \ T).image x

def score (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (T : Sites n) (v : Fin n) (t : ℝ) (F : Fin n → Coloring n q → ℝ)
    (c : Fin q) (x : Coloring n q) :=
  if c ∈ exterior G L T v x then 1+t-∑ i ∈ occ T c x, F i x else 0

theorem exterior_restore (_ht : τ ∈ observations G L T c) (hi : I ∈ admissible G L T c τ)
    (v : Fin n) : exterior G L T v (restore c τ I) = exterior G L T v τ := by
  have hm := (mem_admissible.mp hi).2
  have he (j) (hj : j ∈ G.neighborFinset v \ T) : restore c τ I j = τ j :=
    ite_eq_right fun hh => (mem_sdiff.mp hj).2 (hm _ hh).1
  unfold exterior
  rw [image_congr he]

theorem observed_fresh (ht : τ ∈ observations G L T c) (v : Fin n) :
    c ∈ exterior G L T v τ → c ∈ fresh G L τ v := by
  intro hc
  obtain ⟨hl,he⟩ := mem_sdiff.mp hc
  refine mem_sdiff.mpr ⟨hl,?_⟩
  intro h
  obtain ⟨j,hj,hjc⟩ := mem_image.mp h
  by_cases hjt : j ∈ T
  · exact eq_empty_iff_forall_notMem.mp (mem_filter.mp ht).2 j (mem_filter.mpr ⟨hjt,hjc⟩)
  exact he (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,hjt⟩,hjc⟩)

theorem observation_bound (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hF : ∀ i ∈ T, ∀ x ∈ solutions G L, ∀ τ ∈ solutions G L,
      (∀ j, τ j ≠ x j → j ∈ T ∧ x j = x i) →
      Scalar.f (HC.S G (activity G L T (x i) τ) i) ≤ F i x)
    (ht : τ ∈ observations G L T c) (v : Fin n) (t : ℝ) :
    ∑ I, HC.wt G (activity G L T c τ) I * score G L T v t F c (restore c τ I) ≤
    ∑ I, HC.wt G (activity G L T c τ) I *
      (if c ∈ fresh G L (restore c τ I) v then exp t else 0) := by
  let l := activity G L T c τ
  have hl := activity_nonneg hD hq hs T c τ
  have hn (I : Sites n) : 0 ≤ HC.wt G l I *
      (if c ∈ fresh G L (restore c τ I) v then exp t else 0) :=
    mul_nonneg (HC.wt_nonneg G l hl I) (by split <;> positivity)
  by_cases he : c ∈ exterior G L T v τ
  · apply le_trans _ (single_le_sum (fun I _ => hn I) (mem_univ ∅))
    have hf := observed_fresh ht v he
    rw [show restore c τ ∅ = τ by funext; simp [restore],ite_eq_left hf,
      show HC.wt G l ∅ = 1 by simp [HC.wt,HC.indep],one_mul]
    apply le_trans _ (flow_tangent l hl (closed_le hD hq hd hs T c τ) t)
    apply sum_le_sum
    intro I _
    by_cases hi : I ∈ admissible G L T c τ
    · apply mul_le_mul_of_nonneg_left _ (HC.wt_nonneg G l hl I)
      obtain ⟨hx,ha,ho⟩ := erase_reverse ht hi
      rw [score,exterior_restore ht hi,ite_eq_left he,ho]
      apply sub_le_sub_left
      apply sum_le_sum
      intro i hii
      have hc : restore c τ I i = c := ite_eq_left hii
      have ha' := hF i ((mem_admissible.mp hi).2 i hii).1 _ hx _ (mem_filter.mp ht).1
        (by rw [hc]; exact changed ha)
      rw [hc] at ha'
      exact ha'
    rw [zero_weight hi,zero_mul,zero_mul]
  apply sum_le_sum
  intro I _
  apply le_trans _ (hn I)
  by_cases hi : I ∈ admissible G L T c τ
  · rw [score,exterior_restore ht hi,ite_eq_right he,mul_zero]
  rw [zero_weight hi,zero_mul]


theorem exterior_card (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hT : T ⊆ G.neighborFinset v)
    (x : Coloring n q) :
    (11:ℝ)/25*D + T.card ≤ (exterior G L T v x).card := by
  have ha : (q-D) + T.card ≤ (exterior G L T v x).card := by
    unfold exterior
    apply le_trans _ (le_card_sdiff _ _)
    have he := card_image_le (s := G.neighborFinset v \ T) (f := x)
    rw [card_sdiff_of_subset hT,G.card_neighborFinset_eq_degree] at he
    have hb := hs v
    have hc := card_le_card hT
    rw [G.card_neighborFinset_eq_degree] at hc
    omega
  have hb : (11:ℝ)*D ≤ 25*((q-D:ℕ):ℝ) := by exact_mod_cast (by omega : 11*D ≤ 25*(q-D))
  have hc : ((q-D:ℕ):ℝ)+T.card ≤ (exterior G L T v x).card := by exact_mod_cast ha
  linarith

theorem score_sum (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hT : T ⊆ G.neighborFinset v)
    (h0 : ∀ i ∈ T, ∀ x ∈ solutions G L, 0 ≤ F i x)
    (hx : x ∈ solutions G L) {t : ℝ} (ht : 0 ≤ t) :
    (11/25*D + (T.card:ℝ))*(1+t) - ∑ i ∈ T, F i x ≤ ∑ c, score G L T v t F c x := by
  unfold score
  rw [← sum_filter,show univ.filter (fun c => c ∈ exterior G L T v x) =
    exterior G L T v x by ext; simp, sum_sub_distrib,sum_const,nsmul_eq_mul]
  refine sub_le_sub (mul_le_mul_of_nonneg_right (exterior_card hD hq hs hT x)
    (by linarith)) ?_
  simp_rw [occ,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_ite_eq]
  split
  · exact le_rfl
  exact h0 _ hi _ hx

theorem bound (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hT : T ⊆ G.neighborFinset v) (hM : 0 ≤ M)
    (hF : ∀ i ∈ T, ∀ x ∈ solutions G L, ∀ τ ∈ solutions G L,
      (∀ j, τ j ≠ x j → j ∈ T ∧ x j = x i) →
      Scalar.f (HC.S G (activity G L T (x i) τ) i) ≤ F i x)
    (h0 : ∀ i ∈ T, ∀ x ∈ solutions G L, 0 ≤ F i x)
    (hsum : avg (solutions G L) (fun x => ∑ i ∈ T, F i x) ≤ M) :
    (11/25 + T.card/(D:ℝ)) * Real.exp (-(M / (11/25*D + T.card))) ≤ rootK G L D v := by
  let m := (11:ℝ)/25*D + T.card
  let t := M/m
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 0 < m := by unfold m; positivity
  have ht : 0 ≤ t := div_nonneg hM hm.le
  have hn := solutions_nonempty G L (fun j => by have := hs j; omega)
  have he (c : Fin q) : ∑ x ∈ solutions G L, score G L T v t F c x ≤
      ∑ x ∈ solutions G L, if c ∈ fresh G L x v then exp t else 0 := by
    rw [change_variables hD hq hs T c,change_variables hD hq hs T c
      (fun x => if c ∈ fresh G L x v then exp t else 0)]
    exact sum_le_sum fun τ ha => observation_bound hD hq hd hs hF ha v t
  have hr (x : Coloring n q) :
      (∑ c, if c ∈ fresh G L x v then exp t else 0) = exp t * palette G L v x := by
    rw [← sum_filter,show univ.filter (fun c => c ∈ fresh G L x v) = fresh G L x v by ext; simp,
      sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hb : avg (solutions G L) (fun x => ∑ c, score G L T v t F c x) ≤
      avg (solutions G L) (fun x => exp t * palette G L v x) := by
    simp_rw [← hr]
    unfold avg
    rw [sum_comm,sum_comm (s := solutions G L) (t := univ) (f := fun x c =>
      if c ∈ fresh G L x v then exp t else 0)]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun c _ => he c)) (by positivity)
  have ha := (avg_mono fun x hx => score_sum hD hq hs hT h0 hx ht).trans hb
  rw [avg_sub,avg_const hn,avg_mul] at ha
  have hc : m ≤ exp t * avg (solutions G L) (palette G L v) := by
    have ht' : m*t = M := mul_div_cancel₀ _ hm.ne'
    change m*(1+t) - _ ≤ _ at ha
    linarith
  change _ * exp (-t) ≤ avg (solutions G L) (palette G L v) / D
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp,
    show (11/25 + T.card/(D:ℝ))*D = m by unfold m; field_simp, mul_comm]
  exact hc

end CountingColoring.Cavity.Erasure
