module

public import CountingColoring.CavityProjection

/-! The law after deletion is the inverse-availability tilt of the old law.
The coordinate of the deleted site is set to the anchor. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Moments Color
variable {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {L : Lists n q} {c : Fin q} {U B : Sites n} {i : Fin n}

def choices (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (U : Sites n) (i : Fin n) (x : Coloring n q) :=
  L i \ ((G.neighborFinset i ∩ U).image x)

theorem site_fiber (hi : i ∈ U) (hb : i ∈ B) {y : Coloring n q}
    (hy : y ∈ states G L c (U.erase i) (B.erase i)) :
    (states G L c U B).filter (fun x => Function.update x i c = y) =
      (choices G L U i y).image (fun a => Function.update y i a) := by
  classical
  obtain ⟨⟨hl,hg⟩,ha,hm⟩ := (mem_states G L c).mp hy
  have hyi := ha _ (notMem_erase _ _)
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hx,rfl⟩
    obtain ⟨⟨hxl,hxg⟩,_⟩ := (mem_states G L c).mp hx
    refine ⟨x i,mem_sdiff.mpr ⟨hxl i hi,?_⟩,by simp⟩
    intro hx'
    obtain ⟨j,hj,he⟩ := mem_image.mp hx'
    obtain ⟨had,hU⟩ := mem_inter.mp hj
    have had' := (G.mem_neighborFinset _ _).mp had
    rw [Function.update_of_ne had'.ne'] at he
    exact hxg i hi j hU had' he.symm
  rintro ⟨a,ha',rfl⟩
  obtain ⟨hL,hn⟩ := mem_sdiff.mp ha'
  have diff (j) (hj : j ∈ U) (h : G.Adj i j) : y j ≠ a := fun he =>
    hn (mem_image.mpr ⟨j,mem_inter.mpr ⟨(G.mem_neighborFinset i j).mpr h,hj⟩,he⟩)
  refine ⟨(mem_states G L c).mpr ⟨⟨?_,?_⟩,?_,?_⟩,by simp [← hyi]⟩
  · intro j hj
    by_cases h : j = i
    · subst j; simpa using hL
    rw [Function.update_of_ne h]
    exact hl _ (mem_erase.mpr ⟨h,hj⟩)
  · intro j hj k hk h
    by_cases hji : j = i
    · subst j; rw [Function.update_self,Function.update_of_ne h.ne']; exact (diff k hk h).symm
    by_cases hki : k = i
    · subst k; rw [Function.update_self,Function.update_of_ne h.ne]; exact diff j hj h.symm
    rw [Function.update_of_ne hji,Function.update_of_ne hki]
    exact hg _ (mem_erase.mpr ⟨hji,hj⟩) _ (mem_erase.mpr ⟨hki,hk⟩) h
  · intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hj hi)]
    exact ha _ (fun h => hj (mem_of_mem_erase h))
  intro j hj he
  by_cases h : j = i
  · exact h.symm ▸ hb
  rw [Function.update_of_ne h] at he
  exact mem_of_mem_erase (hm _ (mem_erase.mpr ⟨h,hj⟩) he)

theorem site_sum (hi : i ∈ U) (hb : i ∈ B)
    (hk : ∀ x, 0 < available G L c U B i x) (g : Coloring n q → ℝ) :
    ∑ x ∈ states G L c U B, g (Function.update x i c) / available G L c U B i x =
      ∑ y ∈ states G L c (U.erase i) (B.erase i), g y := by
  let π := fun x : Coloring n q => Function.update x i c
  have map (x) (hx : x ∈ states G L c U B) :
      π x ∈ states G L c (U.erase i) (B.erase i) := delete_mem hx
  rw [← sum_fiberwise_of_maps_to map]
  apply sum_congr rfl
  intro y hy
  let T := (states G L c U B).filter fun x => π x = y
  have he : T.card = (choices G L U i y).card := by
    unfold T π
    rw [site_fiber hi hb hy]
    apply card_image_of_injective
    intro a b hab
    simpa using congrFun hab i
  have eq : available G L c U B i y = (T.card : ℝ) := by
    simp [available,restricted,hi,hb,he,choices]
  have hT : (T.card : ℝ) ≠ 0 := (eq ▸ hk y : (0:ℝ) < T.card).ne'
  calc
    _ = ∑ _x ∈ T, g y / T.card := by
      apply sum_congr rfl
      intro x hx
      have hxy := (mem_filter.mp hx).2
      have h : available G L c U B i x = available G L c U B i y := by
        rw [← hxy]
        unfold available
        have e : (G.neighborFinset i ∩ U).image x = (G.neighborFinset i ∩ U).image (π x) :=
          image_congr fun j hj => (Function.update_of_ne
            ((G.mem_neighborFinset _ _).mp (mem_inter.mp hj).1).ne' _ _).symm
        rw [e]
      rw [h,eq,show Function.update x i c = y from hxy]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hT]

theorem site_law (hi : i ∈ U) (hb : i ∈ B) (hne : (states G L c U B).Nonempty)
    (hk : ∀ x, 0 < available G L c U B i x) (g : Coloring n q → ℝ) :
    let S := states G L c U B
    let T := states G L c (U.erase i) (B.erase i)
    let t := (S.card:ℝ)/T.card
    avg S (fun x => t / available G L c U B i x * g (Function.update x i c)) = avg T g := by
  intro S T t
  have hS : (S.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hne) : (0:ℝ)< S.card).ne'
  simp_rw [div_mul_eq_mul_div, mul_div_assoc]
  rw [avg_mul,avg,site_sum hi hb hk,avg]
  unfold t
  field_simp
  rfl

end CountingColoring.Cavity
