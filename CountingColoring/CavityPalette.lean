module

public import CountingColoring.CavityGraph

/-! The coloring cavity denominator counts the extensions of a uniformly
chosen deleted assignment. Its elementary bounds use two injections. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Color
open Finset Sphere

variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i : Fin n}

omit [DecidableRel G.Adj] in
lemma delete_mem {σ : Coloring n q} (h : σ ∈ states G L c U B) :
    Function.update σ i c ∈ states G L c (U.erase i) (B.erase i) := by
  obtain ⟨⟨hl,hg⟩,ha,hm⟩ := (mem_states G L c).mp h
  have he j (hj : j ∈ U.erase i) : Function.update σ i c j = σ j :=
    Function.update_of_ne (mem_erase.mp hj).1 _ _
  refine (mem_states G L c).mpr ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j hj
    rw [he j hj]
    exact hl j (mem_of_mem_erase hj)
  · intro j hj k hk
    rw [he j hj,he k hk]
    exact hg j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
  · intro j hj
    by_cases hn : j = i
    · subst j; simp
    rw [Function.update_of_ne hn]
    exact ha j (fun h => hj (mem_erase.mpr ⟨hn,h⟩))
  intro j hj h
  rw [he j hj] at h
  exact mem_erase.mpr ⟨(mem_erase.mp hj).1,hm _ (mem_of_mem_erase hj) h⟩

omit [DecidableRel G.Adj] in
lemma cardinal_upper :
    (states G L c U B).card ≤ (states G L c (U.erase i) (B.erase i)).card * q := by
  conv_rhs => arg 2; rw [← card_fin q]
  rw [← card_product]
  apply card_le_card_of_injOn fun σ => (Function.update σ i c,σ i)
  · exact fun _ h => mem_product.mpr ⟨delete_mem h,mem_univ _⟩
  intro σ _ η _ he
  funext j
  by_cases hji : j = i
  · subst j; exact congrArg Prod.snd he
  have h' : Function.update σ i c = Function.update η i c := congrArg Prod.fst he
  simpa [Function.update_of_ne hji] using congrFun h' j

lemma cardinal_lower (hsl : G.degree i + (q-D) ≤ (L i).card)
    (hi : i ∈ B) (hi' : i ∈ U) :
    (states G L c (U.erase i) (B.erase i)).card * (q-D) ≤ (states G L c U B).card := by
  let F := states G L c (U.erase i) (B.erase i)
  let choices (σ : Coloring n q) := L i \ (G.neighborFinset i).image σ
  have hc (σ) : q-D ≤ (choices σ).card := by
    have h := le_card_sdiff ((G.neighborFinset i).image σ) (L i)
    have he := card_image_le (s := G.neighborFinset i) (f := σ)
    rw [G.card_neighborFinset_eq_degree] at he
    unfold choices
    omega
  calc
    _ = ∑ _σ ∈ F, (q-D) := by rw [sum_const,smul_eq_mul]
    _ ≤ (F.sigma (α := fun _ => Fin q) choices).card := by
      rw [card_sigma]
      exact sum_le_sum fun σ _ => hc σ
    _ ≤ _ := by
      apply card_le_card_of_injOn fun z => Function.update z.1 i z.2
      · rintro ⟨σ,a⟩ h
        obtain ⟨hs,hc⟩ := mem_sigma.mp h
        obtain ⟨⟨hl,hg⟩,ha,hm⟩ := (mem_states G L c).mp hs
        obtain ⟨hL,hfresh⟩ := mem_sdiff.mp hc
        have hn j (hj : G.Adj i j) : σ j ≠ a :=
          fun he => hfresh (mem_image.mpr ⟨j,(G.mem_neighborFinset i j).mpr hj,he⟩)
        change Function.update σ i a ∈ states G L c U B
        refine (mem_states G L c).mpr ⟨⟨?_,?_⟩,?_,?_⟩
        · intro j hj
          by_cases hji : j = i
          · subst j; simpa using hL
          rw [Function.update_of_ne hji]
          exact hl _ (mem_erase.mpr ⟨hji,hj⟩)
        · intro j hj k hk h
          by_cases hji : j = i
          · subst j
            rw [Function.update_self,Function.update_of_ne h.ne']
            exact (hn k h).symm
          by_cases hki : k = i
          · subst k
            rw [Function.update_self,Function.update_of_ne h.ne]
            exact hn j h.symm
          rw [Function.update_of_ne hji,Function.update_of_ne hki]
          exact hg _ (mem_erase.mpr ⟨hji,hj⟩) _ (mem_erase.mpr ⟨hki,hk⟩) h
        · intro j hj
          rw [Function.update_of_ne (by rintro rfl; exact hj hi' : j ≠ i)]
          exact ha _ (fun h => hj (mem_of_mem_erase h))
        intro j hj he
        by_cases hji : j = i
        · subst j; exact hi
        rw [Function.update_of_ne hji] at he
        exact mem_of_mem_erase (hm _ (mem_erase.mpr ⟨hji,hj⟩) he)
      rintro ⟨σ,a⟩ hσ ⟨η,b⟩ hη he
      have hcol : a = b := by simpa using congrFun he i
      have hab : σ = η := by
        funext j
        by_cases hji : j = i
        · subst j
          have h₁ := ((mem_states G L c).mp (mem_sigma.mp hσ).1).2.1 i (notMem_erase _ _)
          have h₂ := ((mem_states G L c).mp (mem_sigma.mp hη).1).2.1 i (notMem_erase _ _)
          exact h₁.trans h₂.symm
        simpa [Function.update_of_ne hji] using congrFun he j
      subst η b
      rfl

theorem k_bounds (hD : 400 ≤ D) (h₁ : 36*D ≤ 25*q) (h₂ : q ≤ 2*D)
    (hs : G.degree i + (q-D) ≤ (L i).card) (hi : i ∈ B) (hi' : i ∈ U)
    (hne : (hit (states G L c U B) (uses c i)).Nonempty) :
    11/25 ≤ k G L c D U B i ∧ k G L c D U B i ≤ 2 := by
  obtain ⟨σ,hσ⟩ := hne
  let M := states G L c U B
  let F := states G L c (U.erase i) (B.erase i)
  have hp : F.Nonempty := ⟨_,delete_mem (mem_hit.mp hσ).1⟩
  have hf : (0:ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hp)
  have hd : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlow : (F.card : ℝ) * ((q-D:ℕ):ℝ) ≤ M.card := by
    exact_mod_cast cardinal_lower (c := c) hs hi hi'
  have hup : (M.card:ℝ) ≤ F.card * (q:ℝ) := by exact_mod_cast cardinal_upper
  have ha : (11:ℝ) * D ≤ 25*((q-D:ℕ):ℝ) := by exact_mod_cast (by omega : 11*D ≤ 25*(q-D))
  have hb : (q:ℝ) ≤ 2*D := by exact_mod_cast h₂
  have he (S : Finset (Coloring n q)) : mass S unitW = (S.card:ℝ) := by simp [mass,unitW]
  rw [k,he,he]
  change 11/25 ≤ (M.card:ℝ) / (D * (F.card:ℝ)) ∧ (M.card:ℝ) / (D * (F.card:ℝ)) ≤ 2
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha hf.le]
  · linarith [mul_le_mul_of_nonneg_left hb hf.le]

end CountingColoring.Cavity.Color
