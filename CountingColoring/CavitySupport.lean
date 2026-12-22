module

public import CountingColoring.CavityAvailable

/-! Locality of available colors and the common conditional projection. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Moments
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i j v : Fin n} {C : ℝ}
    {g : Coloring n q → ℝ} {P : Sites n} {x y : Coloring n q}

theorem available_unit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Lists n q) (c : Fin q) (U B : Sites n) (v : Fin n) :
    UnitTest (available G L c U B v) := by
  let A (z : Coloring n q) := (restricted L c U B v) \ ((G.neighborFinset v ∩ U).image z)
  have hle (i : Fin n) (x y) (h : DiffAt i x y) :
      available G L c U B v x ≤ available G L c U B v y + 1 := by
    have sub : A x ⊆ insert (y i) (A y) := by
      intro a ha
      obtain ⟨hl,hn⟩ := mem_sdiff.mp ha
      by_cases he : a = y i
      · exact mem_insert.mpr (Or.inl he)
      refine mem_insert_of_mem (mem_sdiff.mpr ⟨hl,?_⟩)
      intro hm
      obtain ⟨k,hk,hka⟩ := mem_image.mp hm
      have hki : k ≠ i := by rintro rfl; exact he hka.symm
      exact hn (mem_image.mpr ⟨k,hk,(h _ hki).trans hka⟩)
    change ((A x).card : ℝ) ≤ (A y).card+1
    exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
  intro i x y h
  have a := hle i x y h
  have b := hle i y x (fun j hj => (h j hj).symm)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem available_local (P : Sites n) (h : G.neighborFinset v ⊆ P)
    (L : Lists n q) (c : Fin q) (U B : Sites n) (s : Finset (Coloring n q)) :
    Moments.Local s P (available G L c U B v) := by
  intro x _ y _ he
  have eq : (G.neighborFinset v ∩ U).image x = (G.neighborFinset v ∩ U).image y :=
    image_congr (fun j hj => he j (h (mem_inter.mp hj).1))
  rw [available,available,eq]

theorem available_change (hv : v ∈ U.erase i) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Lists n q) (c : Fin q) (B : Sites n) (j : Fin n) (x : Coloring n q) :
    |available G L c U B v x -
      available G L c (U.erase i) (next B (neighbors G B i) i j) v x| ≤ 1 := by
  let B' := next B (neighbors G B i) i j
  let S := G.neighborFinset v
  let A := restricted L c U B v \ ((S ∩ U).image x)
  let A' := restricted L c (U.erase i) B' v \ ((S ∩ U.erase i).image x)
  have hv' := mem_of_mem_erase hv
  have sub : A ⊆ insert c A' := by
    intro a ha
    obtain ⟨hl,hn⟩ := mem_sdiff.mp ha
    by_cases hac : a = c
    · exact mem_insert.mpr (.inl hac)
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨?_, fun h => hn (image_mono x
      (inter_subset_inter (Subset.refl _) (erase_subset _ _)) h)⟩)
    rw [restricted,ite_eq_left hv'] at hl
    rw [restricted,ite_eq_left hv]
    have hm : a ∈ L v := by split at hl; exact hl; exact mem_of_mem_erase hl
    split; exact hm; exact mem_erase.mpr ⟨hac,hm⟩
  have sub' : A' ⊆ insert (x i) A := by
    intro a ha
    obtain ⟨hl,hn⟩ := mem_sdiff.mp ha
    by_cases hai : a = x i
    · exact mem_insert.mpr (.inl hai)
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨?_, ?_⟩)
    · rw [restricted,ite_eq_left hv] at hl
      rw [restricted,ite_eq_left hv']
      by_cases hb : v ∈ B
      · rw [ite_eq_left hb]; split at hl; exact hl; exact mem_of_mem_erase hl
      have hb' : v ∉ B' := fun h => hb (mem_of_mem_erase (mem_sdiff.mp h).1)
      rw [ite_eq_right hb'] at hl
      rwa [ite_eq_right hb]
    intro hm
    obtain ⟨k,hk,hka⟩ := mem_image.mp hm
    have hki : k ≠ i := by rintro rfl; exact hai hka.symm
    exact hn (mem_image.mpr ⟨k,mem_inter.mpr ⟨(mem_inter.mp hk).1,
      mem_erase.mpr ⟨hki,(mem_inter.mp hk).2⟩⟩,hka⟩)
  have h : (A.card:ℝ) ≤ A'.card + 1 := by
    exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
  have h' : (A'.card:ℝ) ≤ A.card + 1 := by
    exact_mod_cast (card_le_card sub').trans (card_insert_le _ _)
  change |(A.card:ℝ)-A'.card| ≤ 1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Reach.avail_lower (h : Reach G L c U B) (hd : ∀ i,G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hv : v ∈ U) (x : Coloring n q) :
    ((q-D:ℕ):ℝ) ≤ available G L c U B v x := by
  have he : (residual G Uᶜ).neighborFinset v = G.neighborFinset v ∩ U := by
    ext z
    rw [(residual G Uᶜ).mem_neighborFinset]
    simp [Transport.residual,hv]
  have h' := h.slack hd hq hs v
  rw [← (residual G Uᶜ).card_neighborFinset_eq_degree,he] at h'
  have h'' := card_image_le (s := G.neighborFinset v ∩ U) (f := x)
  unfold available
  apply Nat.cast_le.mpr
  apply le_trans _ (le_card_sdiff _ _)
  omega

def palette (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (i : Fin n) (x : Coloring n q) : ℝ := ((L i) \ (G.neighborFinset i).image x).card

def rootK (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) (D : ℝ) (i : Fin n) :=
  avg (solutions G L) (palette G L i) / D

def rootH (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (g : Coloring n q → ℝ) (i : Fin n) :=
  cov (solutions G L) g (palette G L i) / avg (solutions G L) (palette G L i)

theorem available_root (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (c : Fin q) (i : Fin n) :
    available G L c univ (Color.allows L c) i = palette G L i := by
  have hl : restricted L c univ (Color.allows L c) i = L i := by
    by_cases hc : c ∈ L i
    · simp [restricted,Color.allows,hc]
    simp [restricted,Color.allows,hc]
  funext x
  simp [available,hl,palette]

theorem meanK_root (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (c : Fin q) (i : Fin n) :
    meanK G L c univ (Color.allows L c) i = avg (solutions G L) (palette G L i) := by
  rw [meanK,Color.start,available_root]

theorem shiftProfile_root (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (c : Fin q) (g : Coloring n q → ℝ) :
    shiftProfile G L c g univ (Color.allows L c) = rootH G L g := by
  funext i
  rw [shiftProfile,Color.start,available_root,meanK_root,rootH]

end CountingColoring.Cavity
