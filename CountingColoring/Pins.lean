module

public import CountingColoring.Separation

/-!
# Revealing a separator prefix is equivalent to adding pins

The revealed coordinates lie in the complement of J within the
separator. An arbitrary feasible extension of a nonempty prefix can
serve as the coloring specifying all old and new pins.
-/

@[expose] public section
namespace CountingColoring.Pins
open Finset
noncomputable section

variable {n q : ℕ}

/-- Pins are intersected with the original lists, so prescribing a
forbidden color leaves the corresponding list empty. -/
def restrict (L : Lists n q) (P : Finset (Fin n)) (σ : Coloring n q) : Lists n q :=
  fun i => if i ∈ P then {σ i} ∩ L i else L i

@[simp] theorem mem_restrict (G : SimpleGraph (Fin n)) (L : Lists n q)
    (P : Finset (Fin n)) (σ : Coloring n q) {x : Coloring n q} :
    x ∈ solutions G (restrict L P σ) ↔ x ∈ solutions G L ∧ ∀ i ∈ P, x i = σ i := by
  rw [mem_solutions, mem_solutions]
  constructor
  · rintro ⟨hl, hg⟩
    refine ⟨⟨?_, hg⟩, ?_⟩
    · intro i hi
      have h := hl i hi
      unfold restrict at h
      split at h
      · exact (mem_inter.mp h).2
      · exact h
    · intro i hi
      have h := hl i (mem_univ _)
      rw [restrict, ite_eq_left hi] at h
      exact mem_singleton.mp (mem_inter.mp h).1
  · rintro ⟨⟨hl, hg⟩, he⟩
    refine ⟨?_, hg⟩
    intro i hi
    unfold restrict
    split
    · rename_i hp
      exact mem_inter.mpr ⟨mem_singleton.mpr (he i hp), hl i hi⟩
    · exact hl i hi

/-- Original vertex indices of the revealed sites. -/
def extra (S : Finset (Fin n)) (J : Finset ↥S) : Finset (Fin n) :=
  (univ \ J).image Subtype.val

@[simp] theorem mem_extra {S : Finset (Fin n)} {J : Finset ↥S} {i : S} :
    i.val ∈ extra S J ↔ i ∉ J := by
  constructor
  · intro h
    obtain ⟨j, hj, hji⟩ := mem_image.mp h
    have he : j = i := Subtype.ext hji
    subst j
    exact (mem_sdiff.mp hj).2
  · intro hi
    exact mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, rfl⟩

theorem child_free {S P : Finset (Fin n)} {J : Finset ↥S}
    (hs : Disjoint S P) {i : S} (hi : i ∈ J) : i.val ∉ P ∪ extra S J := by
  intro h
  rcases mem_union.mp h with h | h
  · exact disjoint_left.mp hs i.property h
  · exact mem_extra.mp h hi

/-- The reachable states in a prefix are exactly the original states
agreeing with one representative on the coordinates already revealed. -/
theorem prefix_iff {S : Finset (Fin n)} {B T : Finset (S → Fin q)} {J : Finset ↥S}
    (hp : Sphere.Prefix (fun ξ i => ξ i) B univ T J) :
    ∀ ξ ∈ T, ∀ η ∈ B, η ∈ T ↔ ∀ i ∉ J, η i = ξ i := by
  induction hp with
  | root =>
    intro ξ _ η hη
    exact ⟨fun _ i hi => False.elim (hi (mem_univ _)), fun _ => hη⟩
  | @pin s J i hp hi c ih =>
    intro ξ hξ η hη
    obtain ⟨hξs, hξi⟩ := mem_filter.mp hξ
    constructor
    · intro h j hj
      obtain ⟨hηs, hηi⟩ := mem_filter.mp h
      by_cases he : j = i
      · subst j
        exact hηi.trans hξi.symm
      exact (ih ξ hξs η hη).mp hηs j fun hj' => hj (mem_erase.mpr ⟨he, hj'⟩)
    · intro h
      refine mem_filter.mpr ⟨(ih ξ hξs η hη).mpr ?_, ?_⟩
      · intro j hj
        exact h j fun hm => hj (mem_erase.mp hm).2
      · exact (h i (notMem_erase _ _)).trans hξi

/-- Nonempty prefixes yield precisely the solution sets of children
with all additional pins installed. -/
theorem child (G : SimpleGraph (Fin n)) (L : Lists n q) (P : Finset (Fin n))
    (σ : Coloring n q) (S : Finset (Fin n)) {T : Finset (S → Fin q)} {J : Finset ↥S}
    (hp : Sphere.Prefix (fun ξ i => ξ i) (Separation.states G (restrict L P σ) S) univ T J)
    (ht : T.Nonempty) :
    ∃ τ : Coloring n q, τ ∈ solutions G L ∧
      solutions G (restrict L (P ∪ extra S J) τ) = Separation.selected G (restrict L P σ) S T := by
  obtain ⟨ξ, hξ⟩ := ht
  have hstate := Separation.prefix_subset G (restrict L P σ) S hp hξ
  obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hstate
  obtain ⟨hbase, hold⟩ := (mem_restrict G L P σ).mp hτ
  refine ⟨τ, hbase, ?_⟩
  ext x
  rw [mem_restrict, Separation.selected, mem_filter]
  constructor
  · rintro ⟨hx, he⟩
    have hx' : x ∈ solutions G (restrict L P σ) :=
      (mem_restrict G L P σ).mpr ⟨hx, fun i hi =>
        (he i (mem_union_left _ hi)).trans (hold i hi)⟩
    refine ⟨hx', (prefix_iff hp _ hξ _ (mem_image_of_mem _ hx')).mpr ?_⟩
    intro i hi
    exact he i.val (mem_union_right _ (mem_extra.mpr hi))
  · rintro ⟨hx, hpart⟩
    have he := (prefix_iff hp _ hξ _ (mem_image_of_mem _ hx)).mp hpart
    obtain ⟨hx', hxP⟩ := (mem_restrict G L P σ).mp hx
    refine ⟨hx', ?_⟩
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (hxP i hi).trans (hold i hi).symm
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact he j (mem_sdiff.mp hj).2

end
end CountingColoring.Pins
