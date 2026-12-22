module

public import CountingColoring.Adaptive

/-! Constructive witnesses for the counting reduction. Each recoloring
avoids the current colors of every neighbor, including those that will
be processed later. Degree slack guarantees a choice. -/

@[expose] public section
namespace CountingColoring.Greedy
open Finset
variable {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)

def free (x : Coloring n q) (v : Fin n) : Finset (Fin q) :=
  L v \ (G.neighborFinset v).image x

def pick (x : Coloring n q) (v : Fin n) : Fin q :=
  if h : (free G L x v).Nonempty then (free G L x v).min' h else x v

theorem pick_valid (slack : ∀ i, G.degree i < (L i).card) (x : Coloring n q) (v : Fin n) :
    pick G L x v ∈ L v ∧ ∀ j, G.Adj v j → pick G L x v ≠ x j := by
  have h : ((G.neighborFinset v).image x).card < (L v).card :=
    card_image_le.trans_lt (by simpa using slack v)
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card h
  have hw : (free G L x v).Nonempty := ⟨a,mem_sdiff.mpr ⟨ha,hn⟩⟩
  rw [pick,dite_eq_left hw]
  have hs := mem_sdiff.mp (min'_mem _ hw)
  exact ⟨hs.1,fun j hj he => hs.2 (mem_image.mpr ⟨j,(G.mem_neighborFinset v j).mpr hj,he.symm⟩)⟩

def visit (P : Finset (Fin n)) (x : Coloring n q) : List (Fin n) → Coloring n q
  | [] => x
  | v :: vs =>
    let y := visit P x vs
    if v ∈ P then y else Function.update y v (pick G L y v)

theorem valid (slack : ∀ i, G.degree i < (L i).card) (P : Finset (Fin n))
    (x : Coloring n q) (hx : LegalOn G L P x) (vs : List (Fin n)) :
    LegalOn G L (P ∪ vs.toFinset) (visit G L P x vs) ∧
      ∀ i ∈ P, visit G L P x vs i = x i := by
  induction vs with
  | nil => simp [visit,hx]
  | cons v vs ih =>
    rw [visit,List.toFinset_cons,union_insert]
    by_cases hv : v ∈ P
    · rw [ite_eq_left hv,insert_eq_of_mem (mem_union_left _ hv)]
      exact ih
    rw [ite_eq_right hv]
    let y := visit G L P x vs
    obtain ⟨listed,proper⟩ := ih.1
    obtain ⟨ha,hne⟩ := pick_valid G L slack y v
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi
      by_cases he : i = v
      · subst i; rw [Function.update_self]; exact ha
      rw [Function.update_of_ne he]
      exact listed _ ((mem_insert.mp hi).resolve_left he)
    · intro i hi j hj adj
      by_cases he : i = v
      · subst i
        rw [Function.update_self,Function.update_of_ne adj.ne']
        exact hne j adj
      rw [Function.update_of_ne he]
      by_cases he' : j = v
      · subst j
        rw [Function.update_self]
        exact (hne i adj.symm).symm
      rw [Function.update_of_ne he']
      exact proper _ ((mem_insert.mp hi).resolve_left he) _ ((mem_insert.mp hj).resolve_left he') adj
    intro i hi
    rw [Function.update_of_ne (by rintro rfl; exact hv hi : i ≠ v)]
    exact ih.2 i hi

def extend (P : Finset (Fin n)) (x : Coloring n q) :=
  visit G L P x (List.finRange n).reverse

theorem extend_valid (slack : ∀ i, G.degree i < (L i).card) (P : Finset (Fin n))
    (x : Coloring n q) (hx : LegalOn G L P x) :
    extend G L P x ∈ solutions G L ∧ ∀ i ∈ P, extend G L P x i = x i := by
  have h := valid G L slack P x hx (List.finRange n).reverse
  have hfull : (List.finRange n).reverse.toFinset = univ := by ext; simp
  simp only [hfull,union_eq_right.mpr (subset_univ _)] at h
  exact ⟨(mem_solutions _ _).mpr h.1,h.2⟩

def witness (hq : 0 < q) :=
  extend G (Adaptive.full n q) ∅ (fun _ => ⟨0,hq⟩)

theorem witness_valid {D : ℕ} (hd : ∀ i, G.degree i ≤ D) (hq : D < q) :
    witness G ((Nat.zero_le D).trans_lt hq) ∈ solutions G (Adaptive.full n q) :=
  (extend_valid G _ (fun i => by simpa [Adaptive.full] using (hd i).trans_lt hq) _
    (fun _ => ⟨0,(Nat.zero_le D).trans_lt hq⟩) (by simp [LegalOn])).1

end CountingColoring.Greedy
