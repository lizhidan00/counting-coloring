module

public import CountingColoring.Separation

/-! Breadth-first separators in a finite graph, including disconnected graphs. -/

@[expose] public section

namespace CountingColoring.Balls

open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Interior and frontier before processing layer R. -/
def levels (r : Fin n) : ℕ → Finset (Fin n) × Finset (Fin n)
  | 0 => (∅, {r})
  | R+1 =>
    let p := levels r R
    let seen := p.1 ∪ p.2
    (seen, p.2.biUnion (fun i => G.neighborFinset i) \ seen)

def core (R : ℕ) (r : Fin n) := (levels G r R).1
def shell (R : ℕ) (r : Fin n) := (levels G r R).2

theorem core_succ (R : ℕ) (r : Fin n) :
    core G (R+1) r = core G R r ∪ shell G R r := rfl

theorem shell_succ (R : ℕ) (r : Fin n) :
    shell G (R+1) r = (shell G R r).biUnion (fun i => G.neighborFinset i) \ core G (R+1) r := rfl

theorem fresh (R : ℕ) (r j : Fin n) (hj : j ∈ shell G R r) : j ∉ core G R r := by
  cases R with
  | zero => exact notMem_empty _
  | succ R => exact (mem_sdiff.mp hj).2

theorem separates (R : ℕ) (r : Fin n) :
    Separation.Separates G (core G R r) (shell G R r) := by
  induction R with
  | zero =>
    intro i hi
    exact False.elim (notMem_empty i hi)
  | succ R ih =>
    intro i hi j hj adj
    rw [shell_succ]
    refine mem_sdiff.mpr ⟨?_, hj⟩
    rcases mem_union.mp hi with h | h
    · have h' := ih i h j (fun hm => hj (mem_union_left _ hm)) adj
      exact False.elim (hj (mem_union_right _ h'))
    exact mem_biUnion.mpr ⟨i, h, (G.mem_neighborFinset i j).mpr adj⟩

theorem sep {R : ℕ} (hr : 2 ≤ R) (r : Fin n) :
    Separation.Separates G (core G R r) (shell G R r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact separates G (2 + k) r

theorem core_mono (r : Fin n) : Monotone (fun R => core G R r) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [core_succ]
  exact subset_union_left

theorem inside {R : ℕ} (hr : 2 ≤ R) (r : Fin n) : r ∈ core G R r :=
  core_mono G r (show 1 ≤ R by omega) (mem_union_right _ (mem_singleton_self r))

theorem out {R : ℕ} (hr : 2 ≤ R) (r : Fin n) : r ∉ shell G R r :=
  fun hj => fresh G R r r hj (inside G hr r)

theorem far {R : ℕ} (hr : 2 ≤ R) (r : Fin n) :
    ∀ j ∈ shell G R r, ¬G.Adj r j := by
  intro j hj adj
  apply fresh G R r j hj
  apply core_mono G r hr
  by_cases h : j ∈ core G 1 r
  · exact mem_union_left _ h
  exact mem_union_right _ (separates G 1 r r (mem_union_right _ (mem_singleton_self r)) j h adj)

theorem size {D : ℕ} (hd : ∀ i, G.degree i ≤ D) (R : ℕ) (r : Fin n) :
    (shell G R r).card ≤ D^R := by
  induction R with
  | zero => simp [shell, levels]
  | succ R ih =>
    rw [shell_succ, pow_succ]
    apply (card_le_card sdiff_subset).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ shell G R r, D := by
        refine sum_le_sum fun i _ => ?_
        rw [G.card_neighborFinset_eq_degree]
        exact hd i
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right D ih

/-- Nonempty layers are consecutive. Each contributes a new vertex. -/
theorem growth (R : ℕ) (r : Fin n) (h : (shell G R r).Nonempty) :
    R < (core G (R+1) r).card := by
  induction R with
  | zero =>
    apply card_pos.mpr
    exact ⟨r, mem_union_right _ (mem_singleton_self r)⟩
  | succ R ih =>
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy, _⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
    have hs : core G (R+1) r ⊂ core G (R+1+1) r := by
      apply (ssubset_iff_of_subset (core_mono G r (Nat.le_succ _))).mpr
      exact ⟨x, mem_union_right _ hx, fresh G _ _ _ hx⟩
    exact lt_of_le_of_lt (ih ⟨y, hy⟩) (card_lt_card hs)

theorem empty {R : ℕ} (hn : n ≤ R) (r : Fin n) : shell G R r = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro h
  have hb := card_le_univ (core G (R+1) r)
  rw [Fintype.card_fin] at hb
  exact (not_lt_of_ge (hb.trans hn)) (growth G R r h)

end CountingColoring.Balls
