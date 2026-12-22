module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Pi

/-! List colorings, greedy extension and the counting identity of Section 2.
Vertices are numbered in the order in which the algorithm pins them. -/

@[expose] public section
namespace CountingColoring
open Finset
noncomputable section
variable {n q : ℕ}
abbrev Coloring (n q : ℕ) := Fin n → Fin q
abbrev Lists (n q : ℕ) := Fin n → Finset (Fin q)

/-- Restrict a total map to the set of pins. -/
def LegalOn (G : SimpleGraph (Fin n)) (L : Lists n q) (s : Finset (Fin n))
    (σ : Coloring n q) : Prop :=
  (∀ i ∈ s, σ i ∈ L i) ∧
    ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → σ i ≠ σ j

variable (G : SimpleGraph (Fin n)) (L : Lists n q)

/-- Every locally legal pinning extends if the list size exceeds the degree. -/
theorem extend_pins [DecidableRel G.Adj] (slack : ∀ i, G.degree i < (L i).card)
    (s : Finset (Fin n)) (σ : Coloring n q) (hs : LegalOn G L s σ) :
    ∃ τ, LegalOn G L univ τ ∧ ∀ i ∈ s, τ i = σ i := by
  classical
  have step (t : Finset (Fin n)) :
      ∃ τ, LegalOn G L (s ∪ t) τ ∧ ∀ i ∈ s, τ i = σ i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨σ, by simpa using hs, fun _ _ => rfl⟩
    | @insert v t _ ih =>
      obtain ⟨τ, ⟨listed, proper⟩, agree⟩ := ih
      rw [union_insert]
      by_cases hv : v ∈ s ∪ t
      · rw [insert_eq_of_mem hv]
        exact ⟨τ, ⟨listed, proper⟩, agree⟩
      have few : ((G.neighborFinset v).image τ).card < (L v).card := by
        apply lt_of_le_of_lt card_image_le
        simpa only [G.card_neighborFinset_eq_degree] using slack v
      obtain ⟨c, hc, fresh⟩ := exists_mem_notMem_of_card_lt_card few
      have diff (i : Fin n) (hi : G.Adj v i) : τ i ≠ c :=
        fun eq => fresh (mem_image.mpr ⟨i, (G.mem_neighborFinset v i).mpr hi, eq⟩)
      have old (i) (hi : i ∈ s ∪ t) : Function.update τ v c i = τ i :=
        Function.update_of_ne (by rintro rfl; exact hv hi) _ _
      refine ⟨Function.update τ v c, ⟨?_, ?_⟩, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | h
        · simpa using hc
        · rw [old _ h]
          exact listed i h
      · intro i hi j hj adj
        rcases mem_insert.mp hi with rfl | hi'
        · rw [Function.update_self, Function.update_of_ne adj.ne']
          exact (diff _ adj).symm
        rcases mem_insert.mp hj with rfl | hj'
        · rw [Function.update_self, Function.update_of_ne adj.ne]
          exact diff _ adj.symm
        rw [old _ hi', old _ hj']
        exact proper i hi' j hj' adj
      · intro i hi
        exact (old i (mem_union_left _ hi)).trans (agree i hi)
  simpa using step univ

/-- The full list at every vertex gives ordinary proper colorings. -/
def solutions : Finset (Coloring n q) := by
  classical
  exact univ.filter (LegalOn G L univ)

@[simp] theorem mem_solutions {σ : Coloring n q} :
    σ ∈ solutions G L ↔ LegalOn G L univ σ := by
  classical
  simp [solutions]

theorem solutions_nonempty [DecidableRel G.Adj] (slack : ∀ i, G.degree i < (L i).card) :
    (solutions G L).Nonempty := by
  classical
  have pick (i) : (L i).Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (slack i))
  let σ : Coloring n q := fun i => (pick i).choose
  obtain ⟨τ, hτ, _⟩ := extend_pins G L slack ∅ σ (by simp [LegalOn])
  exact ⟨τ, (mem_solutions G L).mpr hτ⟩

/-- Number of extensions matching a fixed coloring at the first k vertices. -/
def extensions (σ : Coloring n q) (k : ℕ) : ℝ := by
  classical
  exact Nat.cast ((solutions G L).filter fun τ => ∀ i : Fin n, i.val < k → τ i = σ i).card

variable {G L} {σ : Coloring n q}

theorem extensions_pos (legal : σ ∈ solutions G L) (k : ℕ) :
    0 < extensions G L σ k := by
  classical
  unfold extensions
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨σ, mem_filter.mpr ⟨legal, fun _ _ => rfl⟩⟩)

@[simp] theorem extensions_zero (G : SimpleGraph (Fin n)) (L : Lists n q) (σ : Coloring n q) :
    extensions G L σ 0 = (solutions G L).card := by
  classical
  simp [extensions]

theorem extensions_full (legal : σ ∈ solutions G L) : extensions G L σ n = 1 := by
  classical
  have singleton : ((solutions G L).filter fun τ => ∀ i : Fin n, i.val < n → τ i = σ i)
      = {σ} := by
    ext τ
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => funext fun i => h.2 i i.isLt, by
      rintro rfl
      exact ⟨legal, fun _ _ => rfl⟩⟩
  unfold extensions
  rw [singleton, card_singleton, Nat.cast_one]

/-- Under the uniform law this is the conditional probability of the next pin. -/
def marginal (G : SimpleGraph (Fin n)) (L : Lists n q) (σ : Coloring n q) (k : ℕ) : ℝ :=
  extensions G L σ (k + 1) / extensions G L σ k

theorem marginal_pos (legal : σ ∈ solutions G L) (k : ℕ) :
    0 < marginal G L σ k := div_pos (extensions_pos legal _) (extensions_pos legal _)

/-- The empty graph is allowed. No independence is assumed. -/
theorem chain_rule (legal : σ ∈ solutions G L) :
    (∏ k ∈ range n, marginal G L σ k) = 1 / (solutions G L).card := by
  have tel (m : ℕ) : (∏ k ∈ range m, marginal G L σ k) =
      extensions G L σ m / extensions G L σ 0 := by
    induction m with
    | zero => rw [prod_range_zero, div_self (extensions_pos legal 0).ne']
    | succ m ih =>
      rw [prod_range_succ, ih, marginal]
      have hm := (extensions_pos legal m).ne'
      have h0 := (extensions_pos legal 0).ne'
      field_simp
  rw [tel, extensions_full legal, extensions_zero]

end
end CountingColoring
