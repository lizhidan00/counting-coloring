module

public import CountingColoring.TransportTV

/-!
# Absorbing pins into ordinary list instances

When comparing two tuples on P differing at r, isolate P without r and
remove their colors from their unpinned neighbors. Do not remove them
from the list at r, since edges internal to P have been discarded.
The isolated vertices have unrestricted lists, and their extra
multiplicity cancels in every normalized average.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Transport
open Finset Separation
variable {n q D : ℕ} {G : SimpleGraph (Fin n)}
  {P T : Finset (Fin n)} {σ τ : Coloring n q} {r : Fin n}

def ListBound (D q : ℕ) (C : ℝ) : Prop :=
  ∀ {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (L : Lists n q),
    (∀ i, H.degree i ≤ D) → (∀ i, H.degree i + (q-D) ≤ (L i).card) →
    ∀ (r : Fin n) (a : Fin q), a ∈ L r → ∀ f : Coloring n q → ℝ, UnitTest f →
      |avg (pinned (solutions H L) r a) f - avg (solutions H L) f| ≤ C

/-- Averaging a pullback under a substitution of fixed coordinates.
The unrestricted coordinates in T contribute the same multiplicity
to each configuration in W. -/
theorem avg_restore (T : Finset (Fin n)) (σ : Coloring n q)
    (S W : Finset (Coloring n q)) (f : Coloring n q → ℝ)
    (hs : ∀ x, x ∈ S ↔ splice T σ x ∈ W)
    (hw : ∀ x ∈ W, ∀ i ∈ T, x i = σ i) :
    avg S (fun x => f (splice T σ x)) = avg W f := by
  have restore (w : Coloring n q) (h : w ∈ W) (x : Coloring n q) :
      splice T σ (splice T x w) = w := by
    funext i
    by_cases hi : i ∈ T
    · simp [splice,hi,hw w h i hi]
    simp [splice,hi]
  by_cases hS : S.Nonempty
  · have hC : avg S (fun _ => avg W f) = avg W f := by
      rw [avg, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne')]
    refine Eq.trans (tower S (part T) _ _ ?_).symm hC
    intro x _
    let A := S.filter (fun y => part T y = part T x)
    have h₁ (y) (hy : y ∈ A) : splice T σ y ∈ W := (hs _).mp (mem_filter.mp hy).1
    have h₂ (w) (hw' : w ∈ W) : splice T x w ∈ A :=
      mem_filter.mpr ⟨(hs _).mpr (by rw [restore _ hw']; exact hw'), by
        funext i
        simp [splice,part,i.property]⟩
    have h₃ (y) (hy : y ∈ A) : splice T x (splice T σ y) = y := by
      funext i
      by_cases hi : i ∈ T
      · rw [splice,ite_eq_left hi]
        exact (congrFun (mem_filter.mp hy).2 ⟨i,hi⟩).symm
      simp [splice,hi]
    have h₄ (w) (hw' : w ∈ W) := restore w hw' x
    change avg W f = avg A (fun x => f (splice T σ x))
    symm
    unfold avg
    rw [card_bij' (fun y _ => splice T σ y) (fun w _ => splice T x w) h₁ h₂ h₃ h₄]
    congr 1
    exact sum_bij' _ _ h₁ h₂ h₃ h₄ (fun _ _ => rfl)
  have hW : ¬W.Nonempty := by
    rintro ⟨w,hw'⟩
    exact hS ⟨_,(hs _).mpr (by rw [restore _ hw' w]; exact hw')⟩
  simp [avg,not_nonempty_iff_eq_empty.mp hS,not_nonempty_iff_eq_empty.mp hW]

def residual (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ i ∉ T ∧ j ∉ T
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable [DecidableRel G.Adj]

instance residualDec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n)) :
    DecidableRel (residual G T).Adj := fun i j =>
  inferInstanceAs (Decidable (G.Adj i j ∧ i ∉ T ∧ j ∉ T))

def reduced (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n))
    (σ : Coloring n q) (r : Fin n) : Lists n q :=
  fun i => if i = r ∨ i ∈ T then univ else univ \ (G.neighborFinset i ∩ T).image σ

theorem deg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n)) (i : Fin n) :
    (residual G T).degree i + (G.neighborFinset i ∩ T).card ≤ G.degree i := by
  have sub : (residual G T).neighborFinset i ⊆ G.neighborFinset i \ T := by
    intro j hj
    have he := ((residual G T).mem_neighborFinset i j).mp hj
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset i j).mpr he.1,he.2.2⟩
  have h := card_le_card sub
  have h' := card_inter_add_card_sdiff (G.neighborFinset i) T
  rw [(residual G T).card_neighborFinset_eq_degree] at h
  rw [G.card_neighborFinset_eq_degree] at h'
  omega

theorem slack (hd : ∀ i, G.degree i ≤ D) (hq : D < q) (T : Finset (Fin n))
    (σ : Coloring n q) (r i : Fin n) :
    (residual G T).degree i + (q-D) ≤ (reduced G T σ r i).card := by
  have h := (deg G T i).trans (hd i)
  unfold reduced
  split
  · rw [card_fin]; omega
  apply le_trans _ (le_card_sdiff _ _)
  rw [card_fin]
  have h' := card_image_le (s := G.neighborFinset i ∩ T) (f := σ)
  omega

theorem reduced_mem {x : Coloring n q} :
    (∀ i ∈ (univ : Finset (Fin n)), x i ∈ reduced G T σ r i) ↔
      ∀ i, i ≠ r → i ∉ T → ∀ j ∈ T, G.Adj i j → x i ≠ σ j := by
  constructor
  · intro h i hir hi j hj adj he
    have hn := h i (mem_univ _)
    rw [reduced,ite_eq_right (not_or.mpr ⟨hir,hi⟩)] at hn
    exact (mem_sdiff.mp hn).2 (mem_image.mpr ⟨j,
      mem_inter.mpr ⟨(G.mem_neighborFinset i j).mpr adj,hj⟩,he.symm⟩)
  intro h i _
  unfold reduced
  split
  · exact mem_univ _
  rename_i hi
  obtain ⟨hir,hi⟩ := not_or.mp hi
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hx
  obtain ⟨j,hj,he⟩ := mem_image.mp hx
  exact h i hir hi j (mem_inter.mp hj).2
    ((G.mem_neighborFinset i j).mp (mem_inter.mp hj).1) he.symm

theorem pin_iff {x : Coloring n q} (hr : r ∉ T) (hd : DiffAt r σ τ) :
    x ∈ pinned (solutions (residual G T) (reduced G T σ r)) r (τ r) ↔
      splice T σ x ∈ world G (insert r T) τ := by
  rw [pinned, mem_filter,mem_solutions,LegalOn,reduced_mem,mem_world]
  have neq (i : Fin n) (hi : i ∉ insert r T) : i ≠ r ∧ i ∉ T := by simpa using hi
  have nt (i : Fin n) (hir : i ≠ r) (hi : i ∉ T) : i ∉ insert r T := by simp [hir,hi]
  constructor
  · rintro ⟨⟨listed,proper⟩,he⟩
    constructor
    · intro i hi
      rcases mem_insert.mp hi with h | h
      · subst i; simpa [splice,hr] using he
      rw [splice,ite_eq_left h]
      exact hd i (by rintro rfl; exact hr h)
    intro i j adj h
    by_cases hi : i ∈ T
    · obtain ⟨hjr,hj⟩ := neq j (h.resolve_left (fun hn => hn (mem_insert_of_mem hi)))
      rw [splice,ite_eq_left hi,splice,ite_eq_right hj]
      exact (listed _ hjr hj i hi adj.symm).symm
    by_cases hj : j ∈ T
    · obtain ⟨hir,hi⟩ := neq i (h.resolve_right (fun hn => hn (mem_insert_of_mem hj)))
      rw [splice,ite_eq_right hi,splice,ite_eq_left hj]
      exact listed _ hir hi _ hj adj
    rw [splice,ite_eq_right hi,splice,ite_eq_right hj]
    exact proper i (mem_univ _) j (mem_univ _) ⟨adj,hi,hj⟩
  rintro ⟨fixed,proper⟩
  refine ⟨⟨?_,?_⟩,by simpa [splice,hr] using fixed r (mem_insert_self _ _)⟩
  · intro i hir hi j hj adj
    simpa [splice,hi,hj] using proper _ _ adj (.inl (nt i hir hi))
  intro i _ j _ adj
  obtain ⟨adj,hi,hj⟩ := adj
  have h : i ∉ insert r T ∨ j ∉ insert r T := by
    by_cases hir : i = r
    · subst i
      exact .inr (nt j adj.ne' hj)
    exact .inl (nt i hir hi)
  simpa [splice,hi,hj] using proper _ _ adj h

theorem restore_pin (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hr : r ∉ T)
    (hd : DiffAt r σ τ) (f : Coloring n q → ℝ) :
    avg (pinned (solutions (residual G T) (reduced G T σ r)) r (τ r))
      (fun x => f (splice T σ x)) = avg (world G (insert r T) τ) f := by
  apply avg_restore T σ _ _ f (fun _ => pin_iff hr hd)
  intro x hx i hi
  exact ((mem_world.mp hx).1 i (mem_insert_of_mem hi)).trans
    (hd i (by rintro rfl; exact hr hi)).symm

theorem pair_of_list {C : ℝ} (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (h : ListBound D q C) : PairBound G q (2*C) := by
  intro P r hr σ τ diff f hf
  let T := P.erase r
  have ht : r ∉ T := notMem_erase _ _
  have hdeg (i) : (residual G T).degree i ≤ D :=
    (Nat.le_add_right _ _).trans ((deg G T i).trans (hd i))
  have hu : UnitTest (fun x => f (splice T σ x)) :=
    fun _ _ _ hx => hf _ _ _ (splice_diff _ _ hx)
  have heq : insert r T = P := insert_erase hr
  have one (x : Coloring n q) (hdx : DiffAt r σ x) :
      |avg (world G P x) f -
        avg (solutions (residual G T) (reduced G T σ r)) (fun y => f (splice T σ y))| ≤ C := by
    have hs := h (residual G T) (reduced G T σ r) hdeg (slack hd hq T σ r)
      r (x r) (by simp [reduced]) _ hu
    rw [restore_pin G ht hdx f, heq] at hs
    exact hs
  exact (abs_sub_le _ _ _).trans (by
    rw [abs_sub_comm (avg (solutions (residual G T) (reduced G T σ r))
      (fun y => f (splice T σ y))) _]
    linarith [one σ (fun _ _ => rfl),one τ diff])

/-- A uniform response bound on ordinary list instances implies a
size-independent stopping radius for all ordinary coloring inputs. -/
theorem uniform_of_list {C : ℝ} (hD : 0 < D) (hq : D < q) (hc : 0 < C)
    (h : ListBound D q C) :
    ∃ k : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hd : ∀ i, G.degree i ≤ D) {σ : Coloring n q}
      (legal : σ ∈ solutions G (Adaptive.full n q)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1),
      Adaptive.first G hd hq legal hε hε' ≤ k := by
  obtain ⟨k,hk⟩ := uniform_of_pair hD hq (by positivity : 0 < 2*C)
  exact ⟨k,fun G _ hd _ legal _ hε hε' => hk G hd legal hε hε' (pair_of_list hd hq h)⟩

end CountingColoring.Transport
