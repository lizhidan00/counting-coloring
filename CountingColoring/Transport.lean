module

public import CountingColoring.Adaptive

/-!
# Distant responses by summing conditional means

The first ℓ BFS layers are disjoint. Condition a distant test separately
on each of these layers, and sum the resulting functions. Its response
is ℓ times the original response, while a one-coordinate change affects
at most one term. Iterating gives exponential decay directly, without
appealing to a theorem on optimal couplings.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Transport
open Finset Balls Separation
variable {n q : ℕ} {G : SimpleGraph (Fin n)}
  {P : Finset (Fin n)} {σ τ : Coloring n q} {r : Fin n}

def avg {Ω : Type*} (s : Finset Ω) (f : Ω → ℝ) := (∑ x ∈ s, f x) / s.card

def DiffAt (i : Fin n) (x y : Coloring n q) : Prop := ∀ j, j ≠ i → x j = y j

/-- Unit oscillation at each coordinate on the entire ambient product. -/
def UnitTest (f : Coloring n q → ℝ) : Prop :=
  ∀ i x y, DiffAt i x y → |f x - f y| ≤ 1

/-- Ignore edges with two fixed endpoints. This convention permits
one-coordinate comparisons even between arbitrary prescribed tuples. -/
def world (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (σ : Coloring n q) :
    Finset (Coloring n q) := by
  classical
  exact univ.filter fun x =>
    (∀ i ∈ P, x i = σ i) ∧ ∀ i j, G.Adj i j → (i ∉ P ∨ j ∉ P) → x i ≠ x j

theorem mem_world {x : Coloring n q} : x ∈ world G P σ ↔
    (∀ i ∈ P, x i = σ i) ∧ ∀ i j, G.Adj i j → (i ∉ P ∨ j ∉ P) → x i ≠ x j := by
  classical
  simp [world]

theorem world_congr (G : SimpleGraph (Fin n)) (h : ∀ i ∈ P, σ i = τ i) :
    world G P σ = world G P τ := by
  ext x
  rw [mem_world, mem_world]
  exact and_congr (forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]) Iff.rfl

theorem world_restrict (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (σ : Coloring n q)
    (h : σ ∈ solutions G (Adaptive.full n q)) :
    world G P σ = solutions G (Pins.restrict (Adaptive.full n q) P σ) := by
  ext x
  rw [mem_world, Pins.mem_restrict, mem_solutions]
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨⟨by simp [Adaptive.full], ?_⟩,hx⟩
    intro i _ j _ hij
    by_cases hi : i ∈ P
    · by_cases hj : j ∈ P
      · rw [hx i hi, hx j hj]
        exact ((mem_solutions _ _).mp h).2 i (mem_univ _) j (mem_univ _) hij
      exact he _ _ hij (.inr hj)
    exact he _ _ hij (.inl hi)
  exact fun h => ⟨h.2,fun i j hij _ => h.1.2 i (mem_univ _) j (mem_univ _) hij⟩

/-- Conditioning a feasible world on a larger pin set. -/
theorem world_fiber (A : Finset (Fin n)) {x : Coloring n q} (hx : x ∈ world G P σ) :
    world G (P ∪ A) x = (world G P σ).filter (fun y => part A y = part A x) := by
  ext y
  rw [mem_world, mem_filter, mem_world]
  obtain ⟨hp,he⟩ := mem_world.mp hx
  constructor
  · rintro ⟨hy,hy'⟩
    refine ⟨⟨fun i hi => (hy _ (mem_union_left _ hi)).trans (hp i hi), ?_⟩,
      funext fun i => hy _ (mem_union_right _ i.property)⟩
    intro i j adj h
    by_cases hi : i ∈ P ∪ A
    · by_cases hj : j ∈ P ∪ A
      · rw [hy i hi,hy j hj]; exact he _ _ adj h
      exact hy' _ _ adj (.inr hj)
    exact hy' _ _ adj (.inl hi)
  rintro ⟨⟨hy,hy'⟩,ha⟩
  refine ⟨?_,fun i j adj h => hy' _ _ adj (h.imp
    (fun hn hi => hn (mem_union_left _ hi)) (fun hn hj => hn (mem_union_left _ hj)))⟩
  intro i hi
  rcases mem_union.mp hi with hp' | ha'
  · exact (hy i hp').trans (hp i hp').symm
  exact congrFun ha ⟨i,ha'⟩

theorem tower {Ω ι : Type*} [DecidableEq ι] [Fintype ι] (s : Finset Ω) (π : Ω → ι)
    (f g : Ω → ℝ)
    (hg : ∀ x ∈ s, g x = avg (s.filter (fun y => π y = π x)) f) :
    avg s g = avg s f := by
  unfold avg
  rw [← sum_fiberwise s π g, ← sum_fiberwise s π f]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  let t := s.filter (fun y => π y = i)
  have h : ∀ x ∈ t, g x = avg t f := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    rw [hg x hx, hx']
  change ∑ x ∈ t, g x = ∑ x ∈ t, f x
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  by_cases ht : t.Nonempty
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr ht).ne')
  simp [not_nonempty_iff_eq_empty.mp ht]

/-- Uniform response to changing a prescribed coordinate. -/
def PairBound (G : SimpleGraph (Fin n)) (q : ℕ) (C : ℝ) : Prop :=
  ∀ (P : Finset (Fin n)) (r : Fin n), r ∈ P → ∀ σ τ : Coloring n q,
  DiffAt r σ τ → ∀ f : Coloring n q → ℝ, UnitTest f →
    |avg (world G P σ) f - avg (world G P τ) f| ≤ C

variable [DecidableRel G.Adj]

/-- A test insensitive to every coordinate within radius R-1. -/
def Far (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R : ℕ) (r : Fin n)
    (f : Coloring n q → ℝ) : Prop :=
  ∀ i ∈ core G R r, ∀ x y, DiffAt i x y → f x = f y

theorem core_step {i j : Fin n} {R : ℕ} (h : i ∈ core G R r) (adj : G.Adj i j) :
    j ∈ core G (R+1) r := by
  rw [core_succ]
  by_cases hj : j ∈ core G R r
  · exact mem_union_left _ hj
  exact mem_union_right _ (separates G R r i h j hj adj)

/-- Triangle inequality for the BFS interiors. -/
theorem core_add {i : Fin n} {k : ℕ} (hi : i ∈ shell G k r) (R : ℕ) :
    core G R i ⊆ core G (k+R) r := by
  induction R with
  | zero => exact empty_subset _
  | succ R ih =>
    rw [core_succ]
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact core_mono G r (by omega : k+R ≤ k+(R+1)) (ih h)
    cases R with
    | zero =>
      have : j = i := mem_singleton.mp h
      subst j
      exact mem_union_right _ hi
    | succ R =>
      obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
      exact core_step (ih (mem_union_right _ hz)) ((G.mem_neighborFinset z j).mp hz')

theorem far_shell {k l R : ℕ} (hk : k ≤ l) (hl : l < R) {i : Fin n} (hi : i ∈ shell G k r)
    {f : Coloring n q → ℝ} (hf : Far G R r f) : Far G (R-l) i f :=
  fun j hj => hf j (core_mono G r (by omega : k + (R-l) ≤ R) (core_add hi _ hj))

omit [DecidableRel G.Adj] in
theorem inside_update {i : Fin n} (hi : i ∈ P) (nb : ∀ j, G.Adj i j → j ∈ P)
    (hd : DiffAt i σ τ) {x : Coloring n q} (hx : x ∈ world G P σ) :
    Function.update x i (τ i) ∈ world G P τ := by
  obtain ⟨hp,he⟩ := mem_world.mp hx
  apply mem_world.mpr
  constructor
  · intro j hj
    by_cases hij : j = i
    · subst j
      exact Function.update_self _ _ _
    rw [Function.update_of_ne hij, hp j hj, hd j hij]
  intro j k hjk h
  have hji : j ≠ i := by
    rintro rfl
    exact h.elim (· hi) (· (nb _ hjk))
  have hki : k ≠ i := by
    rintro rfl
    exact h.elim (· (nb _ hjk.symm)) (· hi)
  rw [Function.update_of_ne hji, Function.update_of_ne hki]
  exact he _ _ hjk h

omit [DecidableRel G.Adj] in
/-- Once all neighbors are pinned, a change of the central pin has no
effect on an observable insensitive to that coordinate. -/
theorem inside_eq {i : Fin n} (hi : i ∈ P) (nb : ∀ j, G.Adj i j → j ∈ P)
    (hd : DiffAt i σ τ) {f : Coloring n q → ℝ}
    (hf : ∀ x y, DiffAt i x y → f x = f y) :
    avg (world G P σ) f = avg (world G P τ) f := by
  have inv (a : Coloring n q) (c : Fin q) (x : Coloring n q) (hx : x ∈ world G P a) :
      Function.update (Function.update x i c) i (a i) = x := by
    rw [Function.update_idem, ← (mem_world.mp hx).1 i hi, Function.update_eq_self]
  have h := fun x hx => inside_update hi nb hd (x := x) hx
  have h' := fun x hx => inside_update hi nb (σ := τ) (τ := σ)
    (fun j hj => (hd j hj).symm) (x := x) hx
  unfold avg
  rw [card_bij' (fun x _ => Function.update x i (τ i)) (fun x _ => Function.update x i (σ i))
      h h' (inv σ (τ i)) (inv τ (σ i))]
  congr 1
  exact sum_bij' _ _ h h' (inv σ (τ i)) (inv τ (σ i)) (fun x _ =>
    hf _ _ fun j hj => (Function.update_of_ne hj _ _).symm)

/-- Conditional expectation given the existing pins and the first k+1
layers. The prescribed common pins are kept fixed even off the support. -/
def projection (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : Finset (Fin n))
    (σ : Coloring n q) (r : Fin n) (k : ℕ) (f : Coloring n q → ℝ) (x : Coloring n q) :=
  avg (world G (P ∪ core G (k+1) r) (splice (P.erase r) σ x)) f

theorem avg_projection (P : Finset (Fin n)) (hd : DiffAt r σ τ)
    (k : ℕ) (f : Coloring n q → ℝ) :
    avg (world G P τ) (projection G P σ r k f) = avg (world G P τ) f := by
  apply tower _ (part (core G (k+1) r))
  intro x hx
  have h : splice (P.erase r) σ x = x := by
    funext i
    unfold splice
    split
    · rename_i hi
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hi
      exact (hd i h₁).trans ((mem_world.mp hx).1 i h₂).symm
    rfl
  rw [projection, h, world_fiber _ hx]

theorem splice_diff (P : Finset (Fin n)) (σ : Coloring n q) {x y : Coloring n q}
    {i : Fin n} (hd : DiffAt i x y) : DiffAt i (splice P σ x) (splice P σ y) :=
  fun j hj => by simp [splice, hd j hj]

theorem off_shell {R k : ℕ} (hk : k < R) (P : Finset (Fin n)) (σ : Coloring n q)
    {f : Coloring n q → ℝ} (hf : Far G R r f)
    {i : Fin n} (hi : i ∉ shell G k r) {x y : Coloring n q} (hd : DiffAt i x y) :
    projection G P σ r k f x = projection G P σ r k f y := by
  unfold projection
  by_cases hu : i ∈ core G k r
  · have h : i ∈ P ∪ core G (k+1) r :=
      mem_union_right _ (core_mono G r (Nat.le_succ _) hu)
    exact inside_eq h (fun j adj => mem_union_right _ (core_step hu adj))
      (splice_diff _ _ hd) (hf i (core_mono G r hk.le hu))
  apply congrArg (fun s => avg s f)
  apply world_congr
  intro j hj
  by_cases hji : j = i
  · subst j
    rcases mem_union.mp hj with hp | hc
    · have hir : i ≠ r := by
        intro he
        subst i
        cases k with
        | zero => exact hi (mem_singleton_self r)
        | succ k => exact hu (core_mono G r (Nat.succ_le_succ (Nat.zero_le k))
            (mem_union_right _ (mem_singleton_self r)))
      simp [splice, mem_erase.mpr ⟨hir,hp⟩]
    exact False.elim ((mem_union.mp hc).elim hu hi)
  exact splice_diff _ _ hd j hji

theorem unique_layer {i : Fin n} {k m : ℕ}
    (hk : i ∈ shell G k r) (hm : i ∈ shell G m r) : k = m := by
  rcases lt_trichotomy k m with h | h | h
  · exact False.elim (fresh G _ _ _ hm (core_mono G r h (mem_union_right _ hk)))
  · exact h
  exact False.elim (fresh G _ _ _ hk (core_mono G r h (mem_union_right _ hm)))

/-- Sum over radii 1 through l. -/
def layerSum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : Finset (Fin n))
    (σ : Coloring n q) (r : Fin n) (l : ℕ) (f : Coloring n q → ℝ) (x : Coloring n q) :=
  ∑ k ∈ range l, projection G P σ r (k+1) f x

theorem avg_layerSum (P : Finset (Fin n)) (hd : DiffAt r σ τ)
    (l : ℕ) (f : Coloring n q → ℝ) :
    avg (world G P τ) (layerSum G P σ r l f) = l * avg (world G P τ) f := by
  calc
    _ = ∑ k ∈ range l, avg (world G P τ) (projection G P σ r (k+1) f) := by
      unfold avg layerSum
      rw [sum_comm, sum_div]
    _ = _ := by simp [avg_projection P hd, nsmul_eq_mul]

/-- At a single coordinate the oscillation is bounded by one summand.
We use the entire ambient product even for incompatible pins. -/
theorem layerSum_lip {R l : ℕ} (hl : l < R) (P : Finset (Fin n)) (σ : Coloring n q)
    {f : Coloring n q → ℝ} (hf : Far G R r f) {B : ℝ} (hb : 0 < B)
    (ih : ∀ (P : Finset (Fin n)) (i : Fin n), i ∈ P → ∀ x y : Coloring n q,
      DiffAt i x y → Far G (R-l) i f → |avg (world G P x) f - avg (world G P y) f| ≤ B) :
    UnitTest (fun x => layerSum G P σ r l f x / B) := by
  intro i x y hxy
  rw [← sub_div, abs_div, abs_of_pos hb, div_le_iff₀ hb, one_mul, layerSum, layerSum,
    ← sum_sub_distrib]
  by_cases h : ∃ k ∈ range l, i ∈ shell G (k+1) r
  · obtain ⟨k,hk,hi⟩ := h
    rw [sum_eq_single_of_mem k hk]
    · exact ih _ i (mem_union_right _ (mem_union_right _ hi)) _ _ (splice_diff _ _ hxy)
        (far_shell (Nat.succ_le_of_lt (mem_range.mp hk)) hl hi hf)
    intro m hm hmk
    have hmi : i ∉ shell G (m+1) r := fun h => hmk (Nat.succ.inj (unique_layer h hi))
    exact sub_eq_zero.mpr (off_shell (lt_of_le_of_lt (mem_range.mp hm) hl) P σ hf hmi hxy)
  rw [sum_eq_zero,abs_zero]
  · exact hb.le
  intro k hk
  exact sub_eq_zero.mpr (off_shell (lt_of_le_of_lt (mem_range.mp hk) hl) P σ hf
    (fun hi => h ⟨k,hk,hi⟩) hxy)

omit [DecidableRel G.Adj] in
theorem avg_div {Ω : Type*} (s : Finset Ω) (f : Ω → ℝ) (a : ℝ) :
    avg s (fun x => f x / a) = avg s f / a := by
  rw [avg,avg,← sum_div, div_right_comm]

/-- Exponential decay of any unit test supported beyond the interior. -/
theorem decay {C : ℝ} (hc : 0 < C) (h : PairBound G q C)
    {l : ℕ} (hl : 2*C ≤ l) (R : ℕ) (hr : 1 ≤ R) (P : Finset (Fin n)) (r : Fin n)
    (hp : r ∈ P) (σ τ : Coloring n q) (hd : DiffAt r σ τ) (f : Coloring n q → ℝ)
    (ht : UnitTest f) (hf : Far G R r f) :
    |avg (world G P σ) f - avg (world G P τ) f| ≤ C / 2 ^ ((R-1)/l) := by
  have hl' : 0 < l := by exact_mod_cast (show (0:ℝ) < l by linarith)
  induction R using Nat.strong_induction_on generalizing P r σ τ with
  | ind R ih =>
    rcases le_or_gt R l with hR | hR
    · rw [Nat.div_eq_of_lt (show R-1 < l by omega),pow_zero,div_one]
      exact h P r hp σ τ hd f ht
    let B := C / 2 ^ ((R-l-1)/l)
    have hb : 0 < B := by unfold B; positivity
    have lip := layerSum_lip hR P σ hf hb
      (fun T i hi x y hxy hf' => ih (R-l) (by omega) (by omega) T i hi x y hxy hf')
    have hs := h P r hp σ τ hd _ lip
    have self : DiffAt r σ σ := fun _ _ => rfl
    rw [avg_div,avg_div,avg_layerSum P self,avg_layerSum P hd,
      ← sub_div, ← mul_sub, abs_div, abs_of_pos hb, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ hb] at hs
    have eq : (R-1)/l = (R-l-1)/l+1 := by
      rw [← Nat.add_div_right _ hl', show R-l-1+l = R-1 by omega]
    rw [eq, pow_succ, ← div_div]
    change _ ≤ B/2
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < l by positivity)).mp
    exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hl hb.le])

end CountingColoring.Transport
