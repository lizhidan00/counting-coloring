module

public import CountingColoring.CavityBootstrap
public import CountingColoring.CavityResidual
public import CountingColoring.Moments

/-!
# Response bounds imply bounded martingale differences on every cavity

Drop all list and edge constraints internal to a set of fixed sites.
The resulting conditional mean is defined on the full ambient product,
so a single-coordinate bound is available even between incompatible
boundary assignments.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Separation
variable {n q D m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i : Fin n} {C : ℝ}
    {g : Coloring n q → ℝ} {P T : Sites n} {x y : Coloring n q}

def listWorld (G : SimpleGraph (Fin n)) (L : Lists n q) (P : Sites n) (x : Coloring n q) :=
  (world G P x).filter (fun z => ∀ j ∉ P, z j ∈ L j)

def masked (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Lists n q) (T : Sites n) (x : Coloring n q) (i : Fin n) : Lists n q :=
  fun j => if j = i ∨ j ∈ T then univ else L j \ (G.neighborFinset j ∩ T).image x

theorem masked_slack (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (T : Sites n)
    (x : Coloring n q) (i j : Fin n) :
    (residual G T).degree j + (q-D) ≤ (masked G L T x i j).card := by
  have h := deg G T j
  unfold masked
  split
  · rw [card_fin]; have := hd j; omega
  apply le_trans _ (le_card_sdiff _ _)
  have h' := card_image_le (s := G.neighborFinset j ∩ T) (f := x)
  have := hs j
  omega

theorem masked_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Lists n q) (T : Sites n) (x : Coloring n q) (i : Fin n) (z : Coloring n q) :
    z ∈ solutions (residual G T) (masked G L T x i) ↔
      z ∈ solutions (residual G T) (reduced G T x i) ∧ ∀ j ∉ insert i T, z j ∈ L j := by
  rw [mem_solutions,mem_solutions]
  constructor
  · rintro ⟨hl,hp⟩
    refine ⟨⟨?_,hp⟩,?_⟩
    · intro j hj
      have h := hl j hj
      unfold reduced
      unfold masked at h
      split
      · exact mem_univ _
      rename_i hh
      rw [ite_eq_right hh] at h
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
    intro j hj
    have h := hl j (mem_univ _)
    rw [masked,ite_eq_right (fun h => hj (mem_insert.mpr h))] at h
    exact (mem_sdiff.mp h).1
  rintro ⟨⟨hl,hp⟩,hL⟩
  refine ⟨?_,hp⟩
  intro j hj
  unfold masked
  split
  · exact mem_univ _
  rename_i hh
  have h := hl j hj
  rw [reduced,ite_eq_right hh] at h
  exact mem_sdiff.mpr ⟨hL j (fun h => hh (mem_insert.mp h)),(mem_sdiff.mp h).2⟩

theorem restore_masked (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Lists n q) (hi : i ∉ T) (hxy : DiffAt i x y) (f : Coloring n q → ℝ) :
    avg (pinned (solutions (residual G T) (masked G L T x i)) i (y i))
      (fun z => f (splice T x z)) = avg (listWorld G L (insert i T) y) f := by
  apply avg_restore T x
  · intro z
    rw [pinned,mem_filter,masked_eq,listWorld,mem_filter,← pin_iff hi hxy,pinned,mem_filter]
    have he (j) (hj : j ∉ insert i T) : splice T x z j = z j :=
      ite_eq_right (fun h => hj (mem_insert_of_mem h))
    refine ⟨fun h => ⟨⟨h.1.1,h.2⟩,fun j hj => by rw [he j hj]; exact h.1.2 _ hj⟩,?_⟩
    exact fun h => ⟨⟨h.1.1,fun j hj => by rw [← he j hj]; exact h.2 _ hj⟩,h.1.2⟩
  intro z hz j hj
  exact ((mem_world.mp (mem_filter.mp hz).1).1 _ (mem_insert_of_mem hj)).trans
    (hxy j (by rintro rfl; exact hi hj)).symm

theorem residual_deg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Sites n) (i : Fin n) :
    (residual G T).degree i ≤ G.degree i := (Nat.le_add_right _ _).trans (deg G T i)

theorem size_residual (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Sites n) :
    size (residual G T) ≤ size G := sum_le_sum fun i _ => residual_deg G T i

/-- The projection is 2C-Lipschitz on the whole product. -/
theorem Below.project (h : Below D q C m) (hm : size G < m) (hc : 0 ≤ C)
    (hd : ∀ j, G.degree j ≤ D) (hq : D < q)
    (hs : ∀ j, G.degree j + (q-D) ≤ (L j).card)
    (P : Sites n) (hg : UnitTest g) (hxy : DiffAt i x y) :
    |avg (listWorld G L P x) g - avg (listWorld G L P y) g| ≤ 2*C := by
  by_cases hi : i ∈ P
  · let T := P.erase i
    have ht : i ∉ T := notMem_erase _ _
    have hu : UnitTest (fun z => g (splice T x z)) :=
      fun _ _ _ hz => hg _ _ _ (splice_diff _ _ hz)
    have heq : insert i T = P := insert_erase hi
    let w := avg (solutions (residual G T) (masked G L T x i)) (fun z => g (splice T x z))
    have diff (z : Coloring n q) (hxz : DiffAt i x z) :
        |avg (listWorld G L P z) g - w| ≤ C := by
      have hb := h (residual G T) ((size_residual _ _).trans_lt hm) (masked G L T x i)
        (fun j => (residual_deg G T j).trans (hd _)) (masked_slack hd hq hs _ _ _)
        i (z i) (by simp [masked]) _ hu
      rw [restore_masked G L ht hxz g,heq] at hb
      exact hb
    exact (abs_sub_le _ w _).trans (by
      rw [abs_sub_comm w _]
      linarith [diff x (fun _ _ => rfl),diff y hxy])
  have he := world_congr G (P := P)
    (fun j hj => hxy j (by rintro rfl; exact hi hj))
  rw [listWorld,listWorld,he,sub_self,abs_zero]
  positivity

omit [DecidableRel G.Adj] in
theorem listWorld_eq (P : Sites n) (hx : x ∈ solutions G L) :
    listWorld G L P x = Moments.fiber (solutions G L) P x := by
  rw [listWorld,world_restrict G P x]
  · ext z
    rw [mem_filter,Pins.mem_restrict,Moments.mem_fiber]
    constructor
    · rintro ⟨⟨hz,he⟩,hL⟩
      refine ⟨(mem_solutions G L).mpr ⟨?_,((mem_solutions _ _).mp hz).2⟩,he⟩
      intro j _
      by_cases hj : j ∈ P
      · rw [he j hj]; exact ((mem_solutions _ _).mp hx).1 _ (mem_univ _)
      exact hL _ hj
    rintro ⟨hz,he⟩
    obtain ⟨hl,hp⟩ := (mem_solutions _ _).mp hz
    exact ⟨⟨(mem_solutions _ _).mpr ⟨by simp [Adaptive.full],hp⟩,he⟩,fun j _ => hl _ (mem_univ _)⟩
  exact (mem_solutions _ _).mpr ⟨by simp [Adaptive.full],((mem_solutions _ _).mp hx).2⟩

open Moments

omit [DecidableRel G.Adj] in
theorem fiber_insert (s : Finset (Coloring n q)) (P : Sites n) (i : Fin n)
    (x y : Coloring n q) (h : y ∈ fiber s P x) :
    fiber s (insert i P) y = pinned (fiber s P x) i (y i) := by
  obtain ⟨_,he⟩ := (mem_fiber _ _).mp h
  ext z
  rw [mem_fiber,pinned,mem_filter,mem_fiber]
  constructor
  · exact fun h => ⟨⟨h.1,fun j hj => (h.2 _ (mem_insert_of_mem hj)).trans (he _ hj)⟩,
      h.2 i (mem_insert_self _ _)⟩
  rintro ⟨⟨hz,hp⟩,hv⟩
  refine ⟨hz,?_⟩
  intro j hj
  rcases mem_insert.mp hj with heq|hj
  · subst j; exact hv
  exact (hp _ hj).trans (he _ hj).symm

theorem Below.bounded (h : Below D q C m) (hm : size G < m) (hc : 0 ≤ C)
    (hd : ∀ j, G.degree j ≤ D) (hq : D < q)
    (hs : ∀ j, G.degree j + (q-D) ≤ (L j).card) (hg : UnitTest g) :
    Bounded (solutions G L) g (2*C) := by
  intro P i x hx
  let F := fiber (solutions G L) P x
  let S := insert i P
  let A := avg (listWorld G L S x) g
  have he : A = conditional (solutions G L) g S x := by
    rw [conditional,← listWorld_eq _ hx]
  have hav := pin_average F i g
  have hn : F.Nonempty := fiber_ne _ _ hx
  change |conditional (solutions G L) g S x - avg F g| ≤ _
  rw [← he,← hav,← avg_const hn A]
  apply avg_difference _ _ _ (by positivity)
  intro y hy
  have hdif : DiffAt i x (Function.update x i (y i)) :=
    fun j hj => (Function.update_of_ne hj _ _).symm
  have hc' : listWorld G L S (Function.update x i (y i)) = listWorld G L S y := by
    unfold listWorld
    congr 1
    apply world_congr
    intro j hj
    by_cases hji : j = i
    · subst j; exact Function.update_self _ _ _
    exact (Function.update_of_ne hji _ _).trans (((mem_fiber _ _).mp hy).2 j
      ((mem_insert.mp hj).resolve_left hji)).symm
  have hb := h.project hm hc hd hq hs S hg hdif
  rw [hc',listWorld_eq _ ((mem_fiber _ _).mp hy).1] at hb
  unfold S at hb
  rw [fiber_insert _ _ _ x y hy] at hb
  exact hb

theorem moments_restrict {s : Finset (Coloring n q)} (h : Bounded s g C)
    (P : Sites n) (x : Coloring n q) : Bounded (fiber s P x) g C := by
  intro A i y hy
  obtain ⟨hy,he⟩ := (mem_fiber _ _).mp hy
  have eq (T : Sites n) : fiber (fiber s P x) T y = fiber s (T ∪ P) y := by
    ext z
    rw [mem_fiber,mem_fiber,mem_fiber]
    constructor
    · rintro ⟨⟨hz,hp⟩,ht⟩
      refine ⟨hz,?_⟩
      intro j hj
      rcases mem_union.mp hj with h' | h'
      · exact ht _ h'
      exact (hp _ h').trans (he _ h').symm
    exact fun h => ⟨⟨h.1,fun j hj => (h.2 _ (mem_union_right _ hj)).trans (he _ hj)⟩,
      fun _ hj => h.2 _ (mem_union_left _ hj)⟩
  rw [conditional,conditional,eq,eq,insert_union]
  exact h _ i y hy

omit [DecidableRel G.Adj] in
theorem states_as_fiber (G : SimpleGraph (Fin n)) (L : Lists n q) (c : Fin q) (U B : Sites n) :
    Color.states G L c U B =
      fiber (solutions (residual G Uᶜ) (restricted L c U B)) Uᶜ (fun _ => c) := by
  ext x
  rw [Color.mem_states,mem_fiber,mem_residual]
  simp only [mem_compl]
  tauto

theorem Reach.bounded (h : Reach G L c U B) (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hc : 0 ≤ C)
    (hb : Below D q C (size G+1)) (hg : UnitTest g) :
    Bounded (Color.states G L c U B) g (2*C) := by
  rw [states_as_fiber]
  exact moments_restrict (hb.bounded
    (Nat.lt_succ_of_le (size_residual G Uᶜ)) hc
    (fun i => (residual_deg G Uᶜ i).trans (hd i)) hq (h.slack hd hq hs) hg) _ _

theorem Reach.moments (h : Reach G L c U B) (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hc : 0 ≤ C)
    (hb : Below D q C (size G+1)) (hg : UnitTest g) (P : Sites n) :
    let S := Color.states G L c U B
    avg S (fun x => centered S g P x ^ 2) ≤ P.card * (2*C)^2 ∧
    avg S (fun x => centered S g P x ^ 4) ≤ 4 * (P.card : ℝ)^2 * (2*C)^4 := by
  have slack (i) : (residual G Uᶜ).degree i < (restricted L c U B i).card := by
    have := h.slack hd hq hs i; omega
  obtain ⟨z,hz⟩ := solutions_nonempty _ _ slack
  exact projection_moments ⟨_, (anchor_iff z).mp hz⟩ (h.bounded hd hq hs hc hb hg) P

end CountingColoring.Cavity
