module

public import CountingColoring.Colorings
public import CountingColoring.Sphere
public import CountingColoring.Recursion

/-!
# Finite separator semantics for list colorings

A separator S contains the outside endpoint of every edge leaving the
interior U. On each fiber, the map to the interior and exterior projections
of solutions is bijective by splicing. The resulting counts give the
joint law, the tilted law after pinning the root and a concrete Node.
This construction specifies the semantics. The image of all solutions
is used to define the states, not as an efficient enumeration procedure.
-/

@[expose] public section

namespace CountingColoring.Separation

open Finset

noncomputable section
variable {n q : ℕ}

/-- Restriction of a total coloring to a region. -/
def part (U : Finset (Fin n)) (x : Coloring n q) : U → Fin q := fun i => x i

def splice (U : Finset (Fin n)) (x y : Coloring n q) : Coloring n q :=
  fun i => if i ∈ U then x i else y i

/-- A may have an extra interior constraint, for instance a prescribed
root color. The exterior factor is always computed from B. -/
theorem count_split (U : Finset (Fin n)) (A B : Finset (Coloring n q))
    (hsub : A ⊆ B) (h : ∀ x ∈ A, ∀ y ∈ B, splice U x y ∈ A) :
    A.card = (A.image (part U)).card * (B.image (part Uᶜ)).card := by
  let split := fun x : Coloring n q => (part U x, part Uᶜ x)
  have hinj : Function.Injective split := by
    intro x y hxy
    funext i
    by_cases hi : i ∈ U
    · exact congrFun (congrArg Prod.fst hxy) ⟨i, hi⟩
    exact congrFun (congrArg Prod.snd hxy) ⟨i, mem_compl.mpr hi⟩
  rw [← card_image_of_injective A hinj, ← card_product]
  congr 1
  ext z
  rw [mem_product]
  constructor
  · rintro hmem
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hmem
    exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ (hsub hx)⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨x, hx, hxx⟩ := mem_image.mp h₁
  obtain ⟨y, hy, hyy⟩ := mem_image.mp h₂
  refine mem_image.mpr ⟨_, h x hx y hy, Prod.ext ?_ ?_⟩
  · rw [← hxx]
    funext i
    exact ite_eq_left i.property
  rw [← hyy]
  funext i
  exact ite_eq_right (mem_compl.mp i.property)

variable (G : SimpleGraph (Fin n)) (L : Lists n q)
variable (U S : Finset (Fin n))

/-- Every neighbor across the interior cut belongs to the separator. -/
def Separates : Prop := ∀ i ∈ U, ∀ j ∉ U, G.Adj i j → j ∈ S

def fiber (ξ : S → Fin q) := (solutions G L).filter fun x => part S x = ξ

def pinned (T : Finset (Coloring n q)) (r : Fin n) (a : Fin q) :=
  T.filter fun x => x r = a

/-- Splicing two solutions with the same separator assignment preserves
list legality and all edge constraints. -/
theorem splice_mem (hsep : Separates G U S) (ξ : S → Fin q)
    {x y : Coloring n q} (hx : x ∈ fiber G L S ξ) (hy : y ∈ fiber G L S ξ) :
    splice U x y ∈ fiber G L S ξ := by
  obtain ⟨hx', hxs⟩ := mem_filter.mp hx
  obtain ⟨hy', hys⟩ := mem_filter.mp hy
  obtain ⟨xl, xp⟩ := (mem_solutions G L).mp hx'
  obtain ⟨yl, yp⟩ := (mem_solutions G L).mp hy'
  have eq (j : Fin n) (hj : j ∈ S) : x j = y j :=
    congrFun (hxs.trans hys.symm) ⟨j,hj⟩
  refine mem_filter.mpr ⟨(mem_solutions G L).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    unfold splice
    split
    · exact xl i hi
    exact yl i hi
  · intro i hi j hj hij
    by_cases hu : i ∈ U <;> by_cases hv : j ∈ U
    · simpa [splice, hu, hv] using xp i hi j hj hij
    · simpa [splice, hu, hv, eq j (hsep i hu j hv hij)] using xp i hi j hj hij
    · simpa [splice, hu, hv, eq i (hsep j hv i hu hij.symm)] using xp i hi j hj hij
    simpa [splice, hu, hv] using yp i hi j hj hij
  rw [← hys]
  funext i
  simp [part, splice, eq i i.property]

/-- Interior and exterior multiplicities of an assignment. -/
def inside (ξ : S → Fin q) : ℝ := ((fiber G L S ξ).image (part U)).card
def outside (ξ : S → Fin q) : ℝ := ((fiber G L S ξ).image (part Uᶜ)).card
def rooted (r : Fin n) (a : Fin q) (ξ : S → Fin q) : ℝ :=
  ((pinned (fiber G L S ξ) r a).image (part U)).card

theorem factor (hsep : Separates G U S) (ξ : S → Fin q) :
    outside G L U S ξ * inside G L U S ξ = ((fiber G L S ξ).card : ℝ) := by
  have h := count_split U (fiber G L S ξ) (fiber G L S ξ) (by rfl)
    (fun _ hx _ hy => splice_mem G L U S hsep ξ hx hy)
  rw [h, Nat.cast_mul, mul_comm]
  rfl

theorem factor_root (hsep : Separates G U S) {r : Fin n} (hr : r ∈ U)
    (a : Fin q) (ξ : S → Fin q) :
    outside G L U S ξ * rooted G L U S r a ξ =
      ((pinned (fiber G L S ξ) r a).card : ℝ) := by
  have h := count_split U (pinned (fiber G L S ξ) r a) (fiber G L S ξ)
    (filter_subset _ _) (by
      intro x hx y hy
      obtain ⟨hx, hxr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨splice_mem G L U S hsep ξ hx hy, by simp [splice, hr, hxr]⟩)
  rw [h, Nat.cast_mul, mul_comm]
  rfl

/-- The feasible separator states. -/
def states := (solutions G L).image (part S)

/-- Completions compatible with a set of states, e.g. a partial prefix. -/
def selected (T : Finset (S → Fin q)) :=
  (solutions G L).filter fun x => part S x ∈ T

theorem selected_states : selected G L S (states G L S) = solutions G L := by
  exact filter_true_of_mem (fun x hx => mem_image_of_mem _ hx)

theorem inside_pos {ξ : S → Fin q} (hξ : ξ ∈ states G L S) : 0 < inside G L U S ξ := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hξ
  exact Nat.cast_pos.mpr (card_pos.mpr
    ⟨_, mem_image_of_mem _ (show x ∈ fiber G L S (part S x) from mem_filter.mpr ⟨hx,rfl⟩)⟩)

/-- The mass of a prefix is its exact number of list-coloring extensions. -/
theorem mass_count (hsep : Separates G U S) (T : Finset (S → Fin q)) :
    Sphere.mass T (outside G L U S * inside G L U S) = ((selected G L S T).card : ℝ) := by
  unfold Sphere.mass selected
  simp_rw [Pi.mul_apply, factor G L U S hsep, ← Nat.cast_sum]
  exact congrArg Nat.cast (sum_card_fiberwise_eq_card_filter (solutions G L) T (part S))

theorem rooted_count (hsep : Separates G U S) {r : Fin n} (hr : r ∈ U)
    (a : Fin q) (T : Finset (S → Fin q)) :
    Sphere.mass T (outside G L U S * rooted G L U S r a) =
      ((pinned (selected G L S T) r a).card : ℝ) := by
  unfold Sphere.mass
  simp_rw [Pi.mul_apply, factor_root G L U S hsep hr a, ← Nat.cast_sum]
  have h := sum_card_fiberwise_eq_card_filter (pinned (solutions G L) r a) T (part S)
  simp only [pinned, fiber, selected, filter_filter, and_comm] at h ⊢
  exact congrArg Nat.cast h

/-- Equation (2.5) with actual coloring counts. It also holds after restricting
to any nonempty prefix, and uses Lean's zero quotient on impossible prefixes. -/
theorem mean_eq_count (hsep : Separates G U S) {r : Fin n} (hr : r ∈ U)
    (a : Fin q) {T : Finset (S → Fin q)} (hT : T ⊆ states G L S) :
    Sphere.mean T (outside G L U S * inside G L U S)
      (rooted G L U S r a / inside G L U S) =
      ((pinned (selected G L S T) r a).card : ℝ) / (selected G L S T).card := by
  rw [Sphere.objective _ _ _ _ (fun _ hx => inside_pos G L U S (hT hx)),
    mass_count G L U S hsep, rooted_count G L U S hsep hr]

/-- Root marginal, before any reveals. -/
theorem sphere_objective (hsep : Separates G U S) {r : Fin n} (hr : r ∈ U) (a : Fin q) :
    Sphere.mean (states G L S) (outside G L U S * inside G L U S)
      (rooted G L U S r a / inside G L U S) =
      ((pinned (solutions G L) r a).card : ℝ) / (solutions G L).card := by
  rw [mean_eq_count G L U S hsep hr a (by rfl), selected_states]

/-- The conditional law used in an LFP row is the actual count ratio with
one additional pin, keeping the interior root free. -/
theorem child_marginal (hsep : Separates G U S) (T : Finset (S → Fin q))
    (i : S) (c : Fin q) :
    Sphere.marginal T (fun ξ j => ξ j) (outside G L U S * inside G L U S) i c =
      ((pinned (selected G L S T) i c).card : ℝ) / (selected G L S T).card := by
  rw [Sphere.marginal, mass_count G L U S hsep, mass_count G L U S hsep]
  simp [selected, Sphere.cell, pinned, filter_filter, part]

theorem rooted_pos [DecidableRel G.Adj] (slack : ∀ i, G.degree i < (L i).card)
    {r : Fin n} {a : Fin q} (ha : a ∈ L r) (hout : r ∉ S)
    (hfar : ∀ i ∈ S, ¬G.Adj r i) {ξ : S → Fin q} (hξ : ξ ∈ states G L S) :
    0 < rooted G L U S r a ξ := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hξ
  obtain ⟨listed, proper⟩ := (mem_solutions G L).mp hx
  let y := Function.update x r a
  have hy (i : Fin n) (hi : i ∈ S) : y i = x i :=
    Function.update_of_ne (by rintro rfl; exact hout hi) _ _
  have hlegal : LegalOn G L (insert r S) y := by
    constructor
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [y] using ha
      rw [hy i hi]
      exact listed i (mem_univ _)
    intro i hi j hj adj
    rcases mem_insert.mp hi with rfl | his
    · rcases mem_insert.mp hj with rfl | hjs
      · exact False.elim (adj.ne rfl)
      exact False.elim (hfar _ hjs adj)
    rcases mem_insert.mp hj with rfl | hjs
    · exact False.elim (hfar _ his adj.symm)
    rw [hy i his, hy j hjs]
    exact proper _ (mem_univ _) _ (mem_univ _) adj
  obtain ⟨z, hz, hzy⟩ := extend_pins G L slack _ y hlegal
  have hmem : z ∈ fiber G L S (part S x) := mem_filter.mpr
    ⟨(mem_solutions G L).mpr hz, funext fun i =>
      (hzy i (mem_insert_of_mem i.property)).trans (hy i i.property)⟩
  have hpin : z ∈ pinned (fiber G L S (part S x)) r a :=
    mem_filter.mpr ⟨hmem, by rw [hzy r (mem_insert_self _ _), show y r = a from
      Function.update_self _ _ _]⟩
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_image_of_mem _ hpin⟩)

/-- A feasible root color remains feasible after any sphere assignment
that extends with the previous pins. Only the original lists need slack.
The updated partial coloring keeps the pins on P, even when P meets S. -/
theorem rooted_pos_of_pins [DecidableRel G.Adj] (L' : Lists n q)
    (P : Finset (Fin n)) (σ : Coloring n q)
    (hL : ∀ i, L' i = if i ∈ P then {σ i} ∩ L i else L i)
    (slack : ∀ i, G.degree i < (L i).card)
    {r : Fin n} {a : Fin q} (ha : ∃ x ∈ solutions G L', x r = a)
    (hout : r ∉ S) (hfar : ∀ i ∈ S, ¬G.Adj r i) :
    ∀ ξ ∈ states G L' S, 0 < rooted G L' U S r a ξ := by
  intro ξ hξ
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hξ
  obtain ⟨y, hy, hay⟩ := ha
  obtain ⟨xl, xp⟩ := (mem_solutions G L').mp hx
  obtain ⟨yl, yp⟩ := (mem_solutions G L').mp hy
  have sub (i : Fin n) : L' i ⊆ L i := by
    rw [hL]
    split
    · exact inter_subset_right
    exact Subset.rfl
  have pin (i : Fin n) (hi : i ∈ P) : x i = y i := by
    have h₁ := xl i (mem_univ _)
    have h₂ := yl i (mem_univ _)
    rw [hL, ite_eq_left hi] at h₁ h₂
    exact (mem_singleton.mp (mem_inter.mp h₁).1).trans
      (mem_singleton.mp (mem_inter.mp h₂).1).symm
  let v := Function.update x r a
  have vr : v r = a := Function.update_self _ _ _
  have eq (i : Fin n) (hi : i ≠ r) : v i = x i := Function.update_of_ne hi _ _
  have vp (i : Fin n) (hi : i ∈ P) : v i = y i := by
    by_cases hir : i = r
    · subst i
      exact vr.trans hay.symm
    exact (eq i hir).trans (pin i hi)
  have proper (j : Fin n) (hj : j ∈ S ∪ P) (adj : G.Adj r j) : v r ≠ v j := by
    rcases mem_union.mp hj with hsj | hpj
    · exact False.elim (hfar _ hsj adj)
    rw [vr, ← hay, vp j hpj]
    exact yp _ (mem_univ _) _ (mem_univ _) adj
  have hlegal : LegalOn G L (insert r (S ∪ P)) v := by
    constructor
    · intro i _
      apply sub
      by_cases hir : i = r
      · subst i
        rw [vr, ← hay]
        exact yl r (mem_univ _)
      rw [eq i hir]
      exact xl _ (mem_univ _)
    intro i hi j hj adj
    by_cases hir : i = r
    · subst i
      exact proper _ ((mem_insert.mp hj).resolve_left adj.ne') adj
    by_cases hjr : j = r
    · subst j
      exact (proper _ ((mem_insert.mp hi).resolve_left adj.ne) adj.symm).symm
    rw [eq i hir, eq j hjr]
    exact xp _ (mem_univ _) _ (mem_univ _) adj
  obtain ⟨z, ⟨zl, zp⟩, hzv⟩ := extend_pins G L slack _ v hlegal
  have hz : z ∈ solutions G L' := by
    apply (mem_solutions G L').mpr
    refine ⟨?_, zp⟩
    intro i hi
    by_cases hip : i ∈ P
    · rw [hzv i (mem_insert_of_mem (mem_union_right S hip)), vp i hip]
      exact yl i hi
    rw [hL, ite_eq_right hip]
    exact zl i hi
  have hmem : z ∈ fiber G L' S (part S x) := by
    refine mem_filter.mpr ⟨hz, funext fun i => ?_⟩
    exact (hzv i (mem_insert_of_mem (mem_union_left P i.property))).trans
      (eq i (fun h => hout (h ▸ i.property)))
  have hpin : z ∈ pinned (fiber G L' S (part S x)) r a :=
    mem_filter.mpr ⟨hmem, (hzv r (mem_insert_self _ _)).trans vr⟩
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_image_of_mem _ hpin⟩)

/-- Extend the positive weight and test functions by one outside the
listed states. All sums in the program use listed states only. -/
def extend (T : Finset (S → Fin q)) (w : (S → Fin q) → ℝ) (ξ : S → Fin q) : ℝ :=
  if ξ ∈ T then w ξ else 1

/-- A concrete sphere node on a list instance. Earlier pins can already
be absorbed into the lists. The LP intervals remain free inputs. -/
def node (live : (solutions G L).Nonempty) (hsep : Separates G U S)
    {r : Fin n} {a : Fin q} (hpos : ∀ ξ ∈ states G L S, 0 < rooted G L U S r a ξ)
    (l u : Finset (S → Fin q) → Finset S → S → Fin q → ℝ) : Node where
  Ω := S → Fin q
  I := S
  C := Fin q
  states := states G L S
  sites := univ
  coord := fun ξ i => ξ i
  w := extend S (states G L S) (outside G L U S * inside G L U S)
  f := extend S (states G L S) (rooted G L U S r a / inside G L U S)
  live := live.image _
  sep := fun _ _ _ _ h => funext fun i => h i (mem_univ _)
  hw := by
    intro ξ
    unfold extend
    split
    · rw [Pi.mul_apply, factor G L U S hsep ξ]
      rename_i h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩)
    exact one_pos
  hf := by
    intro ξ
    unfold extend
    split
    · rename_i hξ
      exact div_pos (hpos ξ hξ) (inside_pos G L U S hξ)
    exact one_pos
  cap := by
    intro ξ
    unfold extend
    split
    · rename_i hξ
      apply (div_le_one (inside_pos G L U S hξ)).mpr
      exact Nat.cast_le.mpr (card_le_card (image_mono _ (filter_subset _ _)))
    exact le_rfl
  l := l
  u := u

/-- Unpinned special case, or a residual instance whose lists still satisfy slack. -/
def unpinnedNode [DecidableRel G.Adj] (slack : ∀ i, G.degree i < (L i).card)
    (hsep : Separates G U S) {r : Fin n} {a : Fin q} (ha : a ∈ L r) (hout : r ∉ S)
    (hfar : ∀ i ∈ S, ¬G.Adj r i) (l u : Finset (S → Fin q) → Finset S → S → Fin q → ℝ) :
    Node :=
  node G L U S (solutions_nonempty G L slack) hsep
    (fun _ hξ => rooted_pos G L U S slack ha hout hfar hξ) l u

variable (live : (solutions G L).Nonempty) (hsep : Separates G U S)
    {r : Fin n} {a : Fin q} (hpos : ∀ ξ ∈ states G L S, 0 < rooted G L U S r a ξ)
    (l u : Finset (S → Fin q) → Finset S → S → Fin q → ℝ)

local notation "P" => node G L U S live hsep hpos l u

/-- Every sequence of reveals restricts the original state space. -/
theorem prefix_subset {T : Finset (S → Fin q)} {J : Finset S}
    (hp : Sphere.Prefix (fun ξ i => ξ i) (states G L S) univ T J) :
    T ⊆ states G L S := by
  induction hp with
  | root => exact Subset.rfl
  | pin _ _ _ ih => exact Subset.trans (filter_subset _ _) ih

theorem node_mass {T : Finset (S → Fin q)} (hT : T ⊆ states G L S) :
    Sphere.mass T (P).w = ((selected G L S T).card : ℝ) := by
  rw [← mass_count G L U S hsep]
  apply sum_congr rfl
  intro ξ hξ
  exact ite_eq_left (hT hξ)

theorem node_tilt {T : Finset (S → Fin q)} (hr : r ∈ U) (hT : T ⊆ states G L S) :
    Sphere.mass T ((P).w * (P).f) = ((pinned (selected G L S T) r a).card : ℝ) := by
  rw [← rooted_count G L U S hsep hr]
  apply sum_congr rfl
  intro ξ hξ
  change extend S _ _ ξ * extend S _ _ ξ = _
  simp only [extend, ite_eq_left (hT hξ), Pi.mul_apply, Pi.div_apply,
    mul_assoc, mul_div_cancel₀ _ (inside_pos G L U S (hT hξ)).ne']

theorem node_prob (hr : r ∈ U) :
    (P).prob = ((pinned (solutions G L) r a).card : ℝ) / (solutions G L).card := by
  change Sphere.mass (states G L S) ((P).w * (P).f) / Sphere.mass (states G L S) (P).w = _
  rw [node_tilt G L U S live hsep hpos l u hr (by rfl),
    node_mass G L U S live hsep hpos l u (by rfl), selected_states]

theorem node_child {T : Finset (S → Fin q)} (hT : T ⊆ states G L S)
    (i : S) (c : Fin q) :
    Sphere.marginal T (fun ξ j => ξ j) (P).w i c =
      ((pinned (selected G L S T) i c).card : ℝ) / (selected G L S T).card := by
  unfold Sphere.marginal Sphere.cell
  erw [node_mass G L U S live hsep hpos l u
    (Subset.trans (filter_subset _ _) hT), node_mass G L U S live hsep hpos l u hT]
  simp [selected, pinned, filter_filter, part]

theorem node_child_pinned {T : Finset (S → Fin q)} (hr : r ∈ U) (hT : T ⊆ states G L S)
    (i : S) (c : Fin q) :
    Sphere.marginal T (fun ξ j => ξ j) ((P).w * (P).f) i c =
      ((pinned (pinned (selected G L S T) i c) r a).card : ℝ) /
        (pinned (selected G L S T) r a).card := by
  unfold Sphere.marginal Sphere.cell
  erw [node_tilt G L U S live hsep hpos l u hr
    (Subset.trans (filter_subset _ _) hT), node_tilt G L U S live hsep hpos l u hr hT]
  simp [selected, pinned, filter_filter, part]

/-- Total conditional influence on the remaining sphere sites, using
only counts of actual solutions. T is a reachable set of states after
the reveals, J the set of sites still to be revealed. -/
def TVBound (r : Fin n) (a : Fin q) (δ : ℝ) : Prop :=
  ∀ (T : Finset (S → Fin q)) (J : Finset S),
    Sphere.Prefix (fun ξ i => ξ i) (states G L S) univ T J → T.Nonempty →
      ∑ i ∈ J, (∑ c : Fin q,
        |((pinned (pinned (selected G L S T) i c) r a).card : ℝ) /
          (pinned (selected G L S T) r a).card -
          ((pinned (selected G L S T) i c).card : ℝ) / (selected G L S T).card|) / 2 ≤ δ

/-- Count-ratio influence on all prefixes supplies the analytic hypothesis
needed for the recursive contraction. -/
theorem node_works (hr : r ∈ U) {δ B : ℝ} (hd : 0 ≤ δ)
    (htv : TVBound G L S r a δ) (crit : 8 * B * δ * Sphere.H S.card ≤ 1) :
    (P).Works B := by
  refine ⟨δ, hd, ?_, ?_⟩
  · intro T J hp hT
    have hsub := prefix_subset G L S hp
    apply le_trans _ (htv T J hp hT)
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    unfold Sphere.influence
    congr 1
    refine sum_congr rfl fun c _ => ?_
    exact congrArg abs (congrArg₂ (· - ·)
      (node_child_pinned G L U S live hsep hpos l u hr hsub i c)
      (node_child G L U S live hsep hpos l u hsub i c))
  change 8 * B * δ * Sphere.H (univ : Finset S).card ≤ 1
  simpa using crit

end
end CountingColoring.Separation
