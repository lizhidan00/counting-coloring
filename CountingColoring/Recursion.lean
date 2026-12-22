module

public import CountingColoring.Counting
public import CountingColoring.Sphere

/-! Soundness for a finite tree of sphere programs, with and without contraction.
The predicates are specifications on mathematical intervals. A node can use its
own finite types of sphere states, sites and colors. No LP solver is trusted here. -/

@[expose] public section
noncomputable section
namespace CountingColoring
open Finset
open Sphere hiding marginal

/-- Data for one call. The states can be restricted to the subtype of locally
proper sphere assignments. The true weight is proportional to z(x) N(x).
The function f is the fraction of completions using the prescribed root color. -/
structure Node where
  Ω : Type
  I : Type
  C : Type
  [eqI : DecidableEq I]
  [eqC : DecidableEq C]
  [finC : Fintype C]
  states : Finset Ω
  sites : Finset I
  coord : Ω → I → C
  w : Ω → ℝ
  f : Ω → ℝ
  live : states.Nonempty
  sep : ∀ x ∈ states, ∀ y ∈ states, (∀ i ∈ sites, coord x i = coord y i) → x = y
  hw : ∀ x, 0 < w x
  hf : ∀ x, 0 < f x
  cap : ∀ x, f x ≤ 1
  l : Finset Ω → Finset I → I → C → ℝ
  u : Finset Ω → Finset I → I → C → ℝ

attribute [instance] Node.eqI Node.eqC Node.finC

namespace Node
variable (T : Node)

def prob : ℝ := mean T.states T.w T.f

/-- The image of the full homogeneous feasible region under the objective.
Dividing by the total mass makes normalization of v unnecessary. -/
def values : Set ℝ :=
  {a | ∃ v : T.Ω → ℝ, (∀ x, 0 ≤ v x) ∧ 0 < mass T.states v ∧
    Feasible T.states T.sites T.coord v T.l T.u ∧ a = mean T.states v T.f}

def Children (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ s J, Prefix T.coord T.states T.sites s J → s.Nonempty → ∀ i ∈ J, ∀ c,
    P (Sphere.marginal s T.coord T.w i c) (T.l s J i c) (T.u s J i c)

/-- A radius is required to work only for the *accuracy* argument. -/
def Works (B : ℝ) : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ InfluenceBound T.states T.sites T.coord T.w T.f δ ∧
    8 * B * δ * H T.sites.card ≤ 1

theorem values_unit {a : ℝ} (ha : a ∈ T.values) : 0 ≤ a ∧ a ≤ 1 := by
  obtain ⟨v, hv, hpos, _, rfl⟩ := ha
  refine ⟨div_nonneg (mass_nonneg _ (w := v * T.f)
    (fun x => mul_nonneg (hv x) (T.hf x).le)) hpos.le, ?_⟩
  rw [mean, div_le_iff₀ hpos, one_mul]
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (hv x) (T.cap x)

theorem mem_values (h : T.Children fun p l u => l ≤ p ∧ p ≤ u) :
    T.prob ∈ T.values :=
  ⟨T.w, fun x => (T.hw x).le, mass_pos T.live T.hw,
   true_feasible T.hw h, rfl⟩

theorem encloses (h : T.Children fun p l u => l ≤ p ∧ p ≤ u) :
    sInf T.values ≤ T.prob ∧ T.prob ≤ sSup T.values :=
  ⟨csInf_le ⟨0, fun _ ha => (T.values_unit ha).1⟩ (T.mem_values h),
    le_csSup ⟨1, fun _ ha => (T.values_unit ha).2⟩ (T.mem_values h)⟩

/-- Every feasible candidate contracts, so both extrema contract. The real
infimum/supremum formulation does not assume the solver returns an optimizer. -/
theorem contracts {B e : ℝ} (hB : 1 ≤ B) (he : 0 ≤ e) (heB : e ≤ B)
    (works : T.Works B) (h : T.Children fun p l u => Within p l u e) :
    Within T.prob (sInf T.values) (sSup T.values) (e/2) := by
  obtain ⟨δ, hd, inf, crit⟩ := works
  have child : T.Children fun p l u => l ≤ p ∧ p ≤ u := by
    intro s J hp hs i hi c
    obtain ⟨_, hl, hu, _⟩ := h s J hp hs i hi c
    exact ⟨hl, hu⟩
  have ne : T.values.Nonempty := ⟨_, T.mem_values child⟩
  have each (a : ℝ) (ha : a ∈ T.values) : |a - T.prob| ≤ e / 2 * T.prob := by
    obtain ⟨v, hv, hv', feas, rfl⟩ := ha
    apply contraction T.sep T.hw T.hf hv he hd inf _ hv' le_rfl hB heB crit
    apply feas.prefixError
    intro s J hp hs i hi c
    obtain ⟨hl, _, _, hu⟩ := h s J hp hs i hi c
    constructor <;> linarith
  obtain ⟨hl, hu⟩ := T.encloses child
  refine ⟨le_csInf ne ?_, hl, hu, csSup_le ne ?_⟩
  · intro a ha
    linarith [(abs_sub_le_iff.mp (each a ha)).2]
  · intro a ha
    linarith [(abs_sub_le_iff.mp (each a ha)).1]

end Node

/-- A recursive certificate for a claimed interval. At an internal node
every *possible* prefix has child certificates of smaller depth, including
every choice of the next site. Clipping may only shrink the endpoints
and must preserve the given true value. The flag g records whether the
influence criterion has been proved throughout this tree. -/
inductive Trace (B : ℝ) (g : Prop) : ℕ → ℝ → ℝ → ℝ → Prop where
  | base {p l u : ℝ} (bounds : 0 ≤ l ∧ l ≤ p ∧ p ≤ u) (ratio : u ≤ B*l) :
      Trace B g 0 p l u
  | exact {d : ℕ} {p : ℝ} (hp : 0 ≤ p) : Trace B g d p p p
  | step {d : ℕ} (T : Node) (works : g → T.Works B)
      (children : T.Children (Trace B g d)) :
      Trace B g (d+1) T.prob (sInf T.values) (sSup T.values)
  | clip {d : ℕ} {p l u l' u' : ℝ} (prev : Trace B g d p l u)
      (bounds : l ≤ l' ∧ l' ≤ p ∧ p ≤ u' ∧ u' ≤ u) : Trace B g d p l' u'

variable {B p l u : ℝ} {g : Prop} {d : ℕ}

theorem Trace.enclosure (tr : Trace B g d p l u) : l ≤ p ∧ p ≤ u := by
  induction tr with
  | base bounds _ => exact bounds.2
  | exact => exact ⟨le_rfl, le_rfl⟩
  | step T _ _ ih => exact T.encloses ih
  | clip _ h _ => exact ⟨h.2.1, h.2.2.1⟩

def radiusError (B : ℝ) (d : ℕ) := B / 2^d

theorem error_step (B : ℝ) (d : ℕ) : radiusError B (d+1) = radiusError B d / 2 := by
  rw [radiusError, radiusError, pow_succ, div_div]

theorem Trace.accuracy (tr : Trace B g d p l u) (hB : 1 ≤ B) (hg : g) :
    Within p l u (radiusError B d) := by
  have hB0 : 0 ≤ B := by linarith
  induction tr with
  | @base p l u bounds ratio =>
    obtain ⟨a,b,c⟩ := bounds
    have hp := a.trans b
    simp only [radiusError, pow_zero, div_one]
    exact ⟨by nlinarith, b, c, by nlinarith [mul_le_mul_of_nonneg_left b hB0]⟩
  | @exact d p hp =>
    have he : 0 ≤ radiusError B d := by unfold radiusError; positivity
    exact ⟨by nlinarith, le_rfl, le_rfl, by nlinarith⟩
  | @step d T works children ih =>
    rw [error_step]
    apply T.contracts hB _ _ (works hg) ih
    · unfold radiusError; positivity
    · exact div_le_self hB0 (one_le_pow₀ (by norm_num))
  | clip _ h ih =>
    exact ⟨ih.1.trans h.1, h.2.1, h.2.2.1, h.2.2.2.trans ih.2.2.2⟩


variable {n q : ℕ} {G : SimpleGraph (Fin n)} {L : Lists n q}
    {σ : Coloring n q} {lo hi : ℕ → ℝ} {ε : ℝ}

/-- If the interval test passes at an earlier radius, it is safe to stop.
No influence estimate or geometric error bound is used here. -/
theorem adaptive_count (legal : σ ∈ solutions G L) (hε : 0 ≤ ε)
    (trees : ∀ i < n, Trace B False d (marginal G L σ i) (lo i) (hi i))
    (positive : ∀ i < n, 0 < lo i)
    (stop : fromEndpoints n lo ≤ (1+ε) * fromEndpoints n hi) :
    ((solutions G L).card : ℝ) ≤ fromEndpoints n lo ∧
      fromEndpoints n lo ≤ (1+ε) * (solutions G L).card :=
  stopping_sound legal hε (fun i h => ⟨positive i h, (trees i h).enclosure⟩) stop

/-- From a tree of sphere programs for each pin of a legal coloring to
the certified count. The input trees specify the true conditional data,
their influence bounds and the initial intervals, *not* the accuracy
of the resulting marginal estimates. The depth inequality is (2.8). -/
theorem certified_count (legal : σ ∈ solutions G L) (hB : 1 ≤ B)
    (hε : 0 < ε) (hε' : ε ≤ 1) (depth : 4 * n * B ≤ 2^d * ε)
    (trees : ∀ i < n, Trace B True d (marginal G L σ i) (lo i) (hi i)) :
    fromEndpoints n lo ≤ (1 + ε) * fromEndpoints n hi ∧
      ((solutions G L).card : ℝ) ≤ fromEndpoints n lo ∧
      fromEndpoints n lo ≤ (1 + ε) * (solutions G L).card := by
  rcases Nat.eq_zero_or_pos n with hz | hn
  · subst n
    have hz' : ((solutions G L).card : ℝ) = 1 :=
      (extensions_zero G L σ).symm.trans (extensions_full legal)
    simp [fromEndpoints, hz', hε.le]
  have hB0 : 0 ≤ B := by linarith
  refine count_at_depth (e := radiusError B) legal hn hε hε' ?_ ?_ ?_ depth
    (fun i hi' => (trees i hi').accuracy hB trivial)
  · unfold radiusError; positivity
  · simp [radiusError]
  · intro k _
    rw [error_step]
    linarith

end CountingColoring
