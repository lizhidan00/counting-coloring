module

public import CountingColoring.Margins
public import CountingColoring.Pins

/-!
# Recursive sphere intervals for a graph

A query has a witness for the existing pins. A child may use any witness
for the longer prefix. The result below holds for the recursively defined
intervals themselves, without a certificate tree as an input. The definition
is mathematical and uses exact real extrema and finite sets of solutions.
-/

@[expose] public section
noncomputable section
namespace CountingColoring
open Finset Separation

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {L : Lists n q}

structure Query (G : SimpleGraph (Fin n)) (L : Lists n q) where
  pins : Finset (Fin n)
  σ : Coloring n q
  legal : σ ∈ solutions G L
  r : Fin n
  a : Fin q

namespace Query

variable (Q : Query G L)

def lists := Pins.restrict L Q.pins Q.σ

theorem live : (solutions G Q.lists).Nonempty :=
  ⟨Q.σ, (Pins.mem_restrict G L Q.pins Q.σ).mpr ⟨Q.legal, fun _ _ => rfl⟩⟩

def prob := ((pinned (solutions G Q.lists) Q.r Q.a).card : ℝ) / (solutions G Q.lists).card

def Active : Prop := Q.r ∉ Q.pins ∧ ∃ x ∈ solutions G Q.lists, x Q.r = Q.a

theorem trivial_prob (h : ¬ Q.Active) : Q.prob = 0 ∨ Q.prob = 1 := by
  by_cases ha : ∃ x ∈ solutions G Q.lists, x Q.r = Q.a
  · have hr : Q.r ∈ Q.pins := by by_contra hn; exact h ⟨hn, ha⟩
    obtain ⟨x, hx, he⟩ := ha
    have same : pinned (solutions G Q.lists) Q.r Q.a = solutions G Q.lists := by
      apply filter_true_of_mem
      intro y hy
      rw [((Pins.mem_restrict G L Q.pins Q.σ).mp hy).2 _ hr,
        ← ((Pins.mem_restrict G L Q.pins Q.σ).mp hx).2 _ hr, he]
    right
    rw [prob, same, div_self (Nat.cast_ne_zero.mpr (card_pos.mpr Q.live).ne')]
  left
  have empty : pinned (solutions G Q.lists) Q.r Q.a = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨x,hx⟩
    exact ha ⟨x, mem_filter.mp hx⟩
  simp [prob, empty]

/-- Outside the reachable nonempty prefixes the child can be arbitrary.
The homogeneous constraints at such empty cells hold with equality. -/
def next (S : Finset (Fin n)) (T : Finset (S → Fin q)) (J : Finset S) (i : S) (c : Fin q) :
    Query G L := by
  classical
  exact if h : Sphere.Prefix (fun ξ j => ξ j) (states G Q.lists S) univ T J ∧ T.Nonempty then
    let ex := Pins.child G L Q.pins Q.σ S h.1 h.2
    ⟨Q.pins ∪ Pins.extra S J, ex.choose, ex.choose_spec.1, i.val, c⟩
  else Q

theorem next_prob (S : Finset (Fin n)) {T : Finset (S → Fin q)} {J : Finset S}
    (hp : Sphere.Prefix (fun ξ j => ξ j) (states G Q.lists S) univ T J)
    (ht : T.Nonempty) (i : S) (c : Fin q) :
    (Q.next S T J i c).prob =
      ((pinned (selected G Q.lists S T) i c).card : ℝ) / (selected G Q.lists S T).card := by
  unfold next
  rw [dite_eq_left (And.intro hp ht)]
  simp only [prob, lists, (Pins.child G L Q.pins Q.σ S hp ht).choose_spec.2]

end Query

/-- A fixed system of separators, one for each root. A sphere may include
previously pinned vertices. Their marginals are deterministic. -/
structure Program (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) where
  D : ℕ
  s : ℕ
  hs : 0 < s
  hq : s ≤ q
  degree : ∀ i, G.degree i ≤ D
  slack : ∀ i, G.degree i + s ≤ (L i).card
  U : Fin n → Finset (Fin n)
  S : Fin n → Finset (Fin n)
  sep : ∀ i, Separates G (U i) (S i)
  inside : ∀ i, i ∈ U i
  out : ∀ i, i ∉ S i
  far : ∀ i, ∀ j ∈ S i, ¬G.Adj i j

namespace Program
variable [DecidableRel G.Adj] (A : Program G L) (Q : Query G L)

def b := (1/(q:ℝ)) * ((A.s:ℝ)/(A.s+1))^A.D
def top := 1/(A.s:ℝ)
def B := A.top / A.b

theorem b_pos : 0 < A.b := by
  have hs := A.hs
  have hq := hs.trans_le A.hq
  unfold b
  positivity

theorem B_ge : 1 ≤ A.B := by
  have hs : (0:ℝ) < A.s := by exact_mod_cast A.hs
  have hq : (A.s:ℝ) ≤ q := by exact_mod_cast A.hq
  unfold B
  rw [one_le_div A.b_pos]
  have hf : (A.s:ℝ)/(A.s+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hp := pow_le_one₀ (by positivity) hf (n := A.D)
  exact (mul_le_of_le_one_right (one_div_nonneg.mpr (hs.le.trans hq)) hp).trans
    (one_div_le_one_div_of_le hs hq)

theorem base (h : Q.Active) : A.b ≤ Q.prob ∧ Q.prob ≤ A.top := by
  have eq : Margins.family G L univ Q.pins Q.σ ∅ Q.a = solutions G Q.lists := by
    ext x
    rw [Query.lists, Pins.mem_restrict, Margins.mem_family, mem_solutions]
    simp
  have wit := h.2
  rw [← eq] at wit
  have hm := Margins.marginal_of_witness A.hs Q.r (mem_univ _) h.1 A.slack (A.degree _) wit
  rw [eq] at hm
  exact hm

theorem positive (h : Q.Active) :
    ∀ ξ ∈ states G Q.lists (A.S Q.r), 0 < rooted G Q.lists (A.U Q.r) (A.S Q.r) Q.r Q.a ξ :=
  rooted_pos_of_pins G L _ _ Q.lists Q.pins Q.σ (fun _ => rfl)
    (fun i => lt_of_lt_of_le (Nat.lt_add_of_pos_right A.hs) (A.slack i))
    h.2 (A.out _) (A.far _)

def call (h : Q.Active) (prev : Query G L → ℝ × ℝ) : Node :=
  node G Q.lists _ _ Q.live (A.sep Q.r) (A.positive Q h)
    (fun T J i c => (prev (Q.next (A.S Q.r) T J i c)).1)
    (fun T J i c => (prev (Q.next (A.S Q.r) T J i c)).2)

theorem call_prob (h : Q.Active) (prev : Query G L → ℝ × ℝ) :
    (A.call Q h prev).prob = Q.prob :=
  node_prob G Q.lists _ _ Q.live (A.sep Q.r) (A.positive Q h) _ _ (A.inside Q.r)

/-- The only influence condition used by the recursion. It is formulated
entirely in terms of count ratios, including after extra pins. -/
def Good : Prop := ∀ Q : Query G L, Q.Active → ∃ δ : ℝ, 0 ≤ δ ∧
  TVBound G Q.lists (A.S Q.r) Q.r Q.a δ ∧ 8 * A.B * δ * Sphere.H (A.S Q.r).card ≤ 1

theorem works (h : Q.Active) (prev : Query G L → ℝ × ℝ) (good : A.Good) :
    (A.call Q h prev).Works A.B := by
  obtain ⟨δ, hd, htv, hc⟩ := good Q h
  exact node_works G Q.lists _ _ Q.live (A.sep Q.r) (A.positive Q h) _ _
    (A.inside Q.r) hd htv hc

open Classical in
/-- The mathematical sphere program. Forced or impossible queries are
exact. Intersect both extrema with the original marginal interval. -/
def run : ℕ → Query G L → ℝ × ℝ
  | 0, Q => if Q.Active then (A.b, A.top) else (Q.prob, Q.prob)
  | d+1, Q =>
    if h : Q.Active then
      let T := A.call Q h (run d)
      (max A.b (sInf T.values), min A.top (sSup T.values))
    else (Q.prob, Q.prob)

theorem run_trace {g : Prop} (hg : g → A.Good) (d : ℕ) :
    Trace A.B g d Q.prob (A.run d Q).1 (A.run d Q).2 := by
  induction d generalizing Q with
  | zero =>
    rw [run]
    split
    · rename_i h
      obtain ⟨hl, hu⟩ := A.base Q h
      exact .base ⟨A.b_pos.le,hl,hu⟩ (by simp [B, A.b_pos.ne'])
    exact .exact (by unfold Query.prob; positivity)
  | succ d ih =>
    rw [run]
    split
    · rename_i h
      let T := A.call Q h (A.run d)
      have child : T.Children (Trace A.B g d) := by
        intro Z J hp ht i _ c
        have eq := node_child G Q.lists _ _ Q.live (A.sep Q.r) (A.positive Q h)
          (fun Z J i c => (A.run d (Q.next (A.S Q.r) Z J i c)).1)
          (fun Z J i c => (A.run d (Q.next (A.S Q.r) Z J i c)).2)
          (prefix_subset G Q.lists (A.S Q.r) hp) i c
        have ht' := ih (Q.next (A.S Q.r) Z J i c)
        rw [Q.next_prob (A.S Q.r) hp ht i c, ← eq] at ht'
        exact ht'
      have prev : Trace A.B g (d+1) Q.prob (sInf T.values) (sSup T.values) := by
        rw [← A.call_prob Q h (A.run d)]
        exact .step T (fun hgood => A.works Q h _ (hg hgood)) child
      have bnd := A.base Q h
      have enc := prev.enclosure
      exact .clip prev ⟨le_max_right _ _, max_le bnd.1 enc.1,
        le_min bnd.2 enc.2, min_le_right _ _⟩
    exact .exact (by unfold Query.prob; positivity)

variable {σ : Coloring n q} (legal : σ ∈ solutions G L)

/-- Pin the first i colors of the witness, and request the next one. -/
def ordered (i : Fin n) : Query G L :=
  ⟨univ.filter (fun j => j.val < i.val), σ, legal, i, σ i⟩

omit [DecidableRel G.Adj] in
theorem ordered_prob (i : Fin n) : (ordered legal i).prob = marginal G L σ i.val := by
  classical
  let C (k : ℕ) := (solutions G L).filter fun x => ∀ j : Fin n, j.val < k → x j = σ j
  have den : solutions G (ordered legal i).lists = C i.val := by
    ext x
    rw [Query.lists, Pins.mem_restrict]
    simp only [ordered, C, mem_filter, mem_univ, true_and]
  have num : pinned (C i.val) i (σ i) = C (i.val+1) := by
    ext x
    simp only [C, pinned, mem_filter]
    constructor
    · rintro ⟨⟨hx, hl⟩, he⟩
      refine ⟨hx, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact hl j hj'
      exact Fin.ext hj' ▸ he
    rintro ⟨hx, hl⟩
    exact ⟨⟨hx, fun j hj => hl j (by omega)⟩, hl i (by omega)⟩
  rw [Query.prob, den]
  change ((pinned (C i.val) i (σ i)).card : ℝ) / (C i.val).card = _
  rw [num]
  rfl

def intervals (d i : ℕ) : ℝ × ℝ :=
  if h : i < n then A.run d (ordered legal ⟨i,h⟩) else (1,1)

def upper (d : ℕ) := fromEndpoints n fun i => (A.intervals legal d i).1
def lower (d : ℕ) := fromEndpoints n fun i => (A.intervals legal d i).2

theorem ordered_trace {g : Prop} (hg : g → A.Good) (d i : ℕ) (hi : i < n) :
    Trace A.B g d (marginal G L σ i) (A.intervals legal d i).1 (A.intervals legal d i).2 := by
  rw [intervals, dite_eq_left hi, ← ordered_prob legal ⟨i, hi⟩]
  exact A.run_trace _ hg d

theorem lower_positive (d i : ℕ) (hi : i < n) : 0 < (A.intervals legal d i).1 := by
  let Q := ordered legal ⟨i, hi⟩
  have hp : 0 < Q.prob := (ordered_prob legal ⟨i, hi⟩).symm ▸ marginal_pos legal i
  rw [intervals, dite_eq_left hi]
  cases d with
  | zero =>
    rw [run]
    split
    · exact A.b_pos
    exact hp
  | succ d =>
    rw [run]
    split
    · exact lt_of_lt_of_le A.b_pos (le_max_left _ _)
    exact hp

/-- Any separator system with a passing test gives a sound estimate. -/
theorem stop {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ)
    (test : A.upper legal d ≤ (1+ε) * A.lower legal d) :
    ((solutions G L).card : ℝ) ≤ A.upper legal d ∧
      A.upper legal d ≤ (1+ε) * (solutions G L).card :=
  adaptive_count legal hε (A.ordered_trace legal False.elim d) (A.lower_positive legal d) test

/-- The one-sided estimate of Section 2 for the actual recursive intervals.
The influence criterion remains an explicit hypothesis. -/
theorem count (good : A.Good) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {d : ℕ}
    (depth : 4 * n * A.B ≤ 2^d * ε) :
    A.upper legal d ≤ (1+ε) * A.lower legal d ∧
      ((solutions G L).card : ℝ) ≤ A.upper legal d ∧
      A.upper legal d ≤ (1+ε) * (solutions G L).card :=
  certified_count legal A.B_ge hε hε' depth (A.ordered_trace legal (fun _ => good) d)

end Program
end CountingColoring
