module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Contraction of the sphere linear-fractional program

A state is a full sphere assignment. The true weights and the candidate
weights need not be normalized. Pinning restricts the set of states to a
fiber. We prove the contraction directly on these finite sets by induction
on the number of unrevealed sites. Since all prefix constraints are imposed,
we can choose one site of at most average influence at each prefix. This
avoids a separate probability space for the random reveal order in §2.
-/

@[expose] public section

namespace CountingColoring.Sphere

open Finset
noncomputable section

variable {Ω I C : Type*}

/-- Total weight of assignments compatible with a prefix. -/
def mass (s : Finset Ω) (w : Ω → ℝ) : ℝ := ∑ x ∈ s, w x

/-- Conditional mean. Values at zero-mass prefixes occur only with zero weight. -/
def mean (s : Finset Ω) (w f : Ω → ℝ) : ℝ := mass s (w * f) / mass s w

theorem mass_nonneg (s : Finset Ω) {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) :
    0 ≤ mass s w := sum_nonneg fun x _ => hw x

theorem mass_pos {s : Finset Ω} (hs : s.Nonempty) {w : Ω → ℝ} (hw : ∀ x, 0 < w x) :
    0 < mass s w := sum_pos (fun x _ => hw x) hs

theorem mass_mul_mean (s : Finset Ω) {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) :
    mass s w * mean s w f = mass s (w * f) := by
  unfold mean
  by_cases h : mass s w = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (s := s) (f := w) (fun x _ => hw x)).mp h
    rw [h, zero_mul]
    exact (sum_eq_zero (fun x hx => by simp [hz x hx])).symm
  exact mul_div_cancel₀ _ h

theorem mean_pos {s : Finset Ω} (hs : s.Nonempty) {w f : Ω → ℝ}
    (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 < f x) : 0 < mean s w f :=
  div_pos (mass_pos hs (w := w * f) (fun x => mul_pos (hw x) (hf x))) (mass_pos hs hw)

/-- A homogeneous prefix row (2.6) is equivalent to the corresponding
conditional interval whenever the prefix has positive mass. -/
theorem prefix_iff {l u a b : ℝ} (hb : 0 < b) :
    (l * b ≤ a ∧ a ≤ u * b) ↔ (l ≤ a / b ∧ a / b ≤ u) := by
  rw [le_div_iff₀ hb, div_le_iff₀ hb]

/-- No positivity assumption on the total mass of a child is necessary. -/
theorem relative_of_prefix {l u a b p e : ℝ} (hb : 0 < b)
    (row : l * b ≤ a ∧ a ≤ u * b)
    (hl : p - e * p ≤ l) (hu : u ≤ p + e * p) :
    |a / b - p| ≤ e * p := by
  obtain ⟨h₁, h₂⟩ := (prefix_iff hb).mp row
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Equation (2.5), including the common exterior vector in the numerator
and denominator. The weight of the state is z(x) N(x). -/
theorem objective (s : Finset Ω) (z N A : Ω → ℝ) (hN : ∀ x ∈ s, 0 < N x) :
    mean s (z * N) (A / N) = mass s (z * A) / mass s (z * N) := by
  unfold mean
  congr 1
  apply sum_congr rfl
  intro x hx
  simp only [Pi.mul_apply, Pi.div_apply, mul_assoc, mul_div_cancel₀ _ (hN x hx).ne']

variable [DecidableEq C]

/-- Restrict to states having a given next color at site i. -/
def cell (s : Finset Ω) (coord : Ω → I → C) (i : I) (c : C) : Finset Ω :=
  s.filter fun x => coord x i = c

def marginal (s : Finset Ω) (coord : Ω → I → C) (w : Ω → ℝ) (i : I) (c : C) : ℝ :=
  mass (cell s coord i c) w / mass s w

variable [Fintype C]

theorem marginal_sum (s : Finset Ω) (coord : Ω → I → C) {w : Ω → ℝ}
    (hw : 0 < mass s w) (i : I) : ∑ c, marginal s coord w i c = 1 := by
  unfold marginal cell mass
  rw [← sum_div, sum_fiberwise s (fun x => coord x i)]
  exact div_self hw.ne'

/-- The law of total expectation for any nonnegative weight vector. -/
theorem split_mean (s : Finset Ω) (coord : Ω → I → C) {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) (i : I) :
    ∑ c, marginal s coord w i c * mean (cell s coord i c) w f = mean s w f := by
  unfold marginal
  simp_rw [div_mul_eq_mul_div, mass_mul_mean _ hw]
  unfold mean cell mass
  rw [← sum_div, sum_fiberwise s (fun x => coord x i)]

omit [Fintype C] in
/-- Conditioning on the root color tilts the weight of each sphere state
by its conditional root probability f. Cross multiplication avoids any
division by the probability of an impossible next color. -/
theorem bayes {s : Finset Ω} (hs : s.Nonempty) (coord : Ω → I → C)
    {w f : Ω → ℝ} (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 < f x) (i : I) (c : C) :
    marginal s coord w i c * mean (cell s coord i c) w f =
      marginal s coord (w * f) i c * mean s w f := by
  have h : 0 < mass s (w * f) := mass_pos hs fun x => mul_pos (hw x) (hf x)
  unfold marginal
  rw [div_mul_eq_mul_div, mass_mul_mean _ (fun x => (hw x).le)]
  unfold mean
  rw [← mul_div_assoc, div_mul_cancel₀ _ h.ne']

/-- Total variation after the additional root pin, at a single site. -/
def influence (s : Finset Ω) (coord : Ω → I → C) (w f : Ω → ℝ) (i : I) : ℝ :=
  (∑ c, |marginal s coord (w * f) i c - marginal s coord w i c|) / 2

omit [DecidableEq C] in
/-- Centering the drift uses the normalization of both laws. -/
theorem drift_identity (p y a : C → ℝ) (b : ℝ)
    (hp : ∑ c, p c = 1) (hy : ∑ c, y c = 1) (ha : ∑ c, p c * a c = b) :
    (∑ c, y c * a c) - b = ∑ c, (y c - p c) * (a c - b) := by
  simp_rw [mul_sub, sub_mul]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ha, hp, hy]
  ring

/-- The one-step bound in §2. The pointwise relative-error hypothesis
includes zero probabilities, where it forces the candidate mass to vanish. -/
theorem drift_bound {s : Finset Ω} (hs : s.Nonempty) (coord : Ω → I → C)
    {w v f : Ω → ℝ} (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 < f x)
    (hv : 0 < mass s v) (i : I) {e : ℝ}
    (herr : ∀ c, |marginal s coord v i c - marginal s coord w i c| ≤
      e * marginal s coord w i c) :
    |(∑ c, marginal s coord v i c * mean (cell s coord i c) w f) - mean s w f| ≤
      2 * e * influence s coord w f i * mean s w f := by
  let p := marginal s coord w i
  let q := marginal s coord (w * f) i
  let y := marginal s coord v i
  let a := fun c => mean (cell s coord i c) w f
  let b := mean s w f
  have hb : 0 < b := mean_pos hs hw hf
  have hpc (c : C) : 0 ≤ p c :=
    div_nonneg (mass_nonneg _ (fun x => (hw x).le)) (mass_pos hs hw).le
  have hc (c : C) : p c * (a c - b) = (q c - p c) * b := by
    rw [mul_sub, sub_mul]
    exact congrArg (· - p c * b) (bayes hs coord hw hf i c)
  rw [drift_identity p y a b (marginal_sum s coord (mass_pos hs hw) i)
    (marginal_sum s coord hv i) (split_mean s coord (fun x => (hw x).le) f i)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ c, e * |q c - p c| * b := by
      refine sum_le_sum fun c _ => ?_
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right (herr c) (abs_nonneg (a c - b))).trans
      change e * p c * |a c - b| ≤ _
      have hid := congrArg (abs : ℝ → ℝ) (hc c)
      simp only [abs_mul, abs_of_nonneg (hpc c), abs_of_pos hb] at hid
      rw [mul_assoc, hid]
      exact le_of_eq (mul_assoc _ _ _).symm
    _ = 2 * e * influence s coord w f i * mean s w f := by
      rw [← sum_mul, ← mul_sum]
      change e * (∑ c, |q c - p c|) * b = 2 * e * ((∑ c, |q c - p c|) / 2) * b
      ring

/-- Averaging over the remaining sites gives the reciprocal factor in the
harmonic sum. It suffices to use one such site, which may depend on the prefix. -/
theorem good_site {J : Finset I} (hJ : J.Nonempty)
    {d : I → ℝ} {δ : ℝ} (hd : ∑ i ∈ J, d i ≤ δ) :
    ∃ i ∈ J, d i ≤ δ / (J.card : ℝ) := by
  have hcard : (0 : ℝ) < J.card := by exact_mod_cast card_pos.mpr hJ
  apply exists_le_of_sum_le (g := fun _ => δ / (J.card : ℝ)) hJ
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  exact hd

/-- Accumulating conditional errors. Here M is the mean under the candidate
next-color law of the true child means, T is the true parent mean, and Y
is the candidate parent mean. -/
theorem accumulate {Y M T b d : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hchild : |Y - M| ≤ b * M)
    (hnext : |M - T| ≤ d * T) :
    |Y - T| ≤ (b + 2 * d) * T := by
  have h₁ : M - T ≤ d * T := (abs_sub_le_iff.mp hnext).1
  have h₂ : 0 ≤ d * T := (abs_nonneg _).trans hnext
  calc
    _ ≤ b * M + d * T := (abs_sub_le Y M T).trans (add_le_add hchild hnext)
    _ ≤ (b + 2 * d) * T := by
      linarith [mul_le_mul_of_nonneg_left h₁ hb, mul_le_mul_of_nonneg_right hb' h₂]

omit [DecidableEq C] in
/-- Averaging the induction hypothesis over child prefixes of positive
candidate mass. -/
theorem mix {y a t : C → ℝ} {b : ℝ} (hy : ∀ c, 0 ≤ y c)
    (h : ∀ c, 0 < y c → |a c - t c| ≤ b * t c) :
    |(∑ c, y c * a c) - ∑ c, y c * t c| ≤ b * ∑ c, y c * t c := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rcases (hy c).eq_or_lt with hz | hp
  · simp [← hz]
  rw [← mul_sub, abs_mul, abs_of_pos hp, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h c hp) hp.le

/-- Real harmonic sum with H(0) = 0. -/
def H (n : ℕ) : ℝ := ∑ k ∈ range n, (1 : ℝ) / (k + 1 : ℕ)

theorem H_nonneg (n : ℕ) : 0 ≤ H n := sum_nonneg fun _ _ => by positivity

theorem H_succ (n : ℕ) : H (n+1) = H n + 1 / (n + 1 : ℕ) := sum_range_succ _ _

variable [DecidableEq I]

/-- A prefix records both the compatible states and the remaining sites.
Zero-weight and impossible prefixes are included. -/
inductive Prefix (coord : Ω → I → C) (S : Finset Ω) (J₀ : Finset I) :
    Finset Ω → Finset I → Prop where
  | root : Prefix coord S J₀ S J₀
  | pin {s J i} : Prefix coord S J₀ s J → i ∈ J → ∀ c,
      Prefix coord S J₀ (cell s coord i c) (J.erase i)

omit [Fintype C] in
/-- If the states are distinguished by the initial sites, after a prefix
the remaining sites still distinguish the compatible states. -/
theorem prefix_separates {coord : Ω → I → C} {S s : Finset Ω} {J₀ J : Finset I}
    (sep : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ J₀, coord x i = coord y i) → x = y)
    (hp : Prefix coord S J₀ s J) :
    ∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ J, coord x i = coord y i) → x = y := by
  induction hp with
  | root => exact sep
  | @pin s J i hp hi c ih =>
    intro x hx y hy h
    obtain ⟨hx, hxc⟩ := mem_filter.mp hx
    obtain ⟨hy, hyc⟩ := mem_filter.mp hy
    apply ih x hx y hy
    intro j hj
    by_cases hj' : j = i
    · subst j
      exact hxc.trans hyc.symm
    exact h j (mem_erase.mpr ⟨hj', hj⟩)

/-- For all compatible prefixes, total influence is bounded by δ.
The tilted law w * f is the law with the additional root pin. -/
def InfluenceBound (S : Finset Ω) (J₀ : Finset I) (coord : Ω → I → C)
    (w f : Ω → ℝ) (δ : ℝ) : Prop :=
  ∀ s J, Prefix coord S J₀ s J → s.Nonempty → ∑ i ∈ J, influence s coord w f i ≤ δ

/-- Relative errors of the candidate conditional probabilities. -/
def PrefixError (S : Finset Ω) (J₀ : Finset I) (coord : Ω → I → C)
    (w v : Ω → ℝ) (e : ℝ) : Prop :=
  ∀ s J, Prefix coord S J₀ s J → 0 < mass s v → ∀ i ∈ J, ∀ c,
    |marginal s coord v i c - marginal s coord w i c| ≤ e * marginal s coord w i c

/-- Uniform drift bound of (2.7), without exponentials. The factor 4 comes
from absorbing the next drift into the previous relative error budget. -/
theorem harmonic_drift {S : Finset Ω} {J₀ : Finset I} {coord : Ω → I → C}
    {w v f : Ω → ℝ} {e δ : ℝ}
    (sep : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ J₀, coord x i = coord y i) → x = y)
    (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 < f x) (hv : ∀ x, 0 ≤ v x)
    (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hInf : InfluenceBound S J₀ coord w f δ)
    (herr : PrefixError S J₀ coord w v e)
    (hV : 0 < mass S v) (hsmall : 4 * e * δ * H J₀.card ≤ 1) :
    |mean S v f - mean S w f| ≤ 4 * e * δ * H J₀.card * mean S w f := by
  suffices h : ∀ n : ℕ, ∀ s J, Prefix coord S J₀ s J → J.card = n →
      0 < mass s v → 4 * e * δ * H n ≤ 1 →
      |mean s v f - mean s w f| ≤ 4 * e * δ * H n * mean s w f from
    h _ S J₀ .root rfl hV hsmall
  intro n
  induction n with
  | zero =>
    intro s J hp hj hv' _
    have hj' : J = ∅ := card_eq_zero.mp hj
    have hs : s.Nonempty := by
      by_contra! hempty
      simp [hempty, mass] at hv'
    obtain ⟨x, hx⟩ := hs
    have heq : s = {x} := by
      ext y
      constructor
      · intro hy
        exact mem_singleton.mpr (prefix_separates sep hp y hy x hx (by simp [hj']))
      intro hy
      rwa [mem_singleton.mp hy]
    subst s
    simp [mass] at hv'
    simp only [mean, mass, sum_singleton, Pi.mul_apply,
      mul_div_cancel_left₀ _ hv'.ne', mul_div_cancel_left₀ _ (hw x).ne']
    simp [H]
  | succ n ih =>
    intro s J hp hj hv' hbudget
    have hs : s.Nonempty := by
      by_contra! hempty
      simp [hempty, mass] at hv'
    have hJ : J.Nonempty := card_pos.mp (by rw [hj]; exact Nat.succ_pos _)
    obtain ⟨i, hi, hiδ⟩ := good_site hJ (hInf s J hp hs)
    rw [hj] at hiδ
    have hnext := drift_bound hs coord hw hf hv' i (herr s J hp hv' i hi)
    have hb : 0 ≤ 4 * e * δ * H n := by have := H_nonneg n; positivity
    have hb' : 4 * e * δ * H n ≤ 1 := by
      apply le_trans _ hbudget
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [H_succ]
      exact le_add_of_nonneg_right (by positivity)
    let a := fun c => mean (cell s coord i c) v f
    let t := fun c => mean (cell s coord i c) w f
    let y := marginal s coord v i
    have hchild : |mean s v f - ∑ c, y c * t c| ≤
        4 * e * δ * H n * ∑ c, y c * t c := by
      rw [← split_mean s coord hv f i]
      refine mix (a := a) (t := t)
        (fun c => div_nonneg (mass_nonneg _ hv) hv'.le) ?_
      intro c hc
      have hvc : 0 < mass (cell s coord i c) v :=
        (lt_div_iff₀ hv').mp hc |>.trans_le' (by simp)
      exact ih _ _ (.pin hp hi c) (by rw [card_erase_of_mem hi, hj]; rfl) hvc hb'
    have hd : 2 * e * influence s coord w f i * mean s w f ≤
        2 * e * (δ / (n+1 : ℕ)) * mean s w f :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hiδ (by positivity))
        (mean_pos hs hw hf).le
    apply (accumulate hb hb' hchild (hnext.trans hd)).trans
    rw [H_succ]
    exact le_of_eq (by ring)

theorem H_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro n
  rw [H_succ]
  exact le_add_of_nonneg_right (by positivity)

/-- Under criterion (2.4), the sphere program at least halves the relative
error of every feasible candidate. The integer m may be any upper bound
for the sphere size, in particular D^R. -/
theorem contraction {S : Finset Ω} {J₀ : Finset I} {coord : Ω → I → C}
    {w v f : Ω → ℝ} {e δ B : ℝ} {m : ℕ}
    (sep : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ J₀, coord x i = coord y i) → x = y)
    (hw : ∀ x, 0 < w x) (hf : ∀ x, 0 < f x) (hv : ∀ x, 0 ≤ v x)
    (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hInf : InfluenceBound S J₀ coord w f δ)
    (herr : PrefixError S J₀ coord w v e)
    (hV : 0 < mass S v) (hm : J₀.card ≤ m) (hB : 1 ≤ B) (heB : e ≤ B)
    (hcrit : 8 * B * δ * H m ≤ 1) :
    |mean S v f - mean S w f| ≤ e / 2 * mean S w f := by
  have hs : S.Nonempty := by
    by_contra! hempty
    simp [hempty, mass] at hV
  have hnm := H_nonneg J₀.card
  have hB' : 0 ≤ B := by linarith
  have h : 8 * B * δ * H J₀.card ≤ 1 :=
    (mul_le_mul_of_nonneg_left (H_mono hm) (by positivity)).trans hcrit
  have hsmall : 4 * e * δ * H J₀.card ≤ 1 := by
    apply le_trans _ h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδ) hnm
  apply (harmonic_drift sep hw hf hv he hδ hInf herr hV hsmall).trans
  apply mul_le_mul_of_nonneg_right _ (mean_pos hs hw hf).le
  have h₁ : 8 * δ * H J₀.card ≤ 1 := by
    apply le_trans _ h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδ) hnm
  linarith [mul_le_mul_of_nonneg_left h₁ he]

/-- Homogeneous inequalities (2.6), including at prefixes of mass zero.
Here v is the unnormalized sphere weight vector, e.g. z * N. -/
def Feasible (S : Finset Ω) (J₀ : Finset I) (coord : Ω → I → C)
    (v : Ω → ℝ) (l u : Finset Ω → Finset I → I → C → ℝ) : Prop :=
  ∀ s J, Prefix coord S J₀ s J → ∀ i ∈ J, ∀ c,
    l s J i c * mass s v ≤ mass (cell s coord i c) v ∧
    mass (cell s coord i c) v ≤ u s J i c * mass s v

omit [Fintype C] in
/-- True conditional intervals imply feasibility of the true weight vector.
Impossible prefixes satisfy their homogeneous constraints with equality. -/
theorem true_feasible {S : Finset Ω} {J₀ : Finset I} {coord : Ω → I → C} {w : Ω → ℝ}
    {l u : Finset Ω → Finset I → I → C → ℝ}
    (hw : ∀ x, 0 < w x)
    (h : ∀ s J, Prefix coord S J₀ s J → s.Nonempty → ∀ i ∈ J, ∀ c,
      l s J i c ≤ marginal s coord w i c ∧ marginal s coord w i c ≤ u s J i c) :
    Feasible S J₀ coord w l u := by
  intro s J hp i hi c
  by_cases hs : s.Nonempty
  · exact (prefix_iff (mass_pos hs hw)).mpr (h s J hp hs i hi c)
  simp [not_nonempty_iff_eq_empty.mp hs, mass, cell]

omit [Fintype C] in
/-- Feasibility transports the endpoint error bounds to all candidate
conditional probabilities, without an assumption of full candidate support. -/
theorem Feasible.prefixError {S : Finset Ω} {J₀ : Finset I} {coord : Ω → I → C}
    {w v : Ω → ℝ} {e : ℝ} {l u : Finset Ω → Finset I → I → C → ℝ}
    (hfeas : Feasible S J₀ coord v l u)
    (h : ∀ s J, Prefix coord S J₀ s J → s.Nonempty → ∀ i ∈ J, ∀ c,
      marginal s coord w i c - e * marginal s coord w i c ≤ l s J i c ∧
      u s J i c ≤ marginal s coord w i c + e * marginal s coord w i c) :
    PrefixError S J₀ coord w v e := by
  intro s J hp hv i hi c
  have hs : s.Nonempty := by
    by_contra! hempty
    simp [hempty, mass] at hv
  obtain ⟨hl, hu⟩ := h s J hp hs i hi c
  exact relative_of_prefix hv (hfeas s J hp i hi c) hl hu
/-- Direct form of (2.7) for any feasible exterior vector. A is the number
of interior completions for the chosen root color, N the total number,
w the true exterior weights, z the proposed exterior weights. -/
theorem lfp_contraction {S : Finset Ω} {J₀ : Finset I} {coord : Ω → I → C}
    {w z N A : Ω → ℝ} {l u : Finset Ω → Finset I → I → C → ℝ}
    {e δ B : ℝ} {m : ℕ}
    (sep : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ J₀, coord x i = coord y i) → x = y)
    (hw : ∀ x, 0 < w x) (hN : ∀ x, 0 < N x) (hA : ∀ x, 0 < A x)
    (hz : ∀ x, 0 ≤ z x) (hz₁ : mass S z = 1)
    (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (hInf : InfluenceBound S J₀ coord (w * N) (A / N) δ)
    (hfeas : Feasible S J₀ coord (z * N) l u)
    (hend : ∀ s J, Prefix coord S J₀ s J → s.Nonempty → ∀ i ∈ J, ∀ c,
      marginal s coord (w * N) i c - e * marginal s coord (w * N) i c ≤ l s J i c ∧
      u s J i c ≤ marginal s coord (w * N) i c + e * marginal s coord (w * N) i c)
    (hm : J₀.card ≤ m) (hB : 1 ≤ B) (heB : e ≤ B) (hcrit : 8 * B * δ * H m ≤ 1) :
    |mass S (z * A) / mass S (z * N) - mass S (w * A) / mass S (w * N)| ≤
      e / 2 * (mass S (w * A) / mass S (w * N)) := by
  have hzn : ∀ x, 0 ≤ (z * N) x := fun x => mul_nonneg (hz x) (hN x).le
  have hpos : 0 < mass S (z * N) := by
    refine (mass_nonneg S hzn).lt_of_ne ?_
    intro h
    have hzero := (sum_eq_zero_iff_of_nonneg (s := S) (f := z * N)
      (fun x _ => hzn x)).mp h.symm
    have : mass S z = 0 := sum_eq_zero fun x hx =>
      (mul_eq_zero.mp (hzero x hx)).resolve_right (hN x).ne'
    exact zero_ne_one (this.symm.trans hz₁)
  rw [← objective S z N A (fun x _ => hN x), ← objective S w N A (fun x _ => hN x)]
  exact contraction sep (fun x => mul_pos (hw x) (hN x)) (fun x => div_pos (hA x) (hN x))
    hzn he hδ hInf (hfeas.prefixError hend) hpos hm hB heB hcrit

/-- Conversely, any probability vector Q on the listed states comes from
a normalized nonnegative exterior vector z. -/
theorem realize_distribution (S : Finset Ω) {Q N : Ω → ℝ}
    (hQ : ∀ x, 0 ≤ Q x) (hQ₁ : mass S Q = 1) (hN : ∀ x, 0 < N x) :
    ∃ z : Ω → ℝ, (∀ x, 0 ≤ z x) ∧ mass S z = 1 ∧ 0 < mass S (z * N) ∧
      ∀ x, (z * N) x / mass S (z * N) = Q x := by
  let t := mass S (Q / N)
  have hqn : ∀ x, 0 ≤ (Q / N) x := fun x => div_nonneg (hQ x) (hN x).le
  have ht : 0 < t := by
    refine (mass_nonneg S hqn).lt_of_ne ?_
    intro h
    have hzero := (sum_eq_zero_iff_of_nonneg (s := S) (f := Q / N)
      (fun x _ => hqn x)).mp h.symm
    have : mass S Q = 0 := sum_eq_zero fun x hx => by
      simpa [(hN x).ne'] using (div_eq_zero_iff.mp (hzero x hx))
    exact zero_ne_one (this.symm.trans hQ₁)
  let z := fun x => (Q / N) x / t
  have norm : mass S z = 1 := by
    unfold mass z
    rw [← sum_div]
    exact div_self ht.ne'
  have hz (x : Ω) : (z * N) x = Q x / t := by
    simp only [z, Pi.mul_apply, Pi.div_apply, div_mul_eq_mul_div, div_mul_cancel₀ _ (hN x).ne']
  have hn : mass S (z * N) = 1 / t := by
    unfold mass
    simp_rw [hz]
    rw [← sum_div]
    exact congrArg (· / t) hQ₁
  refine ⟨z, fun x => div_nonneg (hqn x) ht.le, norm, hn.symm ▸ one_div_pos.mpr ht, ?_⟩
  intro x
  rw [hn, hz, div_div_eq_mul_div, div_mul_cancel₀ _ ht.ne', div_one]

/-- A coarse linear upper bound is enough to find a fixed radius.
We bound the harmonic sum over each geometric block by D. -/
theorem harmonic_pow {D : ℕ} (hD : 0 < D) (r : ℕ) :
    H (D ^ r) ≤ 1 + (r : ℝ) * D := by
  induction r with
  | zero => simp [H]
  | succ r ih =>
    let n := D ^ r
    have hn : (0 : ℝ) < n := by unfold n; positivity
    have hstep : H (n * D) ≤ H n + D := by
      apply (H_mono (Nat.le_add_left (n * D) n)).trans
      unfold H
      rw [sum_range_add]
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ _ ∈ range (n * D), 1 / (n : ℝ) := by
          apply sum_le_sum
          intro k _
          apply one_div_le_one_div_of_le hn
          exact_mod_cast (show n ≤ n + k + 1 by omega)
        _ = (D : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, mul_comm (n : ℝ),
            mul_assoc, mul_div_cancel₀ _ hn.ne', mul_one]
    rw [pow_succ, Nat.cast_succ]
    exact hstep.trans ((add_le_add_left ih _).trans (le_of_eq (by ring)))

private theorem square_le_exp (n : ℕ) : ((n : ℝ) + 1)^2 ≤ 4 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ (2 : ℝ) n]
    match n with
    | 0 => norm_num
    | 1 => norm_num
    | k + 2 =>
      push_cast at ih ⊢
      nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

/-- Existence of a working radius for the influence envelope of §2. This
does not assume a numerical value for the coupling constant C₀. -/
theorem exists_radius {D l : ℕ} {C₀ B : ℝ} (hD : 0 < D) (hl : 0 < l)
    (hC : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ R : ℕ, 2 ≤ R ∧ 8 * B * (C₀ / 2 ^ ((R - 1) / l)) * H (D ^ R) ≤ 1 := by
  let A : ℝ := 1 + (l + 1 : ℝ) * D
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (8 * B * C₀ * A))
  have hn' : 0 < n := by
    exact_mod_cast (show (0 : ℝ) < n from lt_of_le_of_lt (by positivity) hn)
  refine ⟨n * l + 1, Nat.succ_le_succ (Nat.mul_pos hn' hl), ?_⟩
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel _ hl]
  have hH : H (D ^ (n * l + 1)) ≤ (n + 1 : ℝ) * A := by
    apply (harmonic_pow hD _).trans
    unfold A
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) D),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg (α := ℝ) D)]
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  apply (mul_le_mul_of_nonneg_left hH (show 0 ≤ 8 * B * C₀ by positivity)).trans
  linarith [mul_le_mul_of_nonneg_right hn.le (show 0 ≤ (n : ℝ) + 1 by positivity),
    square_le_exp n, Nat.cast_nonneg (α := ℝ) n]

/-- The transport recurrence from §2 implies the stated exponential
envelope. The hypotheses separate the graph coupling step from this
arithmetic iteration. -/
theorem transport_decay {l : ℕ} (hl : 0 < l) {W : ℕ → ℝ} {C₀ : ℝ}
    (base : ∀ r, 1 ≤ r → r ≤ l → W r ≤ C₀)
    (step : ∀ r, l < r → W r ≤ W (r - l) / 2)
    (R : ℕ) (hR : 1 ≤ R) : W R ≤ C₀ / 2 ^ ((R - 1) / l) := by
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    rcases le_or_gt R l with hr | hr
    · rw [Nat.div_eq_of_lt (show R - 1 < l by omega), pow_zero, div_one]
      exact base R hR hr
    have hq : (R - 1) / l = (R - l - 1) / l + 1 := by
      rw [← Nat.add_div_right _ hl, show R - l - 1 + l = R - 1 by omega]
    rw [hq, pow_succ, ← div_div] -- denominator splits into two factors
    apply (step R hr).trans
    exact div_le_div_of_nonneg_right (ih (R-l) (by omega) (by omega)) (by norm_num)

end
end CountingColoring.Sphere
