module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Closing the weighted Bochner rows (Section 6)

This is a finite, quantitative version of the maximum argument. The matrix
is the Gram matrix in the application. Only its diagonal, row sums, signs
and star inequalities enter the argument. Neither symmetry nor a bound on
the number of vertices is required.

The analytic star estimate and its scalar certificate are explicit
hypotheses. The proof uses a completed square at the maximizing pair,
so it applies to a nonzero row residual without a limiting argument.
-/

@[expose] public section

namespace CountingColoring.Inverse

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Indices of the negative entries in one row. -/
def negative (Q : V → V → ℝ) (i : V) : Finset V :=
  univ.filter (fun j => Q i j < 0)

/-- The off-diagonal positive mass, denoted by Pᵢ⁺. -/
def positive (Q : V → V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ univ.erase i, max (Q i j) 0

/-- Y(i,T) on subsets of the negative indices of row i. -/
def loss (Q : V → V → ℝ) (i : V) (T : Finset V) : ℝ :=
  ∑ j ∈ T, -Q i j

/-- h(|T|/D). -/
def height (D : ℝ) (T : Finset V) : ℝ := (1 + T.card / D) / 2

/-- Degree-dependent mixed-difference coefficient. -/
def weight (N : V → Finset V) (D : ℝ) (T : Finset V) (i : V) : ℝ :=
  1 - ((N i ∩ T).card : ℝ) / D / 2

/-- The term multiplied by the diagonal entry and the star coefficient. -/
def energy (Q : V → V → ℝ) (N : V → Finset V) (D : ℝ) (T : Finset V) : ℝ :=
  (∑ i ∈ T, ∑ j ∈ T, Q i j) + ∑ i ∈ T, weight N D T i * positive Q i

variable {Q : V → V → ℝ} {N : V → Finset V} {φ : V → ℝ} {D δ M κ : ℝ}

omit [DecidableEq V] in
lemma loss_nonneg (i : V) {T : Finset V} (hT : T ⊆ negative Q i) :
    0 ≤ loss Q i T := by
  apply sum_nonneg
  intro j hj
  exact neg_nonneg.mpr (le_of_lt (mem_filter.mp (hT hj)).2)

omit [Fintype V] [DecidableEq V] in
lemma height_pos (hD : 0 < D) (T : Finset V) : 0 < height D T := by
  unfold height
  positivity

lemma row_identity (i : V) (hd : 0 ≤ Q i i) :
    Q i i + positive Q i = (∑ j, Q i j) + loss Q i (negative Q i) := by
  have h := sum_erase_add univ (fun j => max (Q i j) 0) (mem_univ i)
  rw [max_eq_left hd, add_comm] at h
  unfold positive
  rw [h]
  unfold loss negative
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  by_cases hj : Q i j < 0
  · rw [ite_eq_left hj, max_eq_right hj.le, add_neg_cancel]
  · rw [ite_eq_right hj, max_eq_left (le_of_not_gt hj), add_zero]

/-- Leaving out the columns outside T can only raise the row sum by
the total size of its omitted negative entries. -/
lemma restricted_row_le (i : V) (T : Finset V) :
    (∑ j ∈ T, Q i j) ≤ (∑ j, Q i j) + loss Q i (negative Q i \ T) := by
  have hsub : negative Q i \ T ⊆ Tᶜ :=
    fun _ hj => mem_compl.mpr (mem_sdiff.mp hj).2
  have h := sum_le_sum_of_subset_of_nonneg (f := Q i) hsub (by
    intro j hj hj'
    exact le_of_not_gt fun hneg => hj' (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hneg⟩, mem_compl.mp hj⟩))
  unfold loss
  rw [sum_neg_distrib, ← sum_add_sum_compl T (Q i)]
  linarith only [h]

omit [Fintype V] in
lemma weight_half_le (hD : 0 < D) (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (i : V) (T : Finset V) : 1 / 2 ≤ weight N D T i := by
  have hc : ((N i ∩ T).card : ℝ) ≤ D :=
    le_trans (Nat.cast_le.mpr (card_le_card inter_subset_left)) (hd i)
  have ht := (div_le_iff₀ hD).mpr (show ((N i ∩ T).card : ℝ) ≤ 1 * D by simpa using hc)
  unfold weight
  linarith only [ht]

lemma outside_height (hD : 0 < D) (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (hs : ∀ i, negative Q i ⊆ N i) (i : V) (T : Finset V) :
    height D (negative Q i \ T) ≤ weight N D T i := by
  have hs' : negative Q i \ T ⊆ N i \ T := by
    intro j hj
    exact mem_sdiff.mpr ⟨hs i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have hdeg : ((negative Q i \ T).card : ℝ) + ((N i ∩ T).card : ℝ) ≤ D := by
    rw [← Nat.cast_add]
    apply le_trans _ (hd i)
    apply Nat.cast_le.mpr
    exact le_trans (Nat.add_le_add_right (card_le_card hs') _)
      (card_sdiff_add_card_inter (N i) T).le
  have ht := (div_le_iff₀ hD).mpr
    (show ((negative Q i \ T).card : ℝ) + ((N i ∩ T).card : ℝ) ≤ 1 * D by
      simpa using hdeg)
  rw [add_div] at ht
  unfold height weight
  linarith only [ht]

/-- M represents Λ². Writing the maximality inequalities without divisions
makes the cancellation of Pᵢ⁺ visible. -/
def Upper (Q : V → V → ℝ) (D : ℝ) (φ : V → ℝ) (M : ℝ) : Prop :=
  ∀ i T, T ⊆ negative Q i →
    loss Q i T ≤ height D T * (M * φ i - positive Q i)

/-- Construct a maximizing pair from all negative stars, including the
empty ones. The argument only needs a vertex to witness nonemptiness. -/
lemma exists_max_star (i₀ : V) (hD : 0 < D) (hφ : ∀ i, 0 < φ i) :
    ∃ M : ℝ, 0 ≤ M ∧ Upper Q D φ M ∧ ∃ v T, T ⊆ negative Q v ∧
      loss Q v T = height D T * (M * φ v - positive Q v) := by
  classical
  let S : Finset (V × Finset V) :=
    univ.filter fun p => p.2 ⊆ negative Q p.1
  let f : V × Finset V → ℝ :=
    fun p => (loss Q p.1 p.2 / height D p.2 + positive Q p.1) / φ p.1
  have hS : S.Nonempty := ⟨(i₀, ∅), mem_filter.mpr ⟨mem_univ _, empty_subset _⟩⟩
  obtain ⟨⟨v,T⟩, hvT, hmax⟩ := S.exists_max_image f hS
  have hT : T ⊆ negative Q v := (mem_filter.mp hvT).2
  let A := f (v,T)
  have hEq : loss Q v T / height D T + positive Q v = A * φ v :=
    (div_eq_iff (hφ v).ne').mp rfl
  have hP : 0 ≤ positive Q v := sum_nonneg fun _ _ => le_max_right _ _
  have hA : 0 ≤ A := div_nonneg (add_nonneg
    (div_nonneg (loss_nonneg v hT) (height_pos hD _).le) hP) (hφ v).le
  refine ⟨A, hA, ?_, v, T, hT, ?_⟩
  · intro i U hU
    have h := hmax (i,U) (mem_filter.mpr ⟨mem_univ _, hU⟩)
    change (loss Q i U / height D U + positive Q i) / φ i ≤ A at h
    have h' := (div_le_iff₀ (hφ i)).mp h
    rw [mul_comm]
    exact (div_le_iff₀ (height_pos hD U)).mp (le_sub_iff_add_le.mpr h')
  · rw [mul_comm]
    exact (div_eq_iff (height_pos hD T).ne').mp (eq_sub_of_add_eq hEq)

lemma Upper.positive_le (h : Upper Q D φ M) (hD : 0 < D) (i : V) :
    positive Q i ≤ M * φ i := by
  have h' := h i ∅ (empty_subset _)
  have he : loss Q i ∅ = 0 := by simp [loss]
  rw [he] at h'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' (height_pos hD _))

/-- The manuscript's diagonal estimate with an explicit weighted residual. -/
lemma Upper.diagonal_le (h : Upper Q D φ M) (hD : 0 < D)
    (hd : ∀ i, ((N i).card : ℝ) ≤ D) (hs : ∀ i, negative Q i ⊆ N i)
    (hr : ∀ i, (∑ j, Q i j) ≤ δ * φ i)
    (i : V) (hq : 0 ≤ Q i i) :
    Q i i + 2 * positive Q i ≤ (M + δ) * φ i := by
  have hc : ((negative Q i).card : ℝ) ≤ D :=
    le_trans (Nat.cast_le.mpr (card_le_card (hs i))) (hd i)
  have hheight : height D (negative Q i) ≤ 1 := by
    have h1 := (div_le_iff₀ hD).mpr (show ((negative Q i).card : ℝ) ≤ 1 * D by
      simpa using hc)
    unfold height
    linarith only [h1]
  have hm := mul_le_mul_of_nonneg_right hheight
    (sub_nonneg.mpr (h.positive_le hD i))
  linarith only [h i (negative Q i) (by exact fun _ ht => ht), hm, hr i, row_identity i hq]

/-- Taking only the negative neighbors outside T in the maximum cancels
the positive terms at i. -/
lemma Upper.cancel (h : Upper Q D φ M) (hD : 0 < D)
    (hd : ∀ i, ((N i).card : ℝ) ≤ D) (hs : ∀ i, negative Q i ⊆ N i)
    (hr : ∀ i, (∑ j, Q i j) ≤ δ * φ i)
    (i : V) (T : Finset V) :
    (∑ j ∈ T, Q i j) + weight N D T i * positive Q i ≤
      (weight N D T i * M + δ) * φ i := by
  have ht := h i (negative Q i \ T) sdiff_subset
  have hw := mul_le_mul_of_nonneg_right (outside_height hD hd hs i T)
    (sub_nonneg.mpr (h.positive_le hD i))
  linarith only [restricted_row_le (Q := Q) i T, hr i, ht, hw]

lemma Upper.energy_le (h : Upper Q D φ M) (hD : 0 < D)
    (hd : ∀ i, ((N i).card : ℝ) ≤ D) (hs : ∀ i, negative Q i ⊆ N i)
    (hr : ∀ i, (∑ j, Q i j) ≤ δ * φ i)
    (hδ : 0 ≤ δ) (hφ : ∀ i, 0 < φ i) (T : Finset V) :
    energy Q N D T ≤ (M + 2 * δ) * ∑ i ∈ T, weight N D T i * φ i := by
  unfold energy
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  apply le_trans (h.cancel hD hd hs hr i T)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hφ i).le
  linarith only [mul_le_mul_of_nonneg_left (weight_half_le hD hd i T) hδ]

/-- The local hypotheses on nonempty negative stars. In the manuscript
c is the nonnegative coefficient λᵥ(P_* + error). The second bound
is the scalar comparison *after* incorporating the palette estimate
and any scalar approximation errors into κ. -/
def StarBounds (Q : V → V → ℝ) (N : V → Finset V)
    (D : ℝ) (φ : V → ℝ) (κ : ℝ) : Prop :=
  ∀ v T, T ⊆ negative Q v → T.Nonempty → ∃ c : ℝ, 0 ≤ c ∧
    loss Q v T ^ 2 ≤ Q v v * c * energy Q N D T ∧
    c * (∑ i ∈ T, weight N D T i * φ i) ≤ κ * height D T ^ 2 * φ v

lemma StarBounds.including_empty (b : StarBounds Q N D φ κ)
    (hκ : 0 < κ) (hφ : ∀ i, 0 < φ i) (v : V) (T : Finset V) (hT : T ⊆ negative Q v) :
    ∃ c : ℝ, 0 ≤ c ∧ loss Q v T ^ 2 ≤ Q v v * c * energy Q N D T ∧
    c * (∑ i ∈ T, weight N D T i * φ i) ≤ κ * height D T ^ 2 * φ v := by
  by_cases hn : T.Nonempty
  · exact b v T hT hn
  · rw [not_nonempty_iff_eq_empty.mp hn]
    refine ⟨0, le_refl _, ?_, ?_⟩
    · simp [loss]
    · rw [zero_mul]
      exact mul_nonneg (mul_nonneg hκ.le (sq_nonneg _)) (hφ v).le

/-- An exact scalar replacement for division by the maximizing loss.
The identity underlying the estimate is
(A - P)² - (A + E - 2P)B = (A - P - B)² + B(A - E - B). -/
lemma completed_square {A E P B : ℝ} (hB : 0 < B)
    (h : (A - P) ^ 2 ≤ (A + E - 2 * P) * B) : A ≤ E + B := by
  apply (mul_le_mul_iff_right₀ hB).mp
  linarith only [h, sq_nonneg (A - P - B)]

lemma max_score_bound (hD : 0 < D) (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (hs : ∀ i, negative Q i ⊆ N i) (hφ : ∀ i, 0 < φ i)
    (hδ : 0 ≤ δ) (hr : ∀ i, (∑ j, Q i j) ≤ δ * φ i)
    (hκ : 0 < κ) (b : StarBounds Q N D φ κ)
    (hM : 0 ≤ M) (h : Upper Q D φ M)
    (v : V) (hq : 0 ≤ Q v v) (T : Finset V) (hT : T ⊆ negative Q v)
    (heq : loss Q v T = height D T * (M * φ v - positive Q v)) :
    (1 - κ) * M ≤ (1 + 2 * κ) * δ := by
  by_cases hzero : M = 0
  · rw [hzero, mul_zero]
    positivity
  have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm hzero)
  have hsum : 0 < M + 2 * δ := by positivity
  have hB := mul_pos (mul_pos hκ hsum) (hφ v)
  obtain ⟨c, hc, hstar, hcert⟩ := b.including_empty hκ hφ v T hT
  have h1 : (M * φ v - positive Q v) ^ 2 ≤ Q v v * (κ * (M + 2 * δ) * φ v) := by
    apply (mul_le_mul_iff_right₀ (pow_pos (height_pos hD T) 2)).mp
    rw [← mul_pow, ← heq]
    calc
      loss Q v T ^ 2 ≤ Q v v * c * energy Q N D T := hstar
      _ ≤ Q v v * c * ((M + 2 * δ) * ∑ i ∈ T, weight N D T i * φ i) :=
        mul_le_mul_of_nonneg_left (h.energy_le hD hd hs hr hδ hφ T) (mul_nonneg hq hc)
      _ = (Q v v * (M + 2 * δ)) * (c * ∑ i ∈ T, weight N D T i * φ i) := by ring
      _ ≤ (Q v v * (M + 2 * δ)) * (κ * height D T ^ 2 * φ v) :=
        mul_le_mul_of_nonneg_left hcert (mul_nonneg hq hsum.le)
      _ = height D T ^ 2 * (Q v v * (κ * (M + 2 * δ) * φ v)) := by ring
  have h2 : Q v v ≤ M * φ v + δ * φ v - 2 * positive Q v := by
    linarith only [h.diagonal_le hD hd hs hr v hq]
  have h3 := completed_square hB (h1.trans (mul_le_mul_of_nonneg_right h2 hB.le))
  apply (mul_le_mul_iff_right₀ (hφ v)).mp
  linarith only [h3]

/-- Quantitative row estimate, uniform in the size of the matrix.
A weighted upper bound δφᵢ on all row sums forces each diagonal and
twice its off-diagonal positive mass to be bounded by
(2+κ)δφᵢ/(1-κ). -/
theorem weighted_row_bound (hD : 0 < D) (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (hs : ∀ i, negative Q i ⊆ N i) (hq : ∀ i, 0 ≤ Q i i)
    (hφ : ∀ i, 0 < φ i) (hδ : 0 ≤ δ)
    (hr : ∀ i, (∑ j, Q i j) ≤ δ * φ i)
    (hκ : 0 < κ) (hκ' : κ < 1) (b : StarBounds Q N D φ κ) (i : V) :
    (1 - κ) * (Q i i + 2 * positive Q i) ≤ (2 + κ) * δ * φ i := by
  obtain ⟨M, hM, h, v, T, hT, heq⟩ :=
    exists_max_star (Q := Q) i hD hφ
  have hu := max_score_bound hD hd hs hφ hδ hr hκ b hM h v (hq v) T hT heq
  have h1 := mul_le_mul_of_nonneg_left (h.diagonal_le hD hd hs hr i (hq i))
    (sub_nonneg.mpr hκ'.le)
  linarith only [h1, mul_le_mul_of_nonneg_right hu (hφ i).le]

/-- Exact specialization if the full local coefficients already satisfy
the nominal 999/1000 bound. For 999/1000 before uniform vanishing errors
one can instead use 1999/2000 in the general theorem above. -/
theorem row_bound_999 (hD : 0 < D) (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (hs : ∀ i, negative Q i ⊆ N i) (hq : ∀ i, 0 ≤ Q i i)
    (hφ : ∀ i, 0 < φ i) (hδ : 0 ≤ δ)
    (hr : ∀ i, (∑ j, Q i j) ≤ δ * φ i)
    (b : StarBounds Q N D φ (999 / 1000)) (i : V) :
    Q i i + 2 * positive Q i ≤ 2999 * δ * φ i := by
  have h := weighted_row_bound hD hd hs hq hφ hδ hr (by norm_num) (by norm_num) b i
  linarith only [h]

/-- The manuscript's hinge weight. -/
def paletteWeight (t : ℝ) : ℝ :=
  1 - t / 3 - 11 / 4 * max (t - 77 / 100) 0 ^ 2

lemma paletteWeight_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 / 2 ≤ paletteWeight t ∧ paletteWeight t ≤ 1 := by
  have h : max (t - 77 / 100) 0 ≤ 23 / 100 := max_le (by linarith) (by norm_num)
  have hs := mul_self_le_mul_self (le_max_right _ _) h
  unfold paletteWeight
  constructor
  · linarith only [ht', hs]
  · linarith only [ht, sq_nonneg (max (t - 77 / 100) 0)]

/-- Transfer to a pointwise maximum-norm estimate. The tested Poisson
source is used only through the diagonal witness and row identities.
The scalar margin is weakened by 1/2000 to accommodate uniform errors.
Here X denotes the image of H under the sum of covariance matrices. -/
theorem inverse_bound {H X t : V → ℝ} {C R : ℝ}
    (hD : 0 < D) (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (hs : ∀ i, negative Q i ⊆ N i) (hq : ∀ i, 0 ≤ Q i i)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hX : ∀ i, |X i| ≤ R)
    (hw : ∀ i, ∃ j, (H i) ^ 2 ≤ C * Q j j)
    (hr : ∀ i, (∑ j, Q i j) = H i * X i)
    (b : StarBounds Q N D (fun i => paletteWeight (t i)) (1999 / 2000))
    (i : V) : |H i| ≤ 11998 * C * R := by
  obtain ⟨v, _, hv⟩ := univ.exists_max_image (fun j => |H j|) ⟨i, mem_univ _⟩
  have hh : ∀ j, |H j| ≤ |H v| := fun j => hv j (mem_univ _)
  refine (hh i).trans ?_
  by_cases he : |H v| = 0
  · rw [he]
    positivity
  have hp : 0 < |H v| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm he)
  have hφ := fun j => paletteWeight_bounds (ht j) (ht' j)
  have hr' : ∀ j, (∑ k, Q j k) ≤ (2 * |H v| * R) * paletteWeight (t j) := by
    intro j
    rw [hr]
    calc
      H j * X j ≤ |H j * X j| := le_abs_self _
      _ = |H j| * |X j| := abs_mul _ _
      _ ≤ |H v| * R := mul_le_mul (hh j) (hX j) (abs_nonneg _) hp.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (hφ j).1 (mul_nonneg hp.le hR)]
  obtain ⟨j, hj⟩ := hw v
  have h := weighted_row_bound hD hd hs hq (fun j => lt_of_lt_of_le (by norm_num) (hφ j).1)
    (by positivity) hr' (by norm_num) (by norm_num) b j
  have hP : 0 ≤ positive Q j := sum_nonneg fun _ _ => le_max_right _ _
  have hq' : Q j j ≤ 11998 * |H v| * R := by
    linarith only [h, hP, mul_le_mul_of_nonneg_left (hφ j).2 (mul_nonneg hp.le hR)]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← sq, sq_abs]
  linarith only [hj, mul_le_mul_of_nonneg_left hq' hC]

/-- B_* in the scalar comparison of Section 6. -/
def paletteAverage (a y p z : ℝ) : ℝ :=
  1 - p / 3 - a * y / 2 * (1 - z / 3) -
    11 / 4 * y * (1 - a / 2) * max (z - 77 / 100) 0 ^ 2

/-- The supporting affine function of the squared hinge at z. -/
lemma hinge_support (t z : ℝ) :
    max (z - 77 / 100) 0 ^ 2 + 2 * max (z - 77 / 100) 0 * (t - z) ≤
      max (t - 77 / 100) 0 ^ 2 := by
  rcases le_total (z - 77 / 100) 0 with h | h
  · rw [max_eq_right h]
    linarith only [sq_nonneg (max (t - 77 / 100) 0)]
  · rw [max_eq_left h]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (t - 77 / 100) 0) h
    linarith only [h1, sq_nonneg (max (t - 77 / 100) 0 - (z - 77 / 100))]

/-- Pointwise tangent estimate, with d denoting d_T(i)/|T|. -/
lemma palette_tangent {a d : ℝ} (ha : a ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (t z : ℝ) :
    (1 - a * d / 2) * paletteWeight t ≤
      1 - (1 / 3) * t - (a / 2) * d + (a / 6) * (d * t) -
        (11 / 4 * (1 - a / 2)) *
          (max (z - 77 / 100) 0 ^ 2 * d +
            (2 * max (z - 77 / 100) 0) * (d * t - z * d)) := by
  have h1 := mul_le_mul_of_nonneg_left (hinge_support t z)
    (show 0 ≤ (1 - a / 2) * d from mul_nonneg (by linarith only [ha]) hd)
  have h2 := mul_le_mul_of_nonneg_right
    (show (1 - a / 2) * d ≤ 1 - a * d / 2 by linarith only [hd'])
    (sq_nonneg (max (t - 77 / 100) 0))
  unfold paletteWeight
  linarith only [h1, h2]

omit [Fintype V] [DecidableEq V] in
/-- The scalar domain and degree-weighted palette estimate. The hypotheses
on y,p,z are the three moment identities of Section 4 after multiplying
through by |T|. They cover the edge-free case y = 0 as well. -/
theorem palette_average {T : Finset V} {a y p z : ℝ} {t d : V → ℝ}
    (hT : T.Nonempty) (ha : a ≤ 1)
    (hd : ∀ i ∈ T, 0 ≤ d i) (hd' : ∀ i ∈ T, d i ≤ 1)
    (ht : ∀ i ∈ T, 0 ≤ t i) (ht' : ∀ i ∈ T, t i ≤ 1)
    (hy : ∑ i ∈ T, d i = T.card * y)
    (hp : ∑ i ∈ T, t i = T.card * p)
    (hz : ∑ i ∈ T, d i * t i = T.card * (y * z)) :
    y * z ≤ p ∧ p ≤ 1 - y + y * z ∧
    ∑ i ∈ T, (1 - a * d i / 2) * paletteWeight (t i) ≤
      T.card * paletteAverage a y p z := by
  have hm : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hT)
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hm).mp
    rw [← hz, ← hp]
    exact sum_le_sum fun i hi => mul_le_of_le_one_left (ht i hi) (hd' i hi)
  · apply (mul_le_mul_iff_right₀ hm).mp
    have h1 : ∑ i ∈ T, t i ≤ ∑ i ∈ T, (1 - d i + d i * t i) := by
      apply sum_le_sum
      intro i hi
      linarith only [mul_nonneg (sub_nonneg.mpr (hd' i hi)) (sub_nonneg.mpr (ht' i hi))]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hy, hp, hz] at h1
    linarith only [h1]
  · have h1 := sum_le_sum (s := T) fun i hi =>
      palette_tangent ha (hd i hi) (hd' i hi) (t i) z
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      hy, hp, hz] at h1
    refine le_trans h1 ?_
    unfold paletteAverage
    exact le_of_eq (by ring)

/-- Relative internal degree d_T(i)/|T|. -/
def localDegree (N : V → Finset V) (T : Finset V) (i : V) : ℝ :=
  ((N i ∩ T).card : ℝ) / T.card

/-- Convert the scalar comparison and star inequality into the precise
local hypotheses needed by the maximum argument. The scalar input only
needs to hold for y z ≤ p ≤ 1 - y + y z. -/
theorem starBounds_of_palette {t : V → ℝ}
    (hD : 0 < D) (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (hs : ∀ i, negative Q i ⊆ N i)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (h : ∀ v T, T ⊆ negative Q v → T.Nonempty →
      ∃ c y p z : ℝ, 0 ≤ c ∧
        loss Q v T ^ 2 ≤ Q v v * c * energy Q N D T ∧
        (∑ i ∈ T, localDegree N T i) = T.card * y ∧
        (∑ i ∈ T, t i) = T.card * p ∧
        (∑ i ∈ T, localDegree N T i * t i) = T.card * (y * z) ∧
        (y * z ≤ p → p ≤ 1 - y + y * z →
          c * (T.card * paletteAverage (T.card / D) y p z) ≤
            κ * height D T ^ 2 * paletteWeight (t v))) :
    StarBounds Q N D (fun i => paletteWeight (t i)) κ := by
  intro v T hsub hT
  obtain ⟨c, y, p, z, hc, hstar, hy, hp, hz, hcert⟩ := h v T hsub hT
  have hm : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hT)
  have ha : (T.card : ℝ) / D ≤ 1 := by
    have hm' : (T.card : ℝ) ≤ D :=
      le_trans (Nat.cast_le.mpr (card_le_card (hsub.trans (hs v)))) (hd v)
    exact (div_le_iff₀ hD).mpr (by simpa using hm')
  have h0 : ∀ i ∈ T, 0 ≤ localDegree N T i := by
    intro i _
    unfold localDegree
    positivity
  have h1 : ∀ i ∈ T, localDegree N T i ≤ 1 := by
    intro i _
    unfold localDegree
    rw [div_le_iff₀ hm, one_mul]
    exact Nat.cast_le.mpr (card_le_card inter_subset_right)
  obtain ⟨hl, hu, havg⟩ :=
    palette_average hT ha h0 h1 (fun i _ => ht i) (fun i _ => ht' i) hy hp hz
  refine ⟨c, hc, hstar, le_trans (mul_le_mul_of_nonneg_left ?_ hc) (hcert hl hu)⟩
  refine le_trans (le_of_eq (sum_congr rfl ?_)) havg
  intro i _
  unfold weight localDegree
  field_simp

end
end CountingColoring.Inverse
