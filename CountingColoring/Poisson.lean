module

public import CountingColoring.Inverse
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Poisson equations and the row identity of Section 6

A single finite state type Ω may be the disjoint union of the configuration
spaces of all colors, with μ equal to each layer's original probability
mass. We never divide by the number of layers. Xᵢ is the centered occupancy
in each layer, zero on layers that do not contain i. Its Gram matrix is
the sum of the layer covariance matrices.

Self-adjoint site operators, the Poisson equation and the local estimates
are hypotheses. At a nonedge, commutation and scaled idempotence give an
exact mixed-energy identity without enumerating conditional fibers.
-/

@[expose] public section

namespace CountingColoring.Poisson

open Finset

noncomputable section

variable {V Ω : Type*} [Fintype Ω]

/-- Bilinear pairing with the original masses, without normalization. -/
def pair (μ f g : Ω → ℝ) : ℝ := ∑ x, μ x * f x * g x

/-- Gram matrix of a site-indexed family. -/
def gram (μ : Ω → ℝ) (Z : V → Ω → ℝ) (i j : V) : ℝ := pair μ (Z i) (Z j)

variable {μ : Ω → ℝ} {X : V → Ω → ℝ}
    {L : V → (Ω → ℝ) → Ω → ℝ} {u : Ω → ℝ} {H : V → ℝ}

lemma pair_comm (μ f g : Ω → ℝ) : pair μ f g = pair μ g f := by
  apply sum_congr rfl
  intro x _
  ring

lemma pair_nonneg (hμ : ∀ x, 0 ≤ μ x) (f : Ω → ℝ) : 0 ≤ pair μ f f := by
  apply sum_nonneg
  intro x _
  rw [mul_assoc]
  exact mul_nonneg (hμ x) (mul_self_nonneg _)

lemma pair_scale (μ f g : Ω → ℝ) (c : ℝ) :
    pair μ f (fun x => c * g x) = c * pair μ f g := by
  unfold pair
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

/-- Site updates applied to the Poisson solution. -/
def updates (L : V → (Ω → ℝ) → Ω → ℝ) (u : Ω → ℝ) (i : V) := L i u

/-- A positive generator convention is used throughout. -/
def SymmetricUpdates (μ : Ω → ℝ) (L : V → (Ω → ℝ) → Ω → ℝ) : Prop :=
  ∀ i f g, pair μ (L i f) g = pair μ f (L i g)

/-- For the birth-death generator on independent sets, s i = 1 + λᵢ.
The same identity holds on a layer where the update vanishes. -/
def ScaledProjections (L : V → (Ω → ℝ) → Ω → ℝ) (s : V → ℝ) : Prop :=
  ∀ i f, L i (L i f) = fun x => s i * L i f x

/-- The nonedge product is a squared mixed difference in the weighted
pairing, up to the two single-site rates. -/
theorem mixed_energy {s : V → ℝ} (hs : SymmetricUpdates μ L)
    (hproj : ScaledProjections L s) (i j : V)
    (hcomm : L i (L j u) = L j (L i u)) :
    pair μ (L i (L j u)) (L i (L j u)) =
      s i * (s j * gram μ (updates L u) i j) := by
  unfold gram updates
  rw [hs i, hproj i, pair_scale, hcomm, ← hs j, hproj j,
    pair_comm μ (fun x => s j * L j u x) (L i u), pair_scale]

variable [Fintype V]

/-- Here X already includes the subtraction of the layer means. -/
def Equation (L : V → (Ω → ℝ) → Ω → ℝ) (u : Ω → ℝ)
    (X : V → Ω → ℝ) (H : V → ℝ) : Prop :=
  ∀ x, (∑ i, L i u x) = ∑ i, H i * X i x

/-- Matrix-vector multiplication by the sum of the covariance matrices. -/
def covAction (μ : Ω → ℝ) (X : V → Ω → ℝ) (H : V → ℝ) (i : V) :=
  ∑ j, H j * gram μ X i j

omit [Fintype V] in
/-- Recover the ordinary covariance from a Gram entry in a normalized layer. -/
lemma centered_gram (hμ : ∑ x, μ x = 1) (Y : V → Ω → ℝ) (i j : V) :
    gram μ (fun k x => Y k x - ∑ y, μ y * Y k y) i j =
      (∑ x, μ x * Y i x * Y j x) - (∑ x, μ x * Y i x) * ∑ x, μ x * Y j x := by
  let a := ∑ x, μ x * Y i x
  let b := ∑ x, μ x * Y j x
  calc
    _ = ∑ x, (μ x * Y i x * Y j x - b * (μ x * Y i x) -
        a * (μ x * Y j x) + (a * b) * μ x) := by
      refine sum_congr rfl ?_
      intro x _
      dsimp [a, b]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
        ← mul_sum, ← mul_sum, hμ]
      dsimp [a, b]
      ring

/-- Splitting the disjoint union into layers produces the sum of the
actions (Aᶜ H)ᵢ used in the signed response estimate. -/
theorem covAction_layers {C : Type*} [Fintype C] {W : C → Type*}
    [∀ c, Fintype (W c)] (w : ∀ c, W c → ℝ) (Y : ∀ c, V → W c → ℝ)
    (H : V → ℝ) (i : V) :
    covAction (fun x : Sigma W => w x.1 x.2) (fun j x => Y x.1 j x.2) H i =
      ∑ c, covAction (w c) (Y c) H i := by
  unfold covAction gram pair
  simp_rw [Fintype.sum_sigma, mul_sum]
  exact sum_comm

/-- Testing the Poisson equation against a function f. -/
lemma test_equation (he : Equation L u X H) (μ f : Ω → ℝ) :
    (∑ j, pair μ f (L j u)) = ∑ j, H j * pair μ f (X j) := by
  unfold pair
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset V)) (t := (univ : Finset Ω))
    (f := fun j x => H j * (μ x * f x * X j x))]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, he x, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype V] in
lemma orthogonal (hs : SymmetricUpdates μ L)
    (hk : ∀ i j, i ≠ j → L i (X j) = 0) {i j : V} (hne : i ≠ j) (u : Ω → ℝ) :
    pair μ (L i u) (X j) = 0 := by
  rw [hs, hk i j hne]
  simp [pair]

/-- Testing against Xᵢ identifies a single response with (AH)ᵢ. -/
lemma response_eq (hs : SymmetricUpdates μ L)
    (hk : ∀ i j, i ≠ j → L i (X j) = 0)
    (he : Equation L u X H) (i : V) :
    pair μ (L i u) (X i) = covAction μ X H i := by
  unfold covAction gram
  rw [← test_equation he, sum_eq_single i]
  · exact pair_comm _ _ _
  · intro j _ hji
    rw [pair_comm]
    exact orthogonal hs hk hji u
  · simp

/-- The exact identity ∑ⱼ Qᵢⱼ = Hᵢ(AH)ᵢ. -/
theorem row_identity (hs : SymmetricUpdates μ L)
    (hk : ∀ i j, i ≠ j → L i (X j) = 0)
    (he : Equation L u X H) (i : V) :
    (∑ j, gram μ (updates L u) i j) = H i * covAction μ X H i := by
  unfold gram updates
  rw [test_equation he, sum_eq_single i]
  · rw [response_eq hs hk he]
  · intro j _ hji
    rw [orthogonal hs hk (Ne.symm hji) u, mul_zero]
  · simp

/-- Tested occupation mass bᵢ. In the hard-core application it is the
sum over layers of the single-site occupancy probabilities. -/
def mass (μ : Ω → ℝ) (L : V → (Ω → ℝ) → Ω → ℝ) (X : V → Ω → ℝ) (i : V) :=
  pair μ (L i (X i)) (X i)

/-- Testing the equation against the updated occupancy at i. -/
lemma test_source (hs : SymmetricUpdates μ L)
    (hk : ∀ i j, i ≠ j → L i (X j) = 0)
    (he : Equation L u X H) (i : V) :
    (∑ j, pair μ (L i (X i)) (L j u)) = H i * mass μ L X i := by
  rw [test_equation he, sum_eq_single i]
  · rfl
  · intro j _ hji
    rw [orthogonal hs hk (Ne.symm hji) (X i), mul_zero]
  · simp

/-- Local testing data. In Section 6 the radii rⱼ are the norms of Lⱼu.
The coefficient aᵢⱼ can be zero at nonedges, λᵢ√bⱼ at edges and
√((1+λᵢ)bᵢ) on the diagonal. Only a uniform row budget is needed. -/
def LocalTests (μ : Ω → ℝ) (L : V → (Ω → ℝ) → Ω → ℝ) (X : V → Ω → ℝ)
    (u : Ω → ℝ) (C : ℝ) : Prop :=
  (∀ i, 0 < mass μ L X i) ∧
  ∃ (r : V → ℝ) (a : V → V → ℝ),
    (∀ j, 0 ≤ r j) ∧
    (∀ j, r j ^ 2 = gram μ (updates L u) j j) ∧
    (∀ i j, 0 ≤ a i j) ∧
    (∀ i j, |pair μ (L i (X i)) (L j u)| ≤ a i j * r j) ∧
    (∀ i, (∑ j, a i j) ≤ C * mass μ L X i)

/-- Derive the diagonal witness from single-site tests, even if the
maximizing index differs from the tested index. -/
lemma diagonal_witness {C : ℝ} (hs : SymmetricUpdates μ L)
    (hk : ∀ i j, i ≠ j → L i (X j) = 0)
    (he : Equation L u X H) (htest : LocalTests μ L X u C) (i : V) :
    ∃ j, H i ^ 2 ≤ C ^ 2 * gram μ (updates L u) j j := by
  obtain ⟨hb, r, a, hr, hdiag, ha, hlocal, hbudget⟩ := htest
  obtain ⟨j, _, hj⟩ := univ.exists_max_image r ⟨i, mem_univ _⟩
  have bound : |H i| ≤ C * r j := by
    apply (mul_le_mul_iff_left₀ (hb i)).mp
    calc
      |H i| * mass μ L X i = |H i * mass μ L X i| := by
        rw [abs_mul, abs_of_pos (hb i)]
      _ = |∑ k, pair μ (L i (X i)) (L k u)| := by rw [test_source hs hk he]
      _ ≤ ∑ k, |pair μ (L i (X i)) (L k u)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, a i k * r j := sum_le_sum fun k hk' =>
        (hlocal i k).trans (mul_le_mul_of_nonneg_left (hj k hk') (ha i k))
      _ = (∑ k, a i k) * r j := (sum_mul _ _ _).symm
      _ ≤ (C * mass μ L X i) * r j := mul_le_mul_of_nonneg_right (hbudget i) (hr j)
      _ = C * r j * mass μ L X i := by ring
  refine ⟨j, ?_⟩
  rw [← hdiag j, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) bound 2

variable [DecidableEq V] {N : V → Finset V}

/-- Commuting site operators off the graph force all negative entries
of the Gram matrix to be supported on neighbors. -/
theorem negative_support {s : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hs : SymmetricUpdates μ L) (hproj : ScaledProjections L s) (hr : ∀ i, 0 < s i)
    (hcomm : ∀ i j, j ∉ N i → L i (L j u) = L j (L i u)) (i : V) :
    Inverse.negative (gram μ (updates L u)) i ⊆ N i := by
  intro j hj
  by_contra hnot
  have hneg := (mem_filter.mp hj).2
  have h := pair_nonneg hμ (L i (L j u))
  rw [mixed_energy hs hproj i j (hcomm i j hnot)] at h
  exact (not_lt_of_ge h)
    (mul_neg_of_pos_of_neg (hr i) (mul_neg_of_pos_of_neg (hr j) hneg))

/-- Conditional finite inverse theorem for the Gram matrix of centered
occupancies. The remaining analytic inputs include the local tests and
the star/small-scalar hypotheses of Section 6. -/
theorem covariance_inverse {D C R : ℝ} {s t : V → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hs : SymmetricUpdates μ L)
    (hproj : ScaledProjections L s) (hr : ∀ i, 0 < s i)
    (hk : ∀ i j, i ≠ j → L i (X j) = 0)
    (hcomm : ∀ i j, j ∉ N i → L i (L j u) = L j (L i u))
    (he : Equation L u X H) (htest : LocalTests μ L X u C)
    (hD : 0 < D) (hd : ∀ i, ((N i).card : ℝ) ≤ D)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (hstar : Inverse.StarBounds (gram μ (updates L u)) N D
      (fun i => Inverse.paletteWeight (t i)) (1999 / 2000))
    (hR : 0 ≤ R) (hres : ∀ i, |covAction μ X H i| ≤ R)
    (i : V) : |H i| ≤ 11998 * C ^ 2 * R := by
  exact Inverse.inverse_bound hD hd (negative_support hμ hs hproj hr hcomm)
    (fun j => pair_nonneg hμ (L j u)) ht ht' (sq_nonneg C) hR hres
    (diagonal_witness hs hk he htest) (row_identity hs hk he) hstar i

end
end CountingColoring.Poisson
