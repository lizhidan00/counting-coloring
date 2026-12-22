module

public import CountingColoring.UniformStar
public import CountingColoring.PaletteLower
public import CountingColoring.Reduction

/-! All graph-size-independent constants are chosen before the instance.
The factor ten in the intermediate response bound is removed by
induction on the total degree. -/
@[expose] public section
noncomputable section
namespace CountingColoring
open Cavity Complexity Transport

/-- One constant works simultaneously for all degrees beyond a fixed
threshold, every number of colors in the indicated range, all list
instances, and all Hamming-Lipschitz tests. -/
theorem uniform_inputs :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ q : ℕ, 36*D ≤ 25*q → q ≤ 2*D →
      400 ≤ D ∧ 1/(D:ℝ) ≤ threshold 400 ∧
      Inputs D q (10^20) 400 (threshold 400) := by
  have hc : (1:ℝ) ≤ 10^20 := by norm_num
  have ht : 0 < threshold 400 := by norm_num [threshold]
  have he : (3:ℝ) ≤ threshold 400 * (10*10^20) := by norm_num [threshold]
  obtain ⟨D₁,h₁⟩ := uniform_star hc ht he (palette_threshold hc)
  obtain ⟨D₂,h₂⟩ := exists_nat_ge (1/threshold 400)
  refine ⟨D₁+D₂+400,?_⟩
  intro D hd q hl hu
  have hD : 400 ≤ D := by omega
  have hd' : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hδ : 1/(D:ℝ) ≤ threshold 400 :=
    (div_le_iff₀ hd').mpr ((div_le_iff₀' ht).mp
      (h₂.trans (Nat.cast_le.mpr (by omega : D₂ ≤ D))))
  exact ⟨hD,hδ,LocalStar.inputs (D := D) (q := q) (h₁ D (by omega) q hl hu) hD hl hu hc hδ le_rfl⟩

theorem uniform_list_bound :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ q : ℕ, 36*D ≤ 25*q → q ≤ 2*D → ListBound D q (10^20) := by
  obtain ⟨D₀,h⟩ := uniform_inputs
  refine ⟨D₀,?_⟩
  intro D hd q hl hu
  obtain ⟨hD,hδ,hi⟩ := h D hd q hl hu
  exact list_bound hD hl hu (by norm_num) (by norm_num) hδ le_rfl hi

theorem local_estimates : ∃ D₀, LocalEstimates D₀ := by
  obtain ⟨D₀,h⟩ := uniform_inputs
  refine ⟨D₀,?_⟩
  intro D hd q hl hu
  obtain ⟨_,hδ,hi⟩ := h D hd q hl hu
  exact ⟨10^20,400,threshold 400,by norm_num,by norm_num,hδ,le_rfl,hi⟩

theorem uniform_responses : ∃ D₀, Responses D₀ := by
  obtain ⟨D₀,h⟩ := local_estimates
  exact ⟨max D₀ 400,h.responses⟩

/-- The degree enlargement in radius_of_responses removes the upper
restriction on q without changing the graph of the input problem. -/
theorem bounded_radius :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ q : ℕ, 36*D ≤ 25*q → ∃ K, Radius D q K := by
  obtain ⟨D₀,h⟩ := uniform_responses
  exact ⟨max D₀ 2,fun _ hd _ hq => radius_of_responses h hd hq⟩

end CountingColoring
