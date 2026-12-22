module

public import CountingColoring.CavityList
public import CountingColoring.Estimator

/-! Quantifiers in the reduction from the remaining local, finite-graph
statements to the executable estimator. The width and work guarantees
are specified in Complexity.ExecGuarantee. -/
@[expose] public section
namespace CountingColoring
open Cavity Complexity

/-- For each degree bound only colors in the interval [36D/25,2D]
enter the analytic input. The size of an input graph never enters
the choice of the response constant or of the successful radius. -/
def LocalEstimates (D₀ : ℕ) : Prop :=
  ∀ D ≥ D₀, ∀ q : ℕ, 36*D ≤ 25*q → q ≤ 2*D →
    ∃ C J δ : ℝ, 1 ≤ C ∧ 0 ≤ J ∧ 1/(D:ℝ) ≤ δ ∧ δ ≤ threshold J ∧ Inputs D q C J δ

theorem LocalEstimates.responses {D₀ : ℕ} (h : LocalEstimates D₀) :
    Responses (max D₀ 400) := by
  intro D hD q hq hq'
  obtain ⟨C,J,δ,hC,hJ,hδ,he,hi⟩ := h D (by omega) q hq hq'
  exact ⟨C,by linarith,list_bound (by omega) hq hq' hC hJ hδ he hi⟩

theorem LocalEstimates.estimator {D₀ : ℕ} (h : LocalEstimates D₀) :
    ∃ D₁ : ℕ, ∀ D ≥ D₁, ∀ q : ℕ, 36*D ≤ 25*q → D < q ∧ ∃ K, ExecGuarantee D q K :=
  executable_of_responses h.responses

end CountingColoring
