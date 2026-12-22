module

public import CountingColoring.CountingTheorem
public import CountingColoring.RawWork

/-! # The FPTAS theorem with the intermediate arithmetic audit -/
@[expose] public section
namespace CountingColoring

/-- For sufficiently large fixed D and every fixed q ≥ 36D/25 the
deterministic count has one-sided relative error at most ε for every
finite simple input graph of degree at most D and rational 0 < ε < 1.
The work is polynomial in n, 1/ε and the binary length of ε in the
graph-query and rational arithmetic model of Memo.execute.
Memo.Audited includes the precision and size bounds for all attempts. -/
theorem fptas :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ q : ℕ, 36*D ≤ 25*q → Memo.Audited D q := by
  obtain ⟨_,h⟩ := uniform_responses
  exact Memo.audited_of_responses h

end CountingColoring
