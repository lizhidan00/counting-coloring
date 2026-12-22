module

public import CountingColoring.UniformResponses
public import CountingColoring.MeasuredTime

/-! # Counting proper colorings at q ≥ 1.44 D

The runnable estimator needs neither a solution supplied by the user
nor a bound on the first successful radius. The parameter 0 drops the
variable bit charge from the returned answer. The theorem accounts for
the same computation at its proved precision.
-/
@[expose] public section
namespace CountingColoring
open Complexity

/-- The algorithm for every graph of maximum degree at most D, with q>D. -/
def countColorings {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q) (ε : ℚ) (he : 0 < ε) : ℚ :=
  (Memo.execute G hd hq he 0).1

/-- The accuracy guarantee also holds below the range of the polynomial
work theorem, where the successful radius may depend on the graph. -/
theorem countColorings_correct {n D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q) (ε : ℚ) (he : 0 < ε) (he' : ε ≤ 1) :
    let Z := (solutions G (Adaptive.full n q)).card
    (Z : ℚ) ≤ countColorings G hd hq ε he ∧ countColorings G hd hq ε he ≤ (1+ε)*Z :=
  Memo.execute_correct G hd hq he he' 0

/-- Fixed-parameter polynomial work in the measured model of Memo.execute. -/
theorem polynomial_counting :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ q : ℕ, 36*D ≤ 25*q → Memo.PolynomialCounting D q := by
  obtain ⟨_,h⟩ := uniform_responses
  exact Memo.polynomial_of_responses h

/-- The graph, tolerance and encoding length vary after the constants
are fixed. The polynomial argument X is n + ceil(1/ε) + inputBits ε + 2.
The measured execution returns the same rational as countColorings. -/
theorem counting_colorings :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ q : ℕ, 36*D ≤ 25*q →
    ∃ (hq : D < q) (K a p : ℕ),
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hd : ∀ i, G.degree i ≤ D) (ε : ℚ) (he : 0 < ε), ε < 1 →
      let Z := (solutions G (Adaptive.full n q)).card
      let X := size n ε (inputBits ε)
      let b := Memo.precision n D q K he
      let Y := Memo.execute G hd hq he b
      let estimate := countColorings G hd hq ε he
      (Z : ℚ) ≤ estimate ∧ estimate ≤ (1+ε)*Z ∧
      Y.1 = estimate ∧ Y.2.1 ≤ K ∧ FM.Bits b estimate ∧
      b ≤ bitCoeff D q K * X^bitExp D q K ∧ Y.2.2 ≤ a*X^p := by
  obtain ⟨D₀,h⟩ := polynomial_counting
  refine ⟨D₀,?_⟩
  intro D hD q hq
  obtain ⟨hq',K,a,p,hp⟩ := h D hD q hq
  refine ⟨hq',K,a,p,?_⟩
  intro n G inst hd ε he he'
  obtain ⟨hi,hl,hu,heq,hb,hw,ht⟩ := hp G hd ε he he'
  unfold countColorings
  dsimp only
  rw [← heq]
  exact ⟨hl,hu,rfl,hi,hb,hw,ht⟩

end CountingColoring
