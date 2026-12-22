module

public import CountingColoring.Complexity
public import CountingColoring.Executable

/-! Specialization of the quantitative count and bit bounds to the
executable estimator. Work is accounted for by the tabulation model
of Complexity, independently of the compiler's evaluation strategy. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Complexity
open Adaptive

def ExecGuarantee (D q K : ℕ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q) (ε : ℚ) (hp : 0 < ε) (hu : ε ≤ 1),
    let b := inputBits ε
    let X := size n ε b
    let d := depthRat n D q hp
    let j := Exec.index G hd hq hp hu
    let Z := Exec.estimate G hd hq hp hu
    let legal := Greedy.witness_valid G hd hq
    j ≤ K ∧
    ((solutions G (full n q)).card : ℚ) ≤ Z ∧ Z ≤ (1+ε) * (solutions G (full n q)).card ∧
    FM.Bits (bitCoeff D q K * X^bitExp D q K) Z ∧
    work (unitCharges G q) legal d j ≤ costCoeff D q K 1 0 * X^costExp D q K 0 ∧
    ∀ (a p : ℕ) (w : Charges G q),
      w.bounded K d (a * width D q K n d ε b ^ p) →
      work w legal d j ≤ costCoeff D q K a p * X^costExp D q K p

theorem Guarantee.executable {D q K : ℕ} (h : Guarantee D q K) : ExecGuarantee D q K := by
  intro n G inst hd hq ε hp hu
  obtain ⟨hs,_,_,hb,hc,hw⟩ := h G hd hq (Greedy.witness_valid G hd hq) ε
    (Rat.cast_pos.mpr hp) (cast_le_one hu)
  obtain ⟨_,hl,hU⟩ := Exec.correct G hd hq hp hu
  refine ⟨?_,hl,hU,?_,?_,?_⟩
  · rwa [Exec.index_eq,searchIndex_eq]
  · rwa [Exec.estimate_eq,answer_eq]
  · rwa [Exec.index_eq,searchIndex_eq,depthRat_eq]
  rwa [Exec.index_eq,searchIndex_eq,depthRat_eq]

theorem executable_of_responses {D₀ : ℕ} (h : Responses D₀) :
    ∃ D₁ : ℕ, ∀ D ≥ D₁, ∀ q : ℕ, 36*D ≤ 25*q → D < q ∧ ∃ K, ExecGuarantee D q K := by
  obtain ⟨D₁,h₁⟩ := from_responses h
  refine ⟨D₁,?_⟩
  intro D hD q hq
  obtain ⟨hd,K,hK⟩ := h₁ D hD q hq
  exact ⟨hd,K,hK.executable⟩

end CountingColoring.Complexity
