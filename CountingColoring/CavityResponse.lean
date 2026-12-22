module

public import CountingColoring.CavityTree

/-!
# From local tree data to the response contradiction

All estimates apply at finite D. In particular, the final criterion only
requires a one-step error δ below a threshold depending on the Poisson
diagonal-witness constant. No comparison of root responses, root
marginals or single-layer norm is included as a hypothesis.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Response Inverse

variable {V C : Type*} [Fintype V] [Fintype C]

/-- The admissible slots have exact synchronized trees. Missing slots
are padded by zero. Centering and probability normalization concern the
coloring law only. -/
structure Forest (D δ : ℝ) (K H : V → ℝ) (A : C → V → V → ℝ) (p π R : V → C → ℝ) : Prop where
  degree : 400 ≤ D
  error : 1/D ≤ δ
  colors : (Fintype.card C : ℝ) ≤ 2*D
  mass : ∀ i, ∑ c, p i c = 1
  center : ∀ i, ∑ c, p i c * R i c = 0
  slots : ∀ i c, (p i c = 0 ∧ π i c = 0 ∧ R i c = 0 ∧ layer A H i c = 0) ∨
    ∃ x y t : ℝ, p i c = prob D x ∧ π i c = prob D y ∧ layer A H i c = -(π i c * t) ∧
      Tree D δ K H K H i x y (R i c) t

variable {D δ J : ℝ} {K H : V → ℝ} {A : C → V → V → ℝ} {p π R : V → C → ℝ}

theorem Forest.comparison (h : Forest D δ K H A p π R) :
    Comparison A H p π R D (20000*δ) (160000000*δ) := by
  have hd : 0 < D := by linarith [h.degree]
  have he : 0 ≤ δ := (by positivity : 0 ≤ 1/D).trans h.error
  refine ⟨hd,h.colors,by positivity,by positivity,h.mass,?_,h.center,?_,?_,?_,?_⟩
  · intro i c
    rcases h.slots i c with H₀ | ⟨x,y,t,_,hy,_,_⟩
    · exact H₀.2.1.ge
    rw [hy]
    exact div_nonneg (sq_nonneg _) hd.le
  · intro i c
    rcases h.slots i c with H₀ | ⟨x,y,t,_,_,_,ht⟩
    · simp [H₀.2.2.1]
    exact (ht.root h.degree h.error).norm
  · intro i c hc
    rcases h.slots i c with H₀ | ⟨x,y,t,_,_,eq,_⟩
    · exact H₀.2.2.2
    simp [eq,hc]
  · intro i c
    rcases h.slots i c with H₀ | ⟨x,y,t,hx,hy,_,ht⟩
    · rw [H₀.1,H₀.2.1,sub_zero,abs_zero,mul_zero]
      positivity
    rw [hx,hy]
    exact (ht.transfer h.degree h.error).1
  · intro i c hc
    rcases h.slots i c with H₀ | ⟨x,y,t,_,_,eq,ht⟩
    · exact False.elim (hc.ne' H₀.2.1)
    rw [eq, neg_div, mul_div_cancel_left₀ _ hc.ne', ← sub_eq_add_neg]
    exact (ht.transfer h.degree h.error).2

theorem Forest.single (h : Forest D δ K H A p π R) : LayerBound A H π 1600 := by
  intro a ha hH i c hc
  rcases h.slots i c with H₀ | ⟨x,y,t,_,_,eq,ht⟩
  · exact False.elim (hc.ne' H₀.2.1)
  rw [eq, neg_div, mul_div_cancel_left₀ _ hc.ne', abs_neg]
  exact ht.single h.degree ha hH

def threshold (J : ℝ) := 1 / (10^17 * (J+1))

theorem small_error (hδ : 0 ≤ δ) (hJ : 0 ≤ J) (hs : δ ≤ threshold J) :
    160000000*δ + 1600*(11998*J*budget (20000*δ) (160000000*δ)) < 1/2 := by
  rw [threshold, le_div_iff₀ (by positivity)] at hs
  have hh : 40000*δ ≤ 1 := by linarith [mul_nonneg hδ hJ]
  have hb : budget (20000*δ) (160000000*δ) ≤ 321000000*δ := by
    unfold budget
    nlinarith
  linarith [mul_nonneg hδ hJ, mul_le_mul_of_nonneg_left hb hJ]

/-- Quantitative implication of the two analytic inputs. The star
bound and the Poisson-row conditions are listed explicitly. -/
theorem Forest.no_large [DecidableEq V] (h : Forest D δ K H A p π R)
    {Q : V → V → ℝ} {N : V → Finset V} {t : V → ℝ}
    (hd : ∀ i, ((N i).card:ℝ) ≤ D) (hs : ∀ i, negative Q i ⊆ N i)
    (hq : ∀ i, 0 ≤ Q i i) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (hJ : 0 ≤ J) (hw : ∀ i, ∃ j, (H i)^2 ≤ J * Q j j)
    (hr : ∀ i, (∑ j, Q i j) = H i * total A H i)
    (star : StarBounds Q N D (fun i => paletteWeight (t i)) (1999/2000))
    (small : δ ≤ threshold J) :
    ¬ ∃ i c, 0 < π i c ∧ 1/2 ≤ |R i c| := by
  have hd' : 0 < D := h.comparison.degree
  exact no_large_witness h.comparison hd hs hq ht ht' hJ hw hr star h.single
    (small_error ((by positivity : 0 ≤ 1/D).trans h.error) hJ small)

end CountingColoring.Cavity
