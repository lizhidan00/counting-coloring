module

public import CountingColoring.Generator
public import CountingColoring.HardCoreFlow

/-! The cost and telescoping estimates for the deletion flow of a hard-core model. -/

@[expose] public section
noncomputable section
namespace CountingColoring.HC.Gen
open Finset Flow

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : V → ℝ)

lemma deletion_energy (u : Finset V → ℝ) (hl : ∀ i, 0 ≤ l i) :
    ∑ e : Edge G l, ρ e * (u (src e) - u (dst e))^2 =
      ∑ j, ∑ I, wt G l I * X j I * (delta j u I)^2 := by
  unfold ρ dst
  rw [edge_sum G l hl (fun I j => wt G l I * (u I - u (I.erase j))^2)
    (fun I _ hz => by simp [hz]),sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun I _ => ?_
  have he : ∑ j, wt G l I * X j I * (delta j u I)^2 =
      ∑ j, if j ∈ I then wt G l I * (u I - u (I.erase j))^2 else 0 := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ I <;> simp [X,hj,delta]
  rw [he, ← sum_filter]
  simp

/-- A local deletion estimate with zero activities allowed. -/
theorem deletion (u : Finset V → ℝ) (hl : ∀ i, 0 ≤ l i)
    {γ : ℝ} (hcap : ∑ i, l i ≤ 5/2) (hγ : 1/2 + 21*(∑ i, l i)/100 ≤ γ) :
    ∃ E : ℝ, 0 ≤ E ∧ (1+∑ i, l i)/Z G l + E/γ ≤ 3/2 ∧
      ((∑ I, μ G l I * u I) - u ∅)^2 ≤ E * ∑ j, ∑ I, wt G l I * X j I * (delta j u I)^2 := by
  refine ⟨_,sum_nonneg (fun (e : Edge G l) _ => div_nonneg (sq_nonneg (prob e))
    (show 0 < ρ e from e.property.2).le),cost G l hl hcap hγ,?_⟩
  rw [EmptySet.deletion_telescope (E := Edge G l) src dst ∅ prob (μ G l)
    u (Flow.balance G l hl),add_sub_cancel_left,← deletion_energy G l u hl]
  let f (e : Edge G l) := prob e / Real.sqrt (ρ e)
  let g (e : Edge G l) := Real.sqrt (ρ e) * (u (src e) - u (dst e))
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  have hp (e : Edge G l) : 0 < ρ e := e.property.2
  have he (e) : f e * g e = prob e * (u (src e) - u (dst e)) := by
    unfold f g; rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp e)).ne']
  simp only [he] at h
  simpa only [f,g,div_pow,mul_pow,fun e => Real.sq_sqrt (hp e).le] using h

end CountingColoring.HC.Gen
