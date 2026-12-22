module

public import CountingColoring.CavityStar
public import CountingColoring.IndepTail

/-! Bounding ordered nonedge mass using the three star averages.
The diagonal can be retained for an upper bound. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Pairs
open Finset Inverse Scalar
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (T : Sites n) {w : Fin n → ℝ} {y p z : ℝ}

theorem weighted (hT : T.Nonempty) (w : Fin n → ℝ) :
    (∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then w i else 0) =
    T.card * ∑ i ∈ T, localDegree (fun i => G.neighborFinset i) T i * w i := by
  have ht : (T.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hT).ne'
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have e : T.filter (G.Adj i) = G.neighborFinset i ∩ T := by
    ext j; simp [and_comm]
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,localDegree,← mul_assoc,mul_div_cancel₀ _ ht]

theorem lower (hT : T.Nonempty) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (dy : ∑ i ∈ T, localDegree (fun i => G.neighborFinset i) T i = T.card * y)
    (dz : ∑ i ∈ T, localDegree (fun i => G.neighborFinset i) T i * w i = T.card * (y*z)) :
    (T.card : ℝ)^2 * (y * max (2*z-1) 0) ≤
      ∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then w i * w j else 0 := by
  rcases le_total (2*z-1) 0 with hz | hz
  · rw [max_eq_right hz,mul_zero,mul_zero]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      ite_nonneg (mul_nonneg (hw i).1 (hw j).1) le_rfl
  have h₁ := weighted G T hT w
  rw [dz] at h₁
  have h₂ : (∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then w j else 0) = T.card * (T.card * (y*z)) := by
    rw [sum_comm,← h₁]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [G.adj_comm (v := j)]
  have h₃ := weighted G T hT (fun _ => 1)
  simp only [mul_one,dy] at h₃
  rw [max_eq_left hz]
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, ((if G.Adj i j then w i else 0) +
        (if G.Adj i j then w j else 0) - (if G.Adj i j then (1:ℝ) else 0)) := by
      simp only [sum_sub_distrib,sum_add_distrib,h₁,h₂,h₃]; ring
    _ ≤ _ := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hw i).2) (sub_nonneg.mpr (hw j).2)]
      simp

theorem nonedge (hT : T.Nonempty) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (dy : ∑ i ∈ T, localDegree (fun i => G.neighborFinset i) T i = T.card * y)
    (dp : ∑ i ∈ T, w i = T.card * p)
    (dz : ∑ i ∈ T, localDegree (fun i => G.neighborFinset i) T i * w i = T.card * (y*z)) :
    (∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then 0 else w i * w j) ≤
      (T.card:ℝ)^2 * max (p^2 - y * max (2*z-1) 0) 0 := by
  have h : (∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then w i * w j else 0) +
      (∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then 0 else w i * w j) = (T.card*p)^2 := by
    rw [← dp,pow_two,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro j _
    split <;> simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
  linarith only [h,lower G T hT hw dy dz]

theorem scaled {l : Fin n → ℝ} {b : ℝ} (hl : ∀ i, 0 ≤ l i)
    (hz : ∀ i ∉ T, l i = 0) (hu : ∀ i, l i ≤ b * w i) :
    (∑ i, ∑ j, if G.Adj i j then 0 else l i * l j) ≤
      b^2 * ∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then 0 else w i * w j := by
  rw [← sum_subset (subset_univ T) (fun i _ hi => by simp [hz i hi]),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_subset (subset_univ T) (fun j _ hj => by simp [hz j hj]),mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · simp
  exact (mul_le_mul (hu i) (hu j) (hl j) ((hl i).trans (hu i))).trans_eq (by ring)

end CountingColoring.Cavity.Pairs
