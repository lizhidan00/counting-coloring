module

public import CountingColoring.Shape
public import CountingColoring.HardCore

/-! Derivatives of the finite hard-core partition function and occupancy
along an arbitrary exponential change of the activities. -/

@[expose] public section
noncomputable section
namespace CountingColoring.HC
open Finset Palette Real Scalar
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (l h : V → ℝ)

def path (t : ℝ) (i : V) := l i * exp (t*h i)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem path_zero : path l h 0 = l := by ext i; simp [path]
omit [Fintype V] [DecidableEq V] in
theorem path_deriv (i : V) : HasDerivAt (fun t => path l h t i) (l i * h i) 0 := by
  simpa [path] using (((hasDerivAt_id' (0:ℝ)).mul_const (h i)).exp.const_mul (l i))

omit [DecidableRel G.Adj] in
section

omit [Fintype V] [DecidableEq V] in
theorem wt_path (I : Finset V) (t : ℝ) :
    wt G (path l h t) I = wt G l I * exp (t*∑ i ∈ I, h i) := by
  unfold wt path
  split
  · rw [prod_mul_distrib, Finset.mul_sum, exp_sum]
  rw [zero_mul]

theorem wt_deriv (I : Finset V) :
    HasDerivAt (fun t => wt G (path l h t) I) (wt G l I * weighted h X I) 0 := by
  have eq : weighted h X I = ∑ i ∈ I, h i := by
    simp [weighted,X]
  simp_rw [wt_path,eq]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (∑ i ∈ I, h i)).exp.const_mul (wt G l I))

def meanDir := ∑ i, p G l i * h i

theorem z_deriv (hl : ∀ i, 0 ≤ l i) :
    HasDerivAt (fun t => Z G (path l h t)) (Z G l * meanDir G l h) 0 := by
  have hz := Z_pos G l hl
  convert HasDerivAt.fun_sum (u := univ) (A := fun I t => wt G (path l h t) I)
    (A' := fun I => wt G l I * weighted h X I) (fun I _ => wt_deriv G l h I) using 1
  · rfl
  unfold meanDir p weighted
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro i _
  change Z G l * (wt G l I / Z G l * X i I * h i) = _
  field_simp

theorem weighted_center (I : Finset V) :
    weighted h (centered G l) I = weighted h X I - meanDir G l h := by
  simp [weighted,centered,meanDir,mul_sub,sum_sub_distrib,mul_comm]

theorem mu_deriv (hl : ∀ i, 0 ≤ l i) (I : Finset V) :
    HasDerivAt (fun t => μ G (path l h t) I)
      (μ G l I * weighted h (centered G l) I) 0 := by
  have hz := Z_pos G l hl
  have hd := (wt_deriv G l h I).fun_div (z_deriv G l h hl) (by rw [path_zero]; exact hz.ne')
  rw [path_zero] at hd
  rw [weighted_center]
  have eq : μ G l I * (weighted h X I - meanDir G l h) = (wt G l I * weighted h X I * Z G l - wt G l I * (Z G l * meanDir G l h)) / Z G l ^ 2 := by
    unfold μ
    field_simp
  rwa [eq]


theorem p_deriv (hl : ∀ i, 0 ≤ l i) (i : V) :
    HasDerivAt (fun t => p G (path l h t) i)
      (moment (μ G l) (weighted h (centered G l)) (X i)) 0 := by
  unfold p moment
  exact HasDerivAt.fun_sum (A := fun I t => μ G (path l h t) I * X i I)
    (fun I _ => (mu_deriv G l h hl I).mul_const _)

theorem variance_sum (hl : ∀ i, 0 ≤ l i) :
    ∑ i, moment (μ G l) (weighted h (centered G l)) (X i) * h i =
    moment (μ G l) (weighted h (centered G l)) (weighted h (centered G l)) := by
  let d := weighted h (centered G l)
  have hz : ∑ I, μ G l I * d I = 0 := by
    simp only [d,weighted,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    simp_rw [centered, ← mul_assoc, mul_comm _ (h i), mul_assoc, ← mul_sum, mul_sub,
      sum_sub_distrib, ← sum_mul, μ_sum G l hl, one_mul]
    simp [p]
  calc
    _ = ∑ I, μ G l I * d I * weighted h X I := by
      unfold moment
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro I _
      conv_rhs => rw [weighted, mul_sum]
      apply sum_congr rfl
      intro i _
      unfold d
      ring
    _ = _ := by
      change _ = ∑ I, μ G l I * d I * weighted h (centered G l) I
      simp_rw [weighted_center, mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero]

end

def speed (i : V) := l i*h i + ∑ j, w G l i j*h j

omit [DecidableEq V] in
theorem S_deriv (i : V) :
    HasDerivAt (fun t => S G (path l h t) i) (speed G l h i) 0 := by
  refine (path_deriv l h i).add (HasDerivAt.fun_sum (A := fun j t => w G (path l h t) i j)
    (A' := fun j => w G l i j * h j) ?_)
  intro j _
  by_cases e : G.Adj i j
  · simpa [w,e] using path_deriv l h j
  simpa [w,e] using hasDerivAt_const (0:ℝ) (0:ℝ)

omit [DecidableEq V] in
theorem S_nonneg (hl : ∀ i, 0 ≤ l i) (i : V) : 0 ≤ S G l i :=
  add_nonneg (hl i) (sum_nonneg fun j _ => by unfold w; split; exact hl j; exact le_rfl)

omit [DecidableEq V] in
theorem S_zero (hl : ∀ i, 0 ≤ l i) (i : V) (he : S G l i = 0) :
    ∀ t, S G (path l h t) i = 0 := by
  have hw (j : V) : 0 ≤ w G l i j := by unfold w; split; exact hl j; exact le_rfl
  unfold S at he ⊢
  have hn : 0 ≤ ∑ j, w G l i j := sum_nonneg fun j _ => hw j
  have hi : l i = 0 := by linarith [hl i]
  have hj (j : V) : w G l i j = 0 := by
    have ht := single_le_sum (s := univ) (f := w G l i) (fun j _ => hw j) (mem_univ j)
    linarith [hw j]
  intro t
  have ht (j : V) : w G (path l h t) i j = 0 := by
    by_cases e : G.Adj i j
    · have hj' : l j = 0 := by simpa [w,e] using hj j
      simp [w,e,path,hj']
    simp [w,e]
  simp [ht,path,hi]

omit [DecidableEq V] in
theorem shape_deriv (hl : ∀ i, 0 ≤ l i) (i : V) :
    HasDerivAt (fun t => f (S G (path l h t) i))
      (df (S G l i) * speed G l h i) 0 := by
  have hd := S_deriv G l h i
  rcases (S_nonneg G l hl i).eq_or_lt with he|hp
  · have eq := S_zero G l h hl i he.symm
    simp_rw [eq] at hd ⊢
    rw [hd.unique (hasDerivAt_const (0:ℝ) (0:ℝ)), mul_zero]
    exact hasDerivAt_const _ _
  have hp' := f_deriv (show 0 < S G (path l h 0) i by simpa using hp)
  simpa only [path_zero,Function.comp_def] using hp'.comp 0 hd

end CountingColoring.HC
