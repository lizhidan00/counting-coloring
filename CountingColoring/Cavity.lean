module

public import CountingColoring.Response
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A quantitative cavity map for Section 3

The child variable is x = √(D p). Both marginal recursions have output
√(P/k), with P the probability of avoiding the child colors. The
coloring denominator is k = κ/D. For the hard-core model the exact
denominator is k = K - (1 - P)/D. In comparing the two updates one can
freeze this second denominator at its actual child vector.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset
variable {V : Type*} {D k l x y : ℝ} {S : Finset V} {X Y : V → ℝ}

def prob (D x : ℝ) := x^2 / D
def odds (D x : ℝ) := prob D x / (1 - prob D x)
def coeff (D z x : ℝ) := z*x / (D - x^2)
def avoid (D : ℝ) (S : Finset V) (X : V → ℝ) := ∏ j ∈ S, (1 - prob D (X j))
def update (D k : ℝ) (S : Finset V) (X : V → ℝ) := √(avoid D S X / k)

def Box (S : Finset V) (X : V → ℝ) : Prop := ∀ j ∈ S, 0 ≤ X j ∧ X j ≤ 2

lemma prob_bound (hd : 400 ≤ D) (hx : 0 ≤ x ∧ x ≤ 2) :
    0 ≤ prob D x ∧ prob D x ≤ 1/100 := by
  have hD : 0 < D := by linarith
  unfold prob
  exact ⟨by positivity, (div_le_iff₀ hD).mpr (by nlinarith [hx.1,hx.2])⟩

lemma avoid_pos (hd : 400 ≤ D) (hx : Box S X) : 0 < avoid D S X :=
  prod_pos fun j hj => sub_pos.mpr ((prob_bound hd (hx j hj)).2.trans_lt (by norm_num))

lemma avoid_le (hd : 400 ≤ D) (hx : Box S X) : avoid D S X ≤ 1 := by
  unfold avoid
  conv_rhs => rw [← Finset.prod_const_one (s := S) (M := ℝ)]
  apply prod_le_prod₀
  · intro j hj
    linarith [(prob_bound hd (hx j hj)).2]
  · intro j hj
    linarith [(prob_bound hd (hx j hj)).1]

private lemma exp_lower (hd : 400 ≤ D) (hx : 0 ≤ x ∧ x ≤ 2) :
    Real.exp (-(5 / D)) ≤ 1 - prob D x := by
  have hD : 0 < D := by linarith
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have hp : 0 ≤ 1 - prob D x := by linarith [(prob_bound hd hx).2]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (5/D)) hp)
  have h : prob D x ≤ 4 / D :=
    div_le_div_of_nonneg_right (by nlinarith [hx.1,hx.2]) hD.le
  apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (by positivity))
  field_simp
  linarith

lemma avoid_lower (hd : 400 ≤ D) (hs : (S.card:ℝ) ≤ D) (hx : Box S X) :
    1/243 ≤ avoid D S X := by
  have hD : 0 < D := by linarith
  have he : Real.exp 5 ≤ 243 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 3 from
      by linarith [Real.exp_one_lt_d9]) 5
    rw [← Real.exp_natCast_mul] at h
    norm_num at h
    exact h
  calc
    _ ≤ Real.exp (-5) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) he
    _ ≤ Real.exp (∑ _j ∈ S, -(5 / D)) := by
      rw [Real.exp_le_exp, sum_const, nsmul_eq_mul, mul_neg, neg_le_neg_iff,
        ← mul_div_assoc, div_le_iff₀ hD]
      linarith
    _ ≤ _ := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun j hj => exp_lower hd (hx j hj))

lemma update_box (hd : 400 ≤ D) (hs : (S.card:ℝ) ≤ D)
    (hk : 3/7 ≤ k ∧ k ≤ 4) (hx : Box S X) :
    1/32 ≤ update D k S X ∧ update D k S X ≤ 2 := by
  have hk' : 0 < k := by linarith [hk.1]
  have h := avoid_pos hd hx
  unfold update
  rw [Real.le_sqrt (by norm_num) (by positivity), Real.sqrt_le_left (by norm_num),
    le_div_iff₀ hk', div_le_iff₀ hk']
  constructor
  · linarith [hk.2, avoid_lower hd hs hx]
  · linarith [hk.1, avoid_le hd hx]

lemma row (hd : 400 ≤ D) (hs : (S.card:ℝ) ≤ D)
    (hk : 3/7 ≤ k) (hx : Box S X) :
    (∑ j ∈ S, coeff D (update D k S X) (X j)) ≤ 24/25 := by
  have hD : 0 < D := by linarith
  have hK : 0 < k := by linarith
  have hu : 0 ≤ update D k S X := Real.sqrt_nonneg _
  have hA : 0 < avoid D S X := avoid_pos hd hx
  have hp (j : V) : 0 ≤ prob D (X j) := div_nonneg (sq_nonneg _) hD.le
  have hθ : (S.card:ℝ) / (Real.exp 1 * (k * D)) ≤ (19/20)^2 := by
    rw [div_le_iff₀ (by positivity)]
    apply hs.trans
    rw [← mul_assoc, ← mul_assoc]
    apply le_mul_of_one_le_left hD.le
    nlinarith [Real.exp_one_gt_d9]
  have ht := Response.sqrt_row S hp (fun j hj => (prob_bound hd (hx j hj)).2)
    (by norm_num) (show 0 < k*D by positivity)
    (v := prob D (update D k S X)) (by
      unfold prob update
      rw [Real.sq_sqrt (by positivity), div_div]
      rfl) (by norm_num) hθ
  apply le_trans _ (ht.trans (by norm_num))
  apply sum_le_sum
  intro j hj
  have eq : prob D (update D k S X) * prob D (X j) = (update D k S X * X j / D)^2 := by
    unfold prob
    ring
  rw [eq, Real.sqrt_sq (div_nonneg (mul_nonneg hu (hx j hj).1) hD.le)]
  have hy : 0 < 1 - prob D (X j) := by linarith [(prob_bound hd (hx j hj)).2]
  have hy' : 0 < D - X j ^ 2 := by nlinarith [(hx j hj).1, (hx j hj).2]
  unfold coeff prob at *
  apply le_of_eq
  field_simp

lemma coeff_nonneg (hd : 400 ≤ D) (hx : 0 ≤ x ∧ x ≤ 2) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ coeff D z x := div_nonneg (mul_nonneg hz hx.1) (by nlinarith [hx.1, hx.2])

lemma coeff_eq (hd : 400 ≤ D) (hx : 0 ≤ x ∧ x ≤ 2) (z : ℝ) :
    coeff D z x * x = z * odds D x := by
  have hD : 0 < D := by linarith
  have hy : 0 < 1 - prob D x := by linarith [(prob_bound hd hx).2]
  have hy' : 0 < D - x ^ 2 := by nlinarith [hx.1, hx.2]
  unfold coeff odds prob
  unfold prob at hy
  field_simp

def interpolate (X Y : V → ℝ) (t : ℝ) (j : V) := X j + t*(Y j - X j)

lemma box_interpolate (hx : Box S X) (hy : Box S Y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Box S (interpolate X Y t) := by
  intro j hj
  have hx' := hx j hj
  have hy' := hy j hj
  unfold interpolate
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hx'.1, mul_nonneg ht.1 hy'.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx'.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hy'.2)]

lemma update_deriv (hd : 400 ≤ D) (hk : 3/7 ≤ k) (hx : Box S X) (hy : Box S Y)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun u => update D k S (interpolate X Y u))
      (∑ j ∈ S, coeff D (update D k S (interpolate X Y t))
        (interpolate X Y t j) * (X j - Y j)) t := by
  classical
  let W := interpolate X Y t
  let f (j : V) (u : ℝ) := 1 - prob D (interpolate X Y u j)
  have hf (j : V) (_ : j ∈ S) : HasDerivAt (f j) (2 * W j * (X j - Y j) / D) t := by
    have hi : HasDerivAt (fun u => interpolate X Y u j) (Y j - X j) t := by
      simpa [interpolate] using (((hasDerivAt_id' t).mul_const (Y j - X j)).const_add (X j))
    unfold f prob
    convert (((hi.fun_pow 2).div_const D).const_sub 1) using 1
    dsimp [W]
    ring
  have hw : Box S W := box_interpolate hx hy ht
  have hD : 0 < D := by linarith
  have hK : 0 < k := by linarith
  have hp := avoid_pos hd hw
  have hu : 0 < update D k S W := Real.sqrt_pos.mpr (div_pos hp hK)
  have he : (update D k S W)^2 = avoid D S W / k := Real.sq_sqrt (by positivity)
  have h := (((HasDerivAt.fun_finsetProd hf).div_const k).sqrt (div_pos hp hK).ne')
  convert h using 1
  · rfl
  rw [sum_div, sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' : 0 < D - (W j)^2 := by nlinarith [(hw j hj).1, (hw j hj).2]
  have hjp : 0 < f j t := by
    change 0 < 1 - prob D (W j)
    linarith [(prob_bound hd (hw j hj)).2]
  have hprod : ∏ i ∈ S.erase j, f i t = avoid D S W / f j t :=
    (eq_div_iff hjp.ne').mpr (prod_erase_mul _ (fun i => f i t) hj)
  rw [hprod, smul_eq_mul]
  change coeff D (update D k S W) (W j) * (X j - Y j) =
    avoid D S W / (1 - prob D (W j)) * (2 * W j * (X j - Y j) / D) / k / (2 * update D k S W)
  have hp' : 0 < 1 - (W j)^2/D := hjp
  have he' : avoid D S W = (update D k S W)^2 * k := by rw [he, div_mul_cancel₀ _ hK.ne']
  rw [he']
  unfold coeff prob
  field_simp

/-- The map with frozen denominator is 24/25-Lipschitz in the maximum
norm. The mean-value argument is along the simultaneous child segment. -/
theorem contraction (hd : 400 ≤ D) (hs : (S.card:ℝ) ≤ D)
    (hk : 3/7 ≤ k) (hx : Box S X) (hy : Box S Y) {e : ℝ} (he : 0 ≤ e)
    (hc : ∀ j ∈ S, |X j - Y j| ≤ e) :
    |update D k S X - update D k S Y| ≤ 24/25 * e := by
  let f (u : ℝ) := update D k S (interpolate X Y u)
  let f' (u : ℝ) := ∑ j ∈ S, coeff D (f u) (interpolate X Y u j) * (X j - Y j)
  have hf : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f' t) t := update_deriv hd hk hx hy
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Set.Ioo_subset_Icc_self ht))
  have h0 : interpolate X Y 0 = X := by ext i; simp [interpolate]
  have h1 : interpolate X Y 1 = Y := by ext i; simp [interpolate]
  rw [sub_zero, div_one, show f 0 = update D k S X by simp [f,h0],
    show f 1 = update D k S Y by simp [f,h1]] at heq
  rw [abs_sub_comm, ← heq]
  have hw := box_interpolate hx hy (Set.Ioo_subset_Icc_self ht)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (row hd hs hk hw) he)
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have hn := coeff_nonneg hd (hw j hj) (show 0 ≤ f t from Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hc j hj) hn

theorem parameter_error (hd : 400 ≤ D) (hk : 3/7 ≤ k) (hl : 3/7 ≤ l) (hx : Box S X) :
    |update D k S X - update D l S X| ≤ 4 * |k - l| := by
  have hK : 0 < k := by linarith
  have hL : 0 < l := by linarith
  have hp := avoid_pos hd hx
  have h₁ : 1/2 ≤ √k := (Real.le_sqrt (by norm_num) hK.le).mpr (by linarith)
  have h₂ : 1/2 ≤ √l := (Real.le_sqrt (by norm_num) hL.le).mpr (by linarith)
  have hm : 1/4 ≤ √k*√l := by nlinarith
  have hm' : 1/4 ≤ √k * √l * (√k + √l) := by nlinarith
  have he : (update D k S X - update D l S X) * (√k * √l * (√k + √l)) =
      √(avoid D S X) * (l-k) := by
    unfold update
    rw [Real.sqrt_div hp.le, Real.sqrt_div hp.le]
    field_simp
    ring_nf
    simp [Real.sq_sqrt hK.le,Real.sq_sqrt hL.le]
  have hh := congrArg abs he
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ √k * √l * (√k + √l)),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm l] at hh
  have hu : √(avoid D S X) ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [avoid_le hd hx])
  nlinarith [mul_le_mul_of_nonneg_left hm' (abs_nonneg (update D k S X - update D l S X)),
    mul_le_of_le_one_left (abs_nonneg (k-l)) hu]

end CountingColoring.Cavity
