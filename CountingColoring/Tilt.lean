module

public import CountingColoring.CavityProjection

/-! Quantitative expansion of the inverse-availability tilt. The observable
is projected onto the neighbors before using the second moment. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Tilt
open Finset Transport Moments
variable {Ω : Type} {s : Finset Ω} {k : Ω → ℝ} {t A D m : ℝ}

theorem gap (hs : s.Nonempty) (hD : 0 < D) (ht : 0 ≤ t)
    (hk : ∀ x, D/3 ≤ k x) (hm : m = avg s k)
    (he : avg s (fun x => t / k x) = 1)
    (hv : avg s (fun x => (k x - m)^2) ≤ D*A^2) :
    0 ≤ m-t ∧ m-t ≤ 3*A^2 := by
  have hm' : 0 < m := lt_of_lt_of_le (show 0 < D/3 by positivity)
    ((avg_const hs _).symm.le.trans ((avg_mono fun x _ => hk x).trans hm.symm.le))
  let r := fun x => (k x-m)^2/k x
  have hr : 0 ≤ avg s r := (avg_const hs _).symm.le.trans
    (avg_mono fun x _ => div_nonneg (sq_nonneg _) ((by positivity : 0 ≤ D/3).trans (hk x)))
  have hu : avg s r ≤ 3*A^2 := by
    calc
      _ ≤ avg s (fun x => 3/D * (k x-m)^2) := by
        apply avg_mono; intro x _
        have hp : 0 < k x := by linarith [hk x]
        unfold r
        field_simp
        nlinarith only [mul_nonneg (show 0 ≤ 3*k x-D by linarith [hk x]) (sq_nonneg (k x-m))]
      _ ≤ _ := by rw [avg_mul]; field_simp; linarith
  have h : t * avg s r = m*(m-t) := by
    calc
      _ = avg s (fun x => (t * k x - 2*t*m) + m^2 * (t / k x)) := by
        rw [← avg_mul]
        apply avg_congr; intro x _
        have hp : 0 < k x := by linarith [hk x]
        unfold r
        field_simp
        ring
      _ = _ := by rw [avg_add,avg_sub,avg_mul,avg_const hs,avg_mul,he,← hm]; ring
  have ht' : 0 ≤ m-t := by
    apply nonneg_of_mul_nonneg_right _ hm'
    rw [← h]; exact mul_nonneg ht hr
  refine ⟨ht',(mul_le_mul_iff_right₀ hm').mp ?_⟩
  rw [← h]
  exact mul_le_mul (by linarith) hu hr hm'.le

def err (t m x : ℝ) := 1 - t/x - (x-m)/m

theorem square {x : ℝ} (hD : 0 < D) (hk : D/3 ≤ x) (hm : D/3 ≤ m)
    (h : 0 ≤ m-t ∧ m-t ≤ 3*A^2) :
    err t m x ^2 ≤ 162*A^4/D^2 + 162/D^4*(x-m)^4 := by
  have hx : 0 < x := by linarith
  have hm' : 0 < m := by linarith
  have he : err t m x = (m-t)/x - (x-m)^2/(x*m) := by
    unfold err; field_simp; ring
  have h₁ : (m-t)/x ≤ 9*A^2/D := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h.2 hD.le,
      mul_le_mul_of_nonneg_right hk (sq_nonneg A)]
  have h₂ : (x-m)^2/(x*m) ≤ 9*(x-m)^2/D^2 := by
    have hxm : D^2 ≤ 9*x*m := by nlinarith [mul_le_mul hk hm (by positivity) hx.le]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hxm (sq_nonneg (x-m))]
  rw [he]
  have hy := pow_le_pow_left₀ (div_nonneg h.1 hx.le) h₁ 2
  have hz := pow_le_pow_left₀ (show 0 ≤ (x-m)^2/(x*m) by positivity) h₂ 2
  have e₁ : 162*A^4/D^2 = 2*(9*A^2/D)^2 := by ring
  have e₂ : 162/D^4*(x-m)^4 = 2*(9*(x-m)^2/D^2)^2 := by ring
  rw [e₁,e₂]
  nlinarith only [hy,hz,sq_nonneg ((m-t)/x + (x-m)^2/(x*m))]

theorem product (hs : s.Nonempty) (hD : 0 < D) (ha : 0 < A)
    (hb : 810*A^6 ≤ D) (hk : ∀ x, D/3 ≤ k x) (hm : D/3 ≤ m)
    (h : 0 ≤ m-t ∧ m-t ≤ 3*A^2) (hv : avg s (fun x => (k x-m)^4) ≤ 4*D^2*A^4)
    {Y : Ω → ℝ} (hy : avg s (fun x => Y x ^2) ≤ D*A^2) :
    |avg s (fun x => err t m (k x) * Y x)| ≤ 2 := by
  have hp : 0 < D*A^2 := by positivity
  have he : avg s (fun x => err t m (k x)^2) ≤ 810*A^4/D^2 := by
    refine (avg_mono fun x _ => square hD (hk x) hm h).trans ?_
    rw [avg_add,avg_const hs,avg_mul]
    field_simp
    linarith only [hv]
  apply (abs_avg_le _ _).trans
  calc
    _ ≤ avg s (fun x => D*A^2 * err t m (k x)^2 + Y x ^2/(D*A^2)) := by
      apply avg_mono; intro x _
      rw [abs_mul]
      generalize err t m (k x) = e
      field_simp
      nlinarith only [sq_nonneg (D*A^2*|e| - |Y x|),sq_abs e,sq_abs (Y x),
        congrArg (fun a => D^2*A^4*a) (sq_abs e),mul_nonneg
          (mul_nonneg hp.le (abs_nonneg e)) (abs_nonneg (Y x))]
    _ ≤ _ := by
      rw [avg_add,avg_mul,avg_div]
      refine (add_le_add (mul_le_mul_of_nonneg_left he hp.le)
        (div_le_one_of_le₀ hy hp.le)).trans ?_
      field_simp
      linarith only [hb]

variable {n q : ℕ}
theorem expansion {s : Finset (Coloring n q)} {k g : Coloring n q → ℝ}
    {P : Sites n} (hl : Moments.Local s P k) (hs : s.Nonempty) (hm : m = avg s k)
    (he : avg s (fun x => t / k x) = 1) :
    avg s g - avg s (fun x => t / k x * g x) - cov s g k / m =
    avg s (fun x => err t m (k x) * centered s g P x) := by
  have h0 : avg s (fun x => err t m (k x)) = 0 := by
    unfold err
    rw [avg_sub,avg_sub,avg_const hs,he,avg_div,avg_sub,avg_const hs,← hm]
    simp
  have hloc : Moments.Local s P (fun x => err t m (k x)) := by
    intro x hx y hy h; dsimp; rw [hl x hx y hy h]
  simp only [centered,mul_sub]
  rw [avg_sub,project s g P hloc]
  have ho : avg s (fun x => err t m (k x) * avg s g) = 0 := by
    simp_rw [mul_comm _ (avg s g)]
    rw [avg_mul,h0,mul_zero]
  rw [ho,sub_zero]
  have aux (x) : err t m (k x) * g x =
      (g x - t/k x * g x) - (g x * k x - m*g x)/m := by unfold err; ring
  simp_rw [aux]
  rw [avg_sub,avg_sub,avg_div,avg_sub,avg_mul,cov,← hm]
  ring

end CountingColoring.Cavity.Tilt
