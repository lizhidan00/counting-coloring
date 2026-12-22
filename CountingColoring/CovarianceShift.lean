module

public import CountingColoring.CavityProjection

/-!
# Stability of a local covariance by clipping

Two independent copies turn covariance into an uncentered product of
differences. This keeps both laws centered at their own means. The
comparison uses only unit-test mean shifts and fourth moments.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Stability
open Finset Moments Transport
variable {Ω : Type} {n q : ℕ} {T B L M : ℝ}

def clip (T x : ℝ) := max (-T) (min T x)

theorem clip_bound (hT : 0 < T) (x : ℝ) : |clip T x| ≤ T :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_self {x : ℝ} (h : |x| ≤ T) : clip T x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [clip,min_eq_right h₂,max_eq_right h₁]

theorem clip_le (hT : 0 < T) (x : ℝ) : |clip T x| ≤ |x| := by
  rcases le_total |x| T with h|h
  · rw [clip_self h]
  exact (clip_bound hT x).trans h

theorem clip_lip (T x y : ℝ) : |clip T x - clip T y| ≤ |x-y| := by
  unfold clip
  rw [abs_le]
  have := abs_le.mp (le_refl |x-y|)
  have hx := abs_nonneg (x-y)
  constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

theorem product_lip (hT : 0 < T) {a b c d : ℝ} (h₁ : |a-c| ≤ L) (h₂ : |b-d| ≤ L) :
    |clip T a * clip T b - clip T c * clip T d| ≤ 2*T*L := by
  have hl := (abs_nonneg _).trans h₁
  have h₃ := mul_le_mul (clip_bound hT a) ((clip_lip T b d).trans h₂) (abs_nonneg _) hT.le
  have h₄ := mul_le_mul ((clip_lip T a c).trans h₁) (clip_bound hT d) (abs_nonneg _) hl
  rw [← abs_mul] at h₃ h₄
  rw [show clip T a * clip T b - clip T c * clip T d =
    clip T a * (clip T b - clip T d) + (clip T a - clip T c) * clip T d by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem young (x y : ℝ) : 2*|x*y| ≤ x^2 + y^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

theorem tail (hT : 0 < T) (x y : ℝ) :
    |x*y - clip T x * clip T y| ≤ 2/T^2 * (x^4+y^4) := by
  by_cases h : |x| ≤ T ∧ |y| ≤ T
  · rw [clip_self h.1,clip_self h.2,sub_self,abs_zero]
    positivity
  have ht : T^2 ≤ x^2 + y^2 := by
    push Not at h
    by_cases hx : |x| ≤ T
    · have := pow_le_pow_left₀ hT.le (h hx).le 2
      nlinarith [sq_abs y,sq_nonneg x]
    have := pow_le_pow_left₀ hT.le (not_le.mp hx).le 2
    nlinarith [sq_abs x,sq_nonneg y]
  have hu : |clip T x * clip T y| ≤ |x*y| := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (clip_le hT _) (clip_le hT _) (abs_nonneg _) (abs_nonneg _)
  apply (abs_sub _ _).trans
  apply le_trans (b := x^2+y^2) (by linarith [young x y])
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ x^2+y^2),
    sq_nonneg (x^2-y^2)]

def pairAvg (s t : Finset Ω) (F : Ω → Ω → ℝ) := avg s fun x => avg t (F x)

theorem swap (s t : Finset Ω) (F : Ω → Ω → ℝ) :
    pairAvg s t F = pairAvg t s (fun x y => F y x) := by
  unfold pairAvg avg
  rw [← sum_div,← sum_div, sum_comm,div_right_comm]

theorem pair_sub (s t : Finset Ω) (F G : Ω → Ω → ℝ) :
    pairAvg s t (fun x y => F x y - G x y) = pairAvg s t F - pairAvg s t G := by
  simp only [pairAvg,avg_sub]

variable {s t : Finset (Coloring n q)} {f g : Coloring n q → ℝ}

def Lip (L : ℝ) (f : Coloring n q → ℝ) : Prop :=
  ∀ i x y, DiffAt i x y → |f x-f y| ≤ L

def MeanShift (s t : Finset (Coloring n q)) (B : ℝ) : Prop :=
  ∀ f : Coloring n q → ℝ, UnitTest f → |avg s f - avg t f| ≤ B

theorem MeanShift.scale (h : MeanShift s t B) (hl : 0 < L) (hf : Lip L f) :
    |avg s f - avg t f| ≤ L * B := by
  have hunit : UnitTest (fun x => f x / L) := by
    intro i x y hxy
    rw [← sub_div,abs_div,abs_of_pos hl,div_le_one hl]
    exact hf _ _ _ hxy
  have hw := h _ hunit
  rw [avg_div,avg_div,← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm] at hw
  exact hw

theorem pair_change (h : MeanShift s t B) (hl : 0 < L) (hb : 0 ≤ B)
    (F : Coloring n q → Coloring n q → ℝ) (hf : ∀ x, Lip L (F x))
    (hg : ∀ x, Lip L (fun y => F y x)) :
    |pairAvg s s F - pairAvg t t F| ≤ 2*L*B := by
  have h₁ : |pairAvg s s F - pairAvg s t F| ≤ L*B :=
    avg_difference _ _ _ (by positivity) fun x _ => h.scale hl (hf x)
  have h₂ : |pairAvg s t F - pairAvg t t F| ≤ L*B := by
    rw [swap,swap t t F]
    exact avg_difference _ _ _ (by positivity) fun x _ => h.scale hl (hg x)
  exact (abs_sub_le _ (pairAvg s t F) _).trans (by linarith)

def diffProd (f g : Ω → ℝ) (x y : Ω) := (f x - f y)*(g x - g y)
def clipped (T : ℝ) (f g : Ω → ℝ) (x y : Ω) :=
  clip T (f x - f y)*clip T (g x - g y)

theorem cov_pair (hs : s.Nonempty) (f g : Coloring n q → ℝ) :
    pairAvg s s (diffProd f g) = 2*cov s f g := by
  have he (x : Coloring n q) : avg s (diffProd f g x) =
      f x * g x - avg s g * f x - avg s f * g x + avg s (fun y => f y * g y) := by
    have eq : diffProd f g x =
        fun y => f x * g x - f x * g y - g x * f y + f y * g y := by
      funext y; unfold diffProd; ring
    rw [eq,avg_add,avg_sub,avg_sub,avg_const hs,avg_mul,avg_mul]
    ring
  unfold pairAvg
  simp_rw [he]
  rw [avg_add,avg_sub,avg_sub,avg_const hs,avg_mul,avg_mul,cov]
  ring

theorem diff_fourth (x y a : ℝ) : (x-y)^4 ≤ 8*((x-a)^4+(y-a)^4) := by
  have h : (x-y)^2 ≤ 2*((x-a)^2+(y-a)^2) := by nlinarith [sq_nonneg (x+y-2*a)]
  have h' := pow_le_pow_left₀ (sq_nonneg _) h 2
  nlinarith [sq_nonneg ((x-a)^2-(y-a)^2)]

theorem pair_tail (hs : s.Nonempty) (hT : 0 < T)
    (hf : centeredMoment s f 4 ≤ M) (hg : centeredMoment s g 4 ≤ M) :
    |pairAvg s s (diffProd f g) - pairAvg s s (clipped T f g)| ≤ 64*M/T^2 := by
  let err := fun x y => diffProd f g x y - clipped T f g x y
  let V := fun x => (f x - avg s f)^4 + (g x - avg s g)^4
  have hv : avg s V ≤ M + M := by
    unfold V
    rw [avg_add]
    exact add_le_add hf hg
  have he (x y) : |err x y| ≤ 16 / T^2 * (V x + V y) := by
    apply (tail hT (f x - f y) (g x - g y)).trans
    have hd : (f x - f y)^4 + (g x - g y)^4 ≤ 8 * (V x + V y) := by
      unfold V
      linarith only [diff_fourth (f x) (f y) (avg s f), diff_fourth (g x) (g y) (avg s g)]
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2/T^2)).trans (le_of_eq (by ring))
  rw [← pair_sub]
  have e₁ (x) : |avg s (err x)| ≤ 16/T^2 * (V x + avg s V) := by
    apply (abs_avg_le _ _).trans
    apply (avg_mono (s := s) (fun y _ => he x y)).trans
    rw [avg_mul,avg_add,avg_const hs]
  apply (abs_avg_le s (fun x => avg s (err x))).trans
  apply (avg_mono (s := s) (fun x _ => e₁ x)).trans
  rw [avg_mul,avg_add,avg_const hs]
  exact (mul_le_mul_of_nonneg_left (add_le_add hv hv) (by positivity : 0 ≤ 16/T^2)).trans
    (le_of_eq (by ring))

/-- Explicit bound for covariances, with the error split between fourth
moment tails and the shift of a bounded Lipschitz observable. -/
theorem cov_shift (hs : s.Nonempty) (ht : t.Nonempty)
    (h : MeanShift s t B) (hl : 0 < L) (hb : 0 ≤ B) (hT : 0 < T)
    (hf : Lip L f) (hg : Lip L g) (hf₁ : centeredMoment s f 4 ≤ M)
    (hf₂ : centeredMoment t f 4 ≤ M) (hg₁ : centeredMoment s g 4 ≤ M)
    (hg₂ : centeredMoment t g 4 ≤ M) :
    |cov s f g - cov t f g| ≤ 64*M/T^2 + 2*T*L*B := by
  have ha (x) : Lip (2*T*L) (clipped T f g x) := by
    intro i y z hd
    exact product_lip hT (by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact hf i y z hd)
      (by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact hg i y z hd)
  have ha' (x) : Lip (2*T*L) (fun y => clipped T f g y x) := by
    intro i y z hd
    exact product_lip hT (by rw [sub_sub_sub_cancel_right]; exact hf i y z hd)
      (by rw [sub_sub_sub_cancel_right]; exact hg i y z hd)
  have hp := pair_change h (by positivity : 0 < 2*T*L) hb _ ha ha'
  have h₁ := pair_tail hs hT hf₁ hg₁
  have h₂ := pair_tail ht hT hf₂ hg₂
  rw [cov_pair hs] at h₁
  rw [cov_pair ht] at h₂
  rw [abs_le] at hp h₁ h₂ ⊢
  constructor <;> linarith only [hp,h₁,h₂]

theorem centered_cov (hs : s.Nonempty) (f g : Coloring n q → ℝ) :
    cov s f g = avg s (fun x => (f x - avg s f) * (g x - avg s g)) := by
  unfold cov
  have he : (fun x => (f x - avg s f) * (g x - avg s g)) =
      fun x => f x * g x - avg s f * g x - avg s g * f x + avg s f * avg s g := by
    funext x; ring
  rw [he,avg_add,avg_sub,avg_sub,avg_mul,avg_mul,avg_const hs]
  ring

theorem cov_abs (hs : s.Nonempty) (hf : centeredMoment s f 2 ≤ M)
    (hg : centeredMoment s g 2 ≤ M) : |cov s f g| ≤ M := by
  rw [centered_cov hs]
  apply (abs_avg_le _ _).trans
  have he := avg_mono (s := s) (fun x _ => young (f x - avg s f) (g x - avg s g))
  rw [avg_mul,avg_add] at he
  unfold centeredMoment at hf hg
  linarith

theorem cov_change (hT : 0 < T) (hf : centeredMoment s f 2 ≤ M) (g g' : Coloring n q → ℝ)
    (hc : ∀ x, |g x-g' x| ≤ 1) (hs : s.Nonempty) :
    |cov s f g - cov s f g'| ≤ M/T + T := by
  have he : cov s f g - cov s f g' =
      avg s (fun x => (f x - avg s f)*(g x-g' x)) := by
    rw [show (fun x => (f x - avg s f)*(g x-g' x)) = fun x =>
      f x*g x - f x*g' x - avg s f * (g x-g' x) by funext x;ring]
    rw [avg_sub,avg_sub,avg_mul,avg_sub,cov,cov]
    ring
  rw [he]
  apply (abs_avg_le _ _).trans
  have hp (x) : |(f x - avg s f)*(g x-g' x)| ≤ (f x - avg s f)^2/T + T := by
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hc _)).trans
    rw [← sub_le_iff_le_add,le_div_iff₀ hT]
    nlinarith [sq_nonneg (|f x - avg s f| - T),sq_abs (f x - avg s f)]
  apply (avg_mono (s := s) (fun x _ => hp x)).trans
  rw [avg_add,avg_div,avg_const hs]
  exact add_le_add (div_le_div_of_nonneg_right hf hT.le) le_rfl

end CountingColoring.Cavity.Stability
