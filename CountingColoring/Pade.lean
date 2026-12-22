module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Rational upper bounds on exp and on the palette function. Each proof
uses the sign of the derivative of the error on the relevant interval. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Scalar
open Real

theorem rising (F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → ∃ d, HasDerivAt F d x ∧ 0 ≤ d) : F a ≤ F b := by
  have dif : DifferentiableOn ℝ F (Set.Icc a b) :=
    fun x hx => (h x hx.1 hx.2).choose_spec.1.differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) dif.continuousOn
    (dif.mono interior_subset) _ (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  intro x hx
  obtain ⟨d, hd, hp⟩ := h x (interior_subset hx).1 (interior_subset hx).2
  rwa [hd.deriv]

def en (x : ℝ) := 840 + 480*x + 120*x^2 + 16*x^3 + x^4
def ed (x : ℝ) := 840 + 60*x^2 - (360*x + 4*x^3)
def fn (x : ℝ) := 420 + 510*x + 140*x^2 + 3*x^3
def fd (x : ℝ) := 420 + 720*x + 360*x^2 + 48*x^3

theorem ed_pos {x : ℝ} (hx : x ≤ 3) : 0 < ed x := by
  have h : 0 ≤ 3-x := by linarith
  rw [show ed x = 192 + 108*(3-x) + 24*(3-x)^2 + 4*(3-x)^3 by unfold ed; ring]
  positivity

theorem exp_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3) : exp t ≤ en t / ed t := by
  have h := rising (fun x => log (en x) - log (ed x) - x) ht (by
    intro x hx hxt
    have hn : 0 < en x := by unfold en; positivity
    have hd := ed_pos (hxt.trans ht')
    have h1 := hasDerivAt_id' x
    have h2 := hasDerivAt_pow 2 x
    have h3 := hasDerivAt_pow 3 x
    have h4 := hasDerivAt_pow 4 x
    have num : HasDerivAt en (480 + 240*x + 48*x^2 + 4*x^3) x := by
      convert (((((h1.const_mul 480).const_add 840).add (h2.const_mul 120)).add
        (h3.const_mul 16)).add h4) using 1
      · funext v; simp [en]
      · norm_num; ring
    have den : HasDerivAt ed (120*x - (360 + 12*x^2)) x := by
      convert (((h2.const_mul 60).const_add 840).sub
        ((h1.const_mul 360).add (h3.const_mul 4))) using 1
      · funext v; simp [ed]
      · norm_num; ring
    refine ⟨_, ((num.log hn.ne').sub (den.log hd.ne')).sub h1, ?_⟩
    field_simp
    unfold ed en
    ring_nf
    positivity)
  apply (le_log_iff_exp_le (div_pos (by unfold en; positivity) (ed_pos ht'))).mp
  rw [log_div (by unfold en; positivity) (ed_pos ht').ne']
  have he : en 0 = ed 0 := by norm_num [en,ed]
  rw [he] at h
  linarith only [h]

theorem log_bound {t : ℝ} (ht : 0 ≤ t) : log (1+t) ≤ t * fn t / fd t := by
  have h := rising (fun x => x * fn x / fd x - log (1+x)) ht (by
    intro x hx _
    have hd : 0 < fd x := by unfold fd; positivity
    have h1 := hasDerivAt_id' x
    have h2 := hasDerivAt_pow 2 x
    have h3 := hasDerivAt_pow 3 x
    have num : HasDerivAt fn (510 + 280*x + 9*x^2) x := by
      convert ((((h1.const_mul 510).const_add 420).add (h2.const_mul 140)).add
        (h3.const_mul 3)) using 1
      · funext v; simp [fn]
      · norm_num; ring
    have den : HasDerivAt fd (720 + 720*x + 144*x^2) x := by
      convert ((((h1.const_mul 720).const_add 420).add (h2.const_mul 360)).add
        (h3.const_mul 48)) using 1
      · funext v; simp [fd]
      · norm_num; ring
    refine ⟨_, ((h1.mul num).div den hd.ne').sub ((h1.const_add 1).log (by dsimp; positivity)), ?_⟩
    field_simp
    unfold fn fd
    simp only [Pi.mul_apply]
    ring_nf
    positivity)
  simpa only [zero_mul, zero_div, add_zero, log_one, sub_self, sub_nonneg] using h

end CountingColoring.Scalar
