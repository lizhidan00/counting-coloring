module

public import CountingColoring.Palette
public import CountingColoring.Scalar

/-! Continuity, differentiation and concavity of the palette profile. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Scalar
open Real Palette Filter Topology

def df (x : ℝ) := if x = 0 then 1/2 else (1-log (1+x)/x)/x

theorem profile_values {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 4) :
    (logProfile x h h').z = x ∧ (logProfile x h h').f = f x ∧ (logProfile x h h').d = df x := by
  by_cases hx : x = 0
  · subst x; simp [logProfile,f,df]
  simp [logProfile,f,df,hx,mul_div_assoc]

theorem f_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ f x :=
  (show (1:ℝ) = f 0 by simp [f]).trans_le (f_mono le_rfl hx)

theorem f_upper {x : ℝ} (hx : 0 ≤ x) : f x ≤ 1+x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, f]
  rw [f, ite_eq_right h.ne', div_le_iff₀ h]
  have hs : log (1+x) ≤ x := by linarith [log_le_sub_one_of_pos (show 0 < 1+x by positivity)]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem f_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt f (df x) x := by
  have lin := (hasDerivAt_id' x).const_add 1
  have hv := (lin.fun_mul (lin.log (by dsimp; positivity))).fun_div (hasDerivAt_id' x) hx.ne'
  rw [df, ite_eq_right hx.ne']
  have h := hv.congr_of_eventuallyEq (f₁ := f) (by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ite_eq_right (ne_of_gt hy))
  convert h using 1
  field_simp
  ring

theorem f_cont : ContinuousOn f (Set.Ici 0) := by
  intro x hx
  rcases (Set.mem_Ici.mp hx).eq_or_lt with he|hp
  · subst x
    unfold ContinuousWithinAt
    rw [show f 0 = 1 by simp [f]]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := f) (g := fun _ => 1)
      (h := fun x : ℝ => 1+x) tendsto_const_nhds
    · have ht : Tendsto (fun x : ℝ => 1+x) (𝓝[≥] 0) (𝓝 (1+0)) :=
        tendsto_const_nhds.add nhdsWithin_le_nhds
      simpa using ht
    · exact eventually_mem_nhdsWithin.mono fun _ h => f_one h
    exact eventually_mem_nhdsWithin.mono fun _ h => f_upper h
  exact (f_deriv hp).continuousAt.continuousWithinAt

theorem log_quad {x : ℝ} (hx : 0 ≤ x) : x-x^2/2 ≤ log (1+x) := by
  have h := rising (fun y => log (1+y) - (y-y^2/2)) hx (by
    intro y hy _
    have id := hasDerivAt_id' y
    refine ⟨_, ((id.const_add 1).log (by dsimp; positivity)).sub
      (id.sub ((hasDerivAt_pow 2 y).div_const 2)), ?_⟩
    norm_num
    field_simp
    nlinarith [sq_nonneg y])
  norm_num at h
  linarith

theorem log_mid {x : ℝ} (hx : 0 ≤ x) : 2 * log (1+x) ≤ x+x/(1+x) := by
  have h := rising (fun y => y+y/(1+y)-2*log (1+y)) hx (by
    intro y hy _
    have id := hasDerivAt_id' y
    have hl := id.const_add 1
    refine ⟨_, (id.add (id.fun_div hl (by dsimp; positivity))).sub
      ((hl.log (by dsimp; positivity)).const_mul 2), ?_⟩
    field_simp
    nlinarith [sq_nonneg y])
  norm_num at h
  linarith

theorem df_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : df y ≤ df x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rcases hy.eq_or_lt with h|h
    · rw [h]
    simp [df,h.ne']
    field_simp
    linarith [log_quad h.le]
  rw [df,df,ite_eq_right h.ne',ite_eq_right (h.trans_le hy).ne']
  apply neg_le_neg_iff.mp
  apply rising (fun t => -((1 - log (1+t)/t)/t)) hy
  intro t ht _
  have hp := h.trans_le ht
  have id := hasDerivAt_id' t
  have logd := (id.const_add 1).log (by dsimp; positivity)
  refine ⟨_, (((logd.fun_div id hp.ne').const_sub 1).fun_div id hp.ne').neg, ?_⟩
  have hlog := log_mid hp.le
  field_simp at hlog ⊢
  linarith

end CountingColoring.Scalar
