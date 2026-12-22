module

public import CountingColoring.Activity

/-! The hard-core palette inequality of Section 4. Instead of constructing
a global ODE solution, we minimize a weighted gap on a compact box. At a
negative minimum, the directional derivative would be strictly positive,
contradicting minimality along the incoming activity path. -/
@[expose] public section
noncomputable section
namespace CountingColoring.HC
open Finset Real Palette Scalar Filter Topology
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (l : V → ℝ)

def profile (i : V) := f (S G l i)
def gap := (∑ i, p G l i * profile G l i) - log (Z G l)
def cost := gap G l * exp (-(∑ i, l i))

theorem gap_deriv (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, S G l i ≤ 4) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun t => gap G (path l (profile G l) t)) d 0 := by
  let h := profile G l
  let A := fun i => logProfile (S G l i) (S_nonneg G l hl i) (hs i)
  have az (i) : (A i).z = S G l i := (profile_values _ _).1
  have af (i) : (A i).f = h i := (profile_values _ _).2.1
  have ad (i) : (A i).d = df (S G l i) := (profile_values _ _).2.2
  have hb (i j) : b G l i j = b G l j i := by
    by_cases hij : i = j
    · subst j; rfl
    rw [b,b,ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    exact sum_congr rfl fun I _ => by ring
  have hyy (i j) : moment (μ G l) (Y G l i) (Y G l j) =
      (if j = i then p G l i * (1+l i) else 0) + b G l i j := by
    by_cases he : j = i
    · subst j; simp [b,diagonal]
    simp [b, he, Ne.symm he]
  have hc (i j) (hij : (A i).z ≤ (A j).z) := by
    rw [az,az] at hij
    exact df_mono (S_nonneg G l hl _) hij
  have hm (i j) (hij : (A i).z ≤ (A j).z) := by
    rw [az,az] at hij
    exact f_mono (S_nonneg G l hl _) hij
  have h0 := derivative_of_moments A (p G l) l (w G l) (b G l) (μ G l)
    (centered G l) (Y G l) (μ_nonneg G l hl) (moment_xy G l) hyy az
    (fun i j hij => by rw [af,af]; exact hm i j hij)
    (fun i j hij => by rw [ad,ad]; exact hc i j hij)
    hb (fun i j => (off G l hl i j).1) (fun i j => (off G l hl i j).2)
  refine ⟨_,h0,?_⟩
  have hz := Z_pos G l hl
  have hd := (HasDerivAt.fun_sum (u := univ) (A := fun i t =>
      p G (path l h t) i * f (S G (path l h t) i))
    (A' := fun i => moment (μ G l) (weighted h (centered G l)) (X i) *
      f (S G (path l h 0) i) + p G (path l h 0) i * (df (S G l i) * speed G l h i))
    (fun i _ => (p_deriv G l h hl i).fun_mul (shape_deriv G l h hl i))).sub
      ((z_deriv G l h hl).log (by rw [path_zero]; exact hz.ne'))
  rw [path_zero, mul_div_cancel_left₀ _ hz.ne', sum_add_distrib] at hd
  have eq (i) : f (S G l i) = h i := rfl
  simp_rw [eq, variance_sum G l h hl] at hd
  unfold derivative
  simp_rw [af,ad]
  simpa only [speed, meanDir, mul_assoc] using! hd

theorem descent (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, S G l i ≤ 4)
    (hneg : cost G l < 0) : ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun t => cost G (path l (profile G l) t)) d 0 := by
  have hgap : gap G l < 0 := neg_of_mul_neg_left hneg (exp_pos _).le
  have hsum : 0 < ∑ i, l i * profile G l i := by
    have hex : ∃ i, 0 < l i := by
      by_contra! hh
      have he : Z G l = 1 := by
        unfold Z
        rw [sum_eq_single ∅]
        · simp [wt,indep]
        · intro I _ hi
          obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hi
          have hi0 := (hl i).antisymm (hh i)
          unfold wt
          split
          · exact prod_eq_zero hi hi0.symm
          rfl
        simp
      have hm : 0 ≤ ∑ i, p G l i * profile G l i := by
        apply sum_nonneg
        intro i _
        exact mul_nonneg (sum_nonneg fun I _ => mul_nonneg (μ_nonneg G l hl I)
          (by unfold X; split <;> norm_num)) (zero_le_one.trans (f_one (S_nonneg G l hl i)))
      rw [gap,he,log_one,sub_zero] at hgap
      exact hgap.not_ge hm
    obtain ⟨i,hi⟩ := hex
    have hp (j) : 0 < profile G l j := zero_lt_one.trans_le (f_one (S_nonneg G l hl _))
    exact sum_pos' (fun j _ => mul_nonneg (hl j) (hp j).le)
      ⟨i,mem_univ _,mul_pos hi (hp i)⟩
  obtain ⟨d,hd,h⟩ := gap_deriv G l hl hs
  have hd' := (HasDerivAt.fun_sum (u := univ) (A := fun i t => path l (profile G l) t i)
    (A' := fun i => l i * profile G l i) (fun i _ => path_deriv _ _ i)).neg.exp
  refine ⟨_,?_,h.fun_mul hd'⟩
  simp only [path_zero]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hd (exp_pos _).le)
    (mul_pos_of_neg_of_neg hgap (mul_neg_of_pos_of_neg (exp_pos _) (neg_neg_of_pos hsum)))

omit [DecidableEq V] in
theorem S_mono {l k : V → ℝ} (h : l ≤ k) (i : V) : S G l i ≤ S G k i := by
  refine add_le_add (h i) (sum_le_sum fun j _ => ?_)
  unfold w
  split
  · exact h _
  exact le_rfl

theorem continuity : ContinuousOn (cost G) (Set.Icc 0 l) := by
  let U : Set (V → ℝ) := Set.Icc 0 l
  have hw (I : Finset V) : ContinuousOn (fun k => wt G k I) U := by
    unfold wt
    split
    · fun_prop
    exact continuousOn_const
  have hz : ContinuousOn (Z G) U := continuousOn_finsetSum _ fun I _ => hw I
  have hp (i : V) : ContinuousOn (fun k => p G k i) U := by
    apply continuousOn_finsetSum
    intro I _
    exact ((hw I).div hz (fun k hk => (Z_pos G k hk.1).ne')).mul continuousOn_const
  have hs (i : V) : ContinuousOn (fun k => profile G k i) U := by
    apply f_cont.comp (f := fun k => S G k i)
    · unfold S
      apply ContinuousOn.add (continuous_apply _).continuousOn
      apply continuousOn_finsetSum
      intro j _
      unfold w
      split
      · exact (continuous_apply _).continuousOn
      exact continuousOn_const
    exact fun k hk => S_nonneg G k hk.1 i
  have ht : ContinuousOn (fun k => ∑ i, p G k i * profile G k i) U :=
    continuousOn_finsetSum _ fun i _ => (hp i).mul (hs i)
  exact (ht.sub (hz.log (fun k hk => (Z_pos G k hk.1).ne'))).mul (by fun_prop)

/-- The hard-core palette inequality (4.1) on every finite simple graph,
including graphs with zero activities. -/
theorem palette_bound (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, S G l i ≤ 4) :
    log (Z G l) ≤ ∑ i, p G l i * f (S G l i) := by
  by_contra! he
  have hneg : cost G l < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr he) (exp_pos _)
  have hlo : (0 : V → ℝ) ≤ l := hl
  obtain ⟨k,hk,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hlo) (continuity G l)
  have hcost : cost G k < 0 := lt_of_le_of_lt (hmin (Set.right_mem_Icc.mpr hlo)) hneg
  obtain ⟨d,hd,hg⟩ := descent G k hk.1
    (fun i => (S_mono G hk.2 i).trans (hs i)) hcost
  apply hd.not_ge
  apply le_of_tendsto (hg.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t < 0 := ht
  simp only [zero_add,path_zero,smul_eq_mul]
  apply mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht'.le)
  apply sub_nonneg.mpr
  apply hmin
  constructor
  · exact fun i => mul_nonneg (hk.1 i) (exp_pos _).le
  intro i
  have hm : 0 ≤ profile G k i := zero_le_one.trans (f_one (S_nonneg G k hk.1 i))
  exact (mul_le_of_le_one_right (hk.1 i)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht'.le hm))).trans (hk.2 i)

end CountingColoring.HC
