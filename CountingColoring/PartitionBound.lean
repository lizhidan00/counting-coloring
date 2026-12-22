module

public import CountingColoring.PairWeight
public import CountingColoring.PsiError

/-! Every exterior of a star has activities dominated by a common
rescaling of the reciprocal mean palettes. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Scalar Inverse EmptySet

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  {D : ℝ} {K : Fin n → ℝ}

theorem partition_bound (hd : 1000000000000 ≤ D) (hk : ∀ i, r ≤ K i)
    (T : Sites n) (hm : (T.card:ℝ) ≤ D) (hT : T.Nonempty)
    (y p z : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (_hz : z ∈ Set.Icc (0:ℝ) 1)
    (dy : (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i) = T.card * y)
    (dp : (∑ i ∈ T, r / K i) = T.card * p)
    (dz : (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i * (r / K i)) =
      T.card * (y*z))
    (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) (hc : ∀ i, l i ≤ 1/(D*K i-1))
    (hz : ∀ i ∉ T, l i = 0) :
    ψ (∑ i, l i) (HC.Z G l-1) ≤ Scalar.avoid (T.card/D) y p z + tol := by
  let a := (T.card:ℝ)/D
  let t := a*p/r
  let R := max (p^2-y*max (2*z-1) 0) 0
  let x := a/r * √R
  let s := 1+4/D
  let b := s/(D*r)
  have hD : 0 < D := by linarith
  have hr := rp
  have hs : 0 < s := by unfold s; positivity
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold a; positivity,(div_le_one hD).mpr hm⟩
  have hR : 0 ≤ R := le_max_right _ _
  have hroot : √R ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,max_le ?_ (by norm_num)⟩
    exact (sub_le_self _ (mul_nonneg hy.1 (le_max_right _ _))).trans
      (pow_le_pow_left₀ hp.1 hp.2 2)
  have h3 : a/r ≤ 3 := (div_le_iff₀ rp).mpr (ha.2.trans (by norm_num [r]))
  have ht : t ∈ Set.Icc (0:ℝ) 3 :=
    ⟨div_nonneg (mul_nonneg ha.1 hp.1) rp.le,
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.1 hp.2) rp.le).trans h3⟩
  have hx : x ∈ Set.Icc (0:ℝ) 3 :=
    ⟨mul_nonneg (div_nonneg ha.1 rp.le) (Real.sqrt_nonneg _),
      (mul_le_of_le_one_right (div_nonneg ha.1 rp.le) hroot).trans h3⟩
  have hu (i) : l i ≤ b*(r/K i) := by
    have hki : 11/25 ≤ K i := hk i
    have hkp : 0 < K i := by linarith
    have hdk : 0 < D*K i-1 := by nlinarith
    refine (hc i).trans ?_
    unfold b s
    field_simp
    nlinarith only [hd,mul_le_mul_of_nonneg_left hki hD.le]
  have h₁ : (∑ i, l i) ≤ s*t := by
    rw [← sum_subset (subset_univ T) (fun i _ hi => hz i hi)]
    refine (sum_le_sum fun i _ => hu i).trans_eq ?_
    rw [← mul_sum,dp]
    unfold t a b
    ring
  have h₂ : (∑ i, ∑ j, if G.Adj i j then 0 else l i * l j) ≤ (s*x)^2 := by
    have hne := Pairs.nonedge G T hT (fun i => size_ratio (hk i)) dy dp dz
    refine (Pairs.scaled G T hl hz hu).trans
      ((mul_le_mul_of_nonneg_left hne (sq_nonneg b)).trans_eq ?_)
    change b^2 * ((T.card:ℝ)^2 * R) = (s*(a/r * √R))^2
    rw [mul_pow s,mul_pow (a/r),Real.sq_sqrt hR]
    unfold b a
    ring
  have htail := HC.exp_tail G l hl (mul_nonneg hs.le hx.1) h₂
  have h₀ := sum_nonneg (s := univ) (fun i _ => hl i)
  exact (ψ_mono_mass h₀ (HC.Gen.sum_le_Z_sub_one G l hl)
    (htail.trans (add_le_add_left h₁ _))).trans
      ((ψ_mono_activity h₀ h₁ (le_add_of_nonneg_right (mass_pos _))).trans (psi_error hd ht hx))

end CountingColoring.Cavity
