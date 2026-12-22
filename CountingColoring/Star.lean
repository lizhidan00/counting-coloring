module

public import CountingColoring.Certificate

/-! Use the slack in the certified scalar inequality to absorb explicit
errors in both of the model-dependent bounds of Sections 4 and 6. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Scalar
open Inverse Finset

def tol : ℝ := 1/1000000

theorem size_ratio {K : ℝ} (h : r ≤ K) : 0 ≤ r/K ∧ r/K ≤ 1 :=
  ⟨div_nonneg rp.le (rp.le.trans h), (div_le_one (rp.trans_le h)).mpr h⟩

theorem increment {K W : ℝ} (hK : r ≤ K) (hKW : K ≤ W) :
    den W ≤ den K + 4*(W-K) := by
  have hk := rp.trans_le hK
  have hw := hk.trans_le hKW
  let a := r/K
  let b := r/W
  have hab : b ≤ a := div_le_div_of_nonneg_left rp.le hk hKW
  have hA : a ≤ 1 := (size_ratio hK).2
  have hB : b ≤ 1 := hab.trans hA
  let u := max (a - 77/100) 0
  let v := max (b - 77/100) 0
  have h₁ : v ≤ u := max_le_max (by linarith : b-77/100 ≤ a-77/100) le_rfl
  have h₂ : u - v ≤ a-b := by
    dsimp [u,v]
    have hb := le_max_left (b - 77/100) 0
    have hv := le_max_right (b - 77/100) 0
    rcases max_choice (a - 77/100) 0 with h|h <;> rw [h] <;> linarith
  have hu : u ≤ 23/100 := max_le (by linarith) (by norm_num)
  have hv : v ≤ 23/100 := h₁.trans hu
  have hd : paletteWeight b - paletteWeight a ≤ 3*(a-b) := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hu hv) (sub_nonneg.mpr h₁)
    change (1 - b/3 - 11/4*v^2) - (1-a/3-11/4*u^2) ≤ _
    linarith
  have hb : paletteWeight b ≤ 1 :=
    (paletteWeight_bounds (size_ratio (hK.trans hKW)).1 hB).2
  have hdiff : K*(a-b) ≤ W-K := by
    have ht : K*(a-b) = b*(W-K) := by dsimp [a,b]; field_simp
    exact ht.trans_le (mul_le_of_le_one_left (sub_nonneg.mpr hKW) hB)
  change W*paletteWeight b ≤ K*paletteWeight a + _
  linarith only [mul_le_mul_of_nonneg_left hd hk.le, hdiff,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hKW)]

theorem palette_unit {a y p z : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    paletteAverage a y p z ∈ Set.Icc (0:ℝ) 1 := by
  have hp' : 0 ≤ a*y/2 := div_nonneg (mul_nonneg ha.1 hy.1) (by norm_num)
  have hu : a*y/2 ≤ 1/2 := by linarith [mul_le_of_le_one_right ha.1 hy.2, ha.2]
  have hv : max (z-77/100) 0 ≤ 23/100 := max_le (by linarith [hz.2]) (by norm_num)
  have hsq := mul_self_le_mul_self (le_max_right _ _) hv
  have h1 : 0 ≤ 11/4*y*(1-a/2) := mul_nonneg (mul_nonneg (by norm_num) hy.1) (by linarith [ha.2])
  have h2 : 11/4*y*(1-a/2) ≤ 11/4 := by
    linarith [mul_le_of_le_one_right (show 0 ≤ 11/4*y by linarith [hy.1])
      (by linarith [ha.1] : 1-a/2 ≤ 1), hy.2]
  unfold paletteAverage
  constructor
  · linarith only [hp.2, hu, mul_le_of_le_one_right hp' (by linarith [hz.1] : 1-z/3 ≤ 1),
      mul_le_mul h2 hsq (by nlinarith) (by norm_num)]
  linarith only [hp.1, mul_nonneg hp' (by linarith [hz.2] : 0 ≤ 1-z/3),
    mul_nonneg h1 (sq_nonneg (max (z-77/100) 0))]

/-- Any errors at most 10⁻⁶ in the palette floor, the avoidance
coefficient and 1/D fit inside the gap 1999/2000 - 999/1000. -/
theorem absorb {a y p z K d c : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hl : y*z ≤ p) (hu : p ≤ 1-y+y*z) (hk : r ≤ K)
    (hd : d ≤ tol) (hh : L a y z ≤ K+tol)
    (hc : c * (K-d) ≤ avoid a y p z + tol) :
    c * a * paletteAverage a y p z ≤ 1999/2000 * ((1+a)/2)^2 * paletteWeight (r/K) := by
  let B := paletteAverage a y p z
  let φ := paletteWeight (r/K)
  let h := ((1+a)/2)^2
  have hv : 1/2 ≤ φ ∧ φ ≤ 1 := paletteWeight_bounds (size_ratio hk).1 (size_ratio hk).2
  have ht : 1/4 ≤ h ∧ h ≤ 1 := by
    unfold h
    constructor <;> nlinarith [ha.1,ha.2]
  have hb := palette_unit ha hy hp hz
  have hB : 0 ≤ a*B := mul_nonneg ha.1 hb.1
  have hB' : a*B ≤ 1 := (mul_le_of_le_one_right ha.1 hb.2).trans ha.2
  have hL : den (L a y z) ≤ den K + 4*tol := by
    rcases le_total (L a y z) K with h'|h'
    · have h0 : 0 < L a y z := mul_pos (add_pos_of_pos_of_nonneg rp ha.1) (Real.exp_pos _)
      exact (den_mono h0 h').trans (le_add_of_nonneg_right (by norm_num [tol]))
    linarith only [increment hk h',hh]
  have hbnd : a * avoid a y p z * B ≤ 999/1000 * h * den (L a y z) := by
    unfold den
    simpa only [mul_assoc, h, B] using bound ha hy hp hz hl hu
  have hfin : 1999/2000 * h * φ * tol + 999/1000 * h * (4*tol) + tol ≤
      1/2000 * h * K * φ := by
    have hv' : 1/8 ≤ h*φ := by nlinarith [mul_le_mul ht.1 hv.1 (by norm_num) (by linarith : 0 ≤ h)]
    have hV : h*φ ≤ 1 := (mul_le_of_le_one_right (by linarith : 0 ≤ h) hv.2).trans ht.2
    have hK := mul_le_mul hv' hk rp.le (by linarith : 0 ≤ h*φ)
    norm_num [tol, r] at hK ⊢
    linarith only [hK,hV,ht.2]
  have kd : 0 < K-d := by unfold tol at hd; unfold r at hk; linarith
  have hden : den K = K*φ := rfl
  have ht' : 0 ≤ h := by linarith
  have hp' : 0 ≤ φ := by linarith
  have htol : 0 ≤ tol := by norm_num [tol]
  apply (mul_le_mul_iff_left₀ kd).mp
  change c * a * B * (K-d) ≤ 1999/2000 * h * φ * (K-d)
  rw [hden] at hL
  linarith only [mul_le_mul_of_nonneg_right hc hB, mul_le_mul_of_nonneg_left hB' htol,
    hbnd, mul_le_mul_of_nonneg_left hL ht', hfin, mul_le_mul_of_nonneg_left hd (mul_nonneg ht' hp')]

end CountingColoring.Scalar

namespace CountingColoring.Scalar
open Inverse Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Q : V → V → ℝ} {N : V → Finset V} {D : ℝ} {K : V → ℝ}

/-- The two local estimates required of a star. The parameter c already
includes the activity of the center. The averages are the parameters
from Section 4, with a free choice of z in [0,1] for edgeless stars. -/
def StarInputs (Q : V → V → ℝ) (N : V → Finset V) (D : ℝ) (K : V → ℝ) : Prop :=
  ∀ v T, T ⊆ negative Q v → T.Nonempty →
    ∃ c y p z : ℝ,
      y ∈ Set.Icc (0:ℝ) 1 ∧ p ∈ Set.Icc (0:ℝ) 1 ∧ z ∈ Set.Icc (0:ℝ) 1 ∧
      (∑ i ∈ T, localDegree N T i) = T.card * y ∧
      (∑ i ∈ T, r / K i) = T.card * p ∧
      (∑ i ∈ T, localDegree N T i * (r / K i)) = T.card * (y*z) ∧
      L (T.card/D) y z ≤ K v + tol ∧ 0 ≤ c ∧
      loss Q v T ^ 2 ≤ Q v v * c * energy Q N D T ∧
      c * (D*K v - 1) ≤ avoid (T.card/D) y p z + tol

theorem star_bounds (hD : 0 < D) (hd : ∀ i, ((N i).card:ℝ) ≤ D)
    (hs : ∀ i, negative Q i ⊆ N i) (hk : ∀ i, r ≤ K i)
    (hsmall : 1/D ≤ tol) (h : StarInputs Q N D K) :
    StarBounds Q N D (fun i => paletteWeight (r/K i)) (1999/2000) := by
  apply starBounds_of_palette hD hd hs (fun i => (size_ratio (hk i)).1)
    (fun i => (size_ratio (hk i)).2)
  intro v T hT ht
  obtain ⟨c,y,p,z,hy,hp,hz,dy,dp,dz,hL,hc,hstar,hc'⟩ := h v T hT ht
  refine ⟨c,y,p,z,hc,hstar,dy,dp,dz,?_⟩
  intro hl hu
  have hm : (T.card : ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_le_card (hT.trans (hs v)))).trans (hd v)
  have ha : (T.card:ℝ) / D ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hD).mpr hm⟩
  have hcs : c * D * (K v - 1/D) ≤ avoid (T.card/D) y p z + tol := by
    rw [mul_assoc, mul_sub, mul_one_div, div_self hD.ne']
    exact hc'
  have he := absorb ha hy hp hz hl hu (hk v) hsmall hL hcs
  rw [mul_assoc c D, mul_div_cancel₀ _ hD.ne', mul_assoc c] at he
  exact he

end
end CountingColoring.Scalar
