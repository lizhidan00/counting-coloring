module

public import CountingColoring.SiteLaw
public import CountingColoring.Tilt
public import CountingColoring.CavityStability

/-! Uniform shifted cavity inputs at every reachable deletion state. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Moments Color
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i : Fin n} {C δ : ℝ}
    {g : Coloring n q → ℝ}

theorem Reach.site (h : Reach G L c U B) (hi : i ∈ B)
    (hD : 400 ≤ D) (hq : 36*D ≤ 25*q) (hC : 1 ≤ C) (hc : 3 ≤ δ*(10*C))
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hb : Below D q (10*C) (size G+1)) (hg : UnitTest g)
    (hbig : 810*(2*(10*C))^6 ≤ D) (hbig' : 3*(2*(10*C))^2 ≤ δ*D) :
    |Color.k G L c D U B i - meanK G L c U B i / D| ≤ δ ∧
    |Color.u G L c (scaled C g) U B i - shiftProfile G L c (scaled C g) U B i| ≤ δ := by
  let S := states G L c U B
  let T := states G L c (U.erase i) (B.erase i)
  let t := (S.card:ℝ)/T.card
  let a := available G L c U B i
  let m := avg S a
  let P := G.neighborFinset i
  let A := 2*(10*C)
  have hq' : D < q := by omega
  have hd' : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hc' : 0 < 10*C := by linarith
  have hu := h.sub.1 hi
  have hn : S.Nonempty := h.ne hd hq' hs
  have hT : T.Nonempty := ⟨_,delete_mem (i := i) hn.choose_spec⟩
  have hlow : (D:ℝ)/3 ≤ ((q-D:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : D ≤ (q-D)*3)
  have ha (x) : (D:ℝ)/3 ≤ a x := hlow.trans (h.avail_lower hd hq' hs hu x)
  have hm : (D:ℝ)/3 ≤ m := hlow.trans (h.meanK_lower hd hq' hs hu)
  have hap (x) : 0 < a x := by linarith [ha x]
  have ht : 0 ≤ t := by unfold t; positivity
  have he : avg S (fun x => t/a x) = 1 := by
    have he' : avg S (fun x => t/a x * 1) = avg T (fun _ => 1) :=
      site_law hu hi hn hap (fun _ => 1)
    simpa only [mul_one,avg_const hT] using he'
  have hl : Moments.Local S P a := available_local P (by exact Subset.rfl) L c U B S
  have hp : (P.card:ℝ) ≤ D := Nat.cast_le.mpr (by simpa [P] using hd i)
  obtain ⟨hv,hf⟩ := local_moments hn
    (h.bounded hd hq' hs hc'.le hb (available_unit G L c U B i)) hl
  have hv' : avg S (fun x => (a x - m)^2) ≤ D*A^2 := hv.trans (by gcongr)
  have hf' : avg S (fun x => (a x - m)^4) ≤ 4*(D:ℝ)^2*A^4 := hf.trans (by gcongr)
  have gap := Tilt.gap hn hd' ht ha (show m = avg S a from rfl) he hv'
  constructor
  · have hk : Color.k G L c D U B i = t / D := by
      simp [Color.k,Sphere.mass,unitW,t,S,T,div_eq_mul_inv]; ring
    rw [hk]
    change |t / D - m / D| ≤ δ
    rw [← sub_div,abs_div,abs_of_pos hd',abs_of_nonpos (by linarith [gap.1] : t-m ≤ 0),
      div_le_iff₀ hd']
    linarith only [gap.2,hbig']
  have hy : avg S (fun x => centered S g P x ^2) ≤ D*A^2 :=
    (h.moments hd hq' hs hc'.le hb hg P).1.trans (by gcongr)
  have hprod := Tilt.product hn hd' (by unfold A; positivity : 0 < A) hbig ha hm gap hf' hy
  rw [← Tilt.expansion hl hn (show m = avg S a from rfl) he] at hprod
  have hanc : |avg S (fun x => t/a x * g x) - avg T g| ≤ 1 := by
    have hw : avg T g = avg S (fun x => t/a x * g (Function.update x i c)) :=
      (site_law hu hi hn hap g).symm
    rw [hw,← avg_sub]
    refine (abs_avg_le _ _).trans ((avg_mono ?_).trans he.le)
    intro x _
    rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg ht (hap x).le)]
    apply mul_le_of_le_one_right (div_nonneg ht (hap x).le)
    exact hg i x _ fun j hj => (Function.update_of_ne hj _ _).symm
  rw [scaled_shiftProfile, Color.u,mean_eq,mean_eq]
  change |avg S (fun x => g x/(10*C)) - avg T (fun x => g x/(10*C)) -
    (cov S g a / m)/(10*C)| ≤ δ
  rw [avg_div,avg_div,← sub_div,← sub_div,abs_div,abs_of_pos hc',div_le_iff₀ hc']
  exact le_trans (abs_le.mpr (by constructor <;> linarith [abs_le.mp hprod,abs_le.mp hanc])) hc

theorem shifts_threshold (hC : 1 ≤ C) (hδ : 0 < δ) (hc : 3 ≤ δ*(10*C)) :
    ∃ D₀ : ℕ, ∀ {n q D : ℕ}, D₀ ≤ D → 36*D ≤ 25*q →
    ∀ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q},
    (∀ i, G.degree i ≤ D) → (∀ i, G.degree i + (q-D) ≤ (L i).card) →
    Below D q (10*C) (size G+1) → ∀ {g : Coloring n q → ℝ}, UnitTest g →
    ∀ c, Nonempty (Shifts G L c (scaled C g) D δ (rootK G L D) (rootH G L (scaled C g))) := by
  obtain ⟨D₁,h₁⟩ := change_threshold hC hδ
  obtain ⟨D₂,h₂⟩ := exists_nat_ge (810*(2*(10*C))^6)
  obtain ⟨D₃,h₃⟩ := exists_nat_ge (3*(2*(10*C))^2/δ)
  refine ⟨D₁+D₂+D₃+400,?_⟩
  intro n q D hD hq G _ L hd hs hb g hg c
  have H₂ := h₂.trans (Nat.cast_le.mpr (by omega : D₂ ≤ D))
  have H₃ := (div_le_iff₀' hδ).mp (h₃.trans (Nat.cast_le.mpr (by omega : D₃ ≤ D)))
  refine ⟨⟨fun U B i => meanK G L c U B i / D,shiftProfile G L c (scaled C g),?_,
    shiftProfile_root G L c _,?_,?_⟩⟩
  · funext i
    simp only [meanK_root,rootK]
  · intro U B i h hi
    exact h.site hi (by omega) hq hC hc hd hs hb hg H₂ H₃
  intro U B i j h hi hj v hv
  exact h₁ (by omega) hq hd hs hb hg h hi hj v hv

end CountingColoring.Cavity
