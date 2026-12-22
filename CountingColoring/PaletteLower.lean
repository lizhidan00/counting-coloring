module

public import CountingColoring.PaletteError
public import CountingColoring.PaletteTangent

/-!
# The uniform palette lower bound

Switching the ends of each induced edge evaluates the mean of the
deterministic activity sums. A supporting line at that mean combines
the estimates, without any independence assumption on erasures.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Moments Scalar
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {T : Sites n} {i j : Fin n} {x τ : Coloring n q}
    {C y z w : ℝ}

namespace Erasure

theorem exchange (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Sites n)
    (g : Fin n → ℝ) :
    ∑ i ∈ T, ∑ j ∈ G.neighborFinset i ∩ T, g j =
      ∑ j ∈ T, ((G.neighborFinset j ∩ T).card : ℝ) * g j := by
  have he (i) : G.neighborFinset i ∩ T = T.filter (G.Adj i) := by ext; simp [and_comm]
  have he' (j) : G.neighborFinset j ∩ T = T.filter (fun i => G.Adj i j) := by
    ext i
    simp [and_comm,G.adj_comm j i]
  have hrow (i) : ∑ j ∈ G.neighborFinset i ∩ T, g j =
      ∑ j ∈ T, if G.Adj i j then g j else 0 := by rw [he,sum_filter]
  simp_rw [hrow]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,← he',sum_const,nsmul_eq_mul]

theorem zeta_sum (hD : 400 ≤ D) (hne : T.Nonempty)
    (hz : (∑ i ∈ T, Inverse.localDegree (fun k => G.neighborFinset k) T i * (r / rootK G L D i)) =
      T.card * (y*z)) :
    (∑ i ∈ T, zeta G L T i) = T.card * (T.card/(D:ℝ) * (y*z/r)) := by
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hr := rp
  unfold zeta
  rw [exchange]
  calc
    _ = (T.card:ℝ)/(r*D) *
        (∑ i ∈ T, Inverse.localDegree (fun k => G.neighborFinset k) T i * (r / rootK G L D i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change _ = _ * ((_ / (T.card:ℝ)) * (r / (bar G L j / D)))
      by_cases hb : bar G L j = 0
      · simp [hb]
      field_simp
    _ = _ := by rw [hz]; field_simp

def envelope (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (D : ℕ) (T : Sites n) (i : Fin n) (x : Coloring n q) :=
  f (zeta G L T i + budget G L D T i x)

theorem envelope_avg (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ j, G.degree j + (q-D) ≤ (L j).card)
    (hw : 0 ≤ w) (hz : (∑ i ∈ T, zeta G L T i) = T.card * w)
    (he : ∀ i, avg (solutions G L) (budget G L D T i) ≤ tol) :
    avg (solutions G L) (fun x => ∑ i ∈ T, envelope G L D T i x) ≤ T.card * (f w + tol) := by
  have hn := solutions_nonempty G L (fun i => by have := hs i; omega)
  have h (i : Fin n) :
      avg (solutions G L) (envelope G L D T i) ≤ f w + df w * (zeta G L T i - w) + tol := by
    refine (avg_mono (s := solutions G L) (fun x _ =>
      f_tangent (zeta_nonneg hD hq hs T i) hw (budget_nonneg G L D T i x))).trans ?_
    rw [avg_add,avg_const hn]
    exact add_le_add le_rfl (he _)
  rw [avg_sum]
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,hz]
  simp only [sum_const,nsmul_eq_mul,sub_self,mul_zero,add_zero]
  exact le_of_eq (by ring)

theorem palette_raw (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    {v : Fin n} (hT : T ⊆ G.neighborFinset v)
    (hw : 0 ≤ w) (hz : (∑ i ∈ T, zeta G L T i) = T.card * w)
    (he : ∀ i, avg (solutions G L) (budget G L D T i) ≤ tol) :
    (r + T.card/(D:ℝ)) * Real.exp (-(T.card/(D:ℝ) * (f w + tol) / (r+T.card/D))) ≤
      rootK G L D v := by
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr := rp
  have htol : 0 < tol := by norm_num [tol]
  have hf := zero_le_one.trans (f_one hw)
  have hm : 0 ≤ T.card * (f w + tol) := by positivity
  have ho := envelope_avg hD hq hs hw hz he
  have ha : T.card/(D:ℝ) * (f w + tol) / (r+T.card/D) =
      T.card * (f w + tol) / (r*D+T.card) := by field_simp
  rw [ha]
  refine bound hD hq hd hs hT hm ?_ ?_ ho
  · intro i _ x _ τ _ h
    exact f_mono (HC.S_nonneg G _ (activity_nonneg hD hq hs T (x i) τ) i)
      (perturb hD hq hs h)
  intro i _ x _
  exact zero_le_one.trans (f_one
    (add_nonneg (zeta_nonneg hD hq hs T i) (budget_nonneg G L D T i x)))

end Erasure

theorem palette_threshold (hC : 1 ≤ C) :
    ∃ D₀ : ℕ, ∀ {n q D : ℕ}, D₀ ≤ D → 36*D ≤ 25*q →
    ∀ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q},
    (∀ i, G.degree i ≤ D) → (∀ i, G.degree i + (q-D) ≤ (L i).card) →
    Below D q (10*C) (size G+1) →
    ∀ {v : Fin n} {T : Sites n}, T ⊆ G.neighborFinset v → T.Nonempty →
    ∀ {y z : ℝ}, y ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
    (∑ i ∈ T, Inverse.localDegree (fun k => G.neighborFinset k) T i) = T.card * y →
    (∑ i ∈ T, Inverse.localDegree (fun k => G.neighborFinset k) T i * (Scalar.r / rootK G L D i)) =
      T.card * (y*z) →
    Scalar.L (T.card/(D:ℝ)) y z ≤ rootK G L D v + Scalar.tol := by
  obtain ⟨D₀,h₀⟩ := Erasure.budget_threshold hC (show 0 < tol by norm_num [tol])
  refine ⟨max D₀ 400,?_⟩
  intro n q D hD hq G _ L hd hs hb v T hT hne y z hy hz _ hsum
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hD
  have hm := card_le_card hT
  rw [G.card_neighborFinset_eq_degree] at hm
  have ht := hm.trans (hd _)
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : T.card/(D:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (Nat.cast_le.mpr ht)⟩
  have hw := mul_nonneg ha.1 (div_nonneg (mul_nonneg hy.1 hz.1) rp.le)
  exact (palette_tol ha hy hz).trans (add_le_add
    (Erasure.palette_raw h₂ hq hd hs hT hw (Erasure.zeta_sum h₂ hne hsum)
      (h₀ h₁ hq hd hs hb ht)) le_rfl)

end CountingColoring.Cavity
