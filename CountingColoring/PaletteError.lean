module

public import CountingColoring.ErasureError

/-!
# From erased to original palettes

We dominate each closed-neighborhood activity by a deterministic sum
of reciprocal mean palette sizes plus a nonnegative random error.
The mean error can be made uniformly small, using the second moment
of the original palettes and the first moment of the occurrence count.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Erasure
open Finset Transport Moments
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {T : Sites n} {i j : Fin n} {x τ : Coloring n q}
    {C η δ : ℝ}

def bar (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) (i : Fin n) :=
  avg (solutions G L) (palette G L i)

def zeta (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (T : Sites n) (i : Fin n) :=
  ∑ j ∈ G.neighborFinset i ∩ T, (1:ℝ) / bar G L j

def loss (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (T : Sites n) (i j : Fin n) (x : Coloring n q) :=
  |palette G L j x - bar G L j| + (occ T (x i) x).card + 1

def budget (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (D : ℕ) (T : Sites n) (i : Fin n) (x : Coloring n q) :=
  4/(D:ℝ) + 16/(D:ℝ)^2 * ∑ j ∈ T, loss G L T i j x

theorem loss_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (T : Sites n) (i j : Fin n) (x : Coloring n q) :
    0 ≤ loss G L T i j x := by unfold loss; positivity

theorem budget_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (D : ℕ) (T : Sites n) (i : Fin n) (x : Coloring n q) :
    0 ≤ budget G L D T i x := by
  unfold budget
  exact add_nonneg (by positivity)
    (mul_nonneg (by positivity) (sum_nonneg fun j _ => loss_nonneg _ _ _ _ _ _))

theorem bar_lower (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (j : Fin n) :
    (D:ℝ)/4 ≤ bar G L j := by
  have hn := solutions_nonempty G L (fun i => by have := hs i; omega)
  refine (avg_const hn _).symm.le.trans (avg_mono ?_)
  intro x _
  linarith [denom hD hq hs x j]

theorem zeta_nonneg (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (T : Sites n) (i : Fin n) :
    0 ≤ zeta G L T i := sum_nonneg fun j _ =>
  div_nonneg zero_le_one ((by positivity : 0 ≤ (D:ℝ)/4).trans (bar_lower hD hq hs _))

theorem reciprocal {u v b d : ℝ} (hd : 0 < d) (hu : d/4 ≤ u) (hv : d/4 ≤ v)
    (hb : 0 ≤ b) (h : v-u ≤ b) : 1/u ≤ 1/v + 16/d^2*b := by
  have up : 0 < u := by linarith
  have vp : 0 < v := by linarith
  have he : 1/u-1/v = (v-u)/(u*v) := by field_simp
  rw [← sub_le_iff_le_add',he]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul hu hv (by positivity) up.le
  linarith only [mul_le_mul_of_nonneg_right hm hb]

theorem perturb (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ j, G.degree j + (q-D) ≤ (L j).card)
    (h : ∀ j, τ j ≠ x j → j ∈ T ∧ x j = x i) :
    HC.S G (activity G L T (x i) τ) i ≤ zeta G L T i + budget G L D T i x := by
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  let a := activity G L T (x i) τ
  have ha (j) : a j ≤ 1 / bar G L j + 16/(D:ℝ)^2 * loss G L T i j x := by
    refine (activity_le hD hq hs _ _ _ _).trans
      (reciprocal hp (by linarith [denom hD hq hs τ j]) (bar_lower hD hq hs _)
        (loss_nonneg _ _ _ _ _ _) ?_)
    unfold loss occ
    linarith [palette_diff G L h j,neg_le_abs (palette G L j x - bar G L j)]
  have hself : a i ≤ 4 / (D:ℝ) := by
    refine (activity_le hD hq hs _ _ _ _).trans ?_
    have := denom hD hq hs τ i
    rw [div_le_div_iff₀ (by linarith) hp]
    linarith
  have he : ∑ j ∈ G.neighborFinset i ∩ T, a j = ∑ j ∈ G.neighborFinset i, a j := by
    apply sum_subset inter_subset_left
    intro j hj he
    exact activity_zero G L _ τ (fun hjt => he (mem_inter.mpr ⟨hj,hjt⟩))
  rw [closed_sum,← he]
  apply (add_le_add hself (sum_le_sum (fun j _ => ha j))).trans
  rw [sum_add_distrib,← mul_sum,budget,zeta]
  have hm := sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := G.neighborFinset i)
    (s₂ := T)) (f := fun j => loss G L T i j x) (fun _ _ _ => loss_nonneg _ _ _ _ _ _)
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 16/(D:ℝ)^2)]

theorem mean_deviation (hC : 1 ≤ C) (hη : 0 < η) (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hb : Below D q (10*C) (size G+1)) (j : Fin n) :
    avg (solutions G L) (fun x => |palette G L j x - bar G L j|) ≤
      η*D + (2*(10*C))^2/η := by
  have hn := solutions_nonempty G L (fun i => by have := hs i; omega)
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  let c : Fin q := ⟨0, by omega⟩
  have hg : UnitTest (palette G L j) := by
    rw [← available_root G L c j]
    exact available_unit _ _ _ _ _ _
  have hl : Moments.Local (solutions G L) (G.neighborFinset j) (palette G L j) := by
    rw [← available_root G L c j]
    exact available_local _ (Subset.refl _) _ _ _ _ _
  have hv := (local_moments hn (hb.bounded (Nat.lt_succ_self _) (by linarith)
    hd (by omega) hs hg) hl).1
  rw [G.card_neighborFinset_eq_degree] at hv
  let t := η*D
  have ht : 0 < t := by unfold t; positivity
  have he (u : ℝ) : |u| ≤ t + u^2/t := by
    rw [← sub_le_iff_le_add',le_div_iff₀ ht]
    nlinarith [sq_nonneg (|u|-t),sq_abs u]
  apply (avg_mono (s := solutions G L) (fun x _ => he (palette G L j x - bar G L j))).trans
  rw [avg_add,avg_const hn,avg_div]
  apply add_le_add le_rfl
  apply (div_le_div_of_nonneg_right hv ht.le).trans
  calc
    _ ≤ (D:ℝ)*(2*(10*C))^2/t := by gcongr; exact hd _
    _ = _ := by unfold t; field_simp


theorem budget_avg (hC : 1 ≤ C) (hη : 0 < η) (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hb : Below D q (10*C) (size G+1)) (hT : T.card ≤ D) (i : Fin n) :
    avg (solutions G L) (budget G L D T i) ≤
      16*η + (4 + 16*((2*(10*C))^2/η + 5))/D := by
  have hn := solutions_nonempty G L (fun i => by have := hs i; omega)
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  let b := η*D + (2*(10*C))^2/η + 5
  have he (j : Fin n) : avg (solutions G L) (loss G L T i j) ≤ b := by
    unfold loss
    rw [avg_add,avg_add,avg_const hn]
    unfold b occ
    linarith only [mean_deviation hC hη hD hq hd hs hb j,occ_avg hD hq hs hT i]
  have hsum : (∑ j ∈ T, avg (solutions G L) (loss G L T i j)) ≤ (D:ℝ)*b := by
    apply (sum_le_sum (fun j _ => he j)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (by unfold b; positivity)
  unfold budget
  rw [avg_add,avg_const hn,avg_mul,avg_sum]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ 16/(D:ℝ)^2))).trans
  apply le_of_eq
  unfold b
  field_simp; ring

theorem budget_threshold (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∀ {n q D : ℕ}, D₀ ≤ D → 36*D ≤ 25*q →
    ∀ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q},
    (∀ i, G.degree i ≤ D) → (∀ i, G.degree i + (q-D) ≤ (L i).card) →
    Below D q (10*C) (size G+1) → ∀ {T : Sites n}, T.card ≤ D →
    ∀ i, avg (solutions G L) (budget G L D T i) ≤ δ := by
  let η := δ/32
  have hη : 0 < η := by unfold η; positivity
  let K := 4 + 16*((2*(10*C))^2/η + 5)
  obtain ⟨D₀,h₀⟩ := exists_nat_gt (2*K/δ)
  refine ⟨max D₀ 400,?_⟩
  intro n q D hD hq G _ L hd hs hb T hT i
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hD
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := h₀.trans_le (Nat.cast_le.mpr h₁)
  rw [div_lt_iff₀ hδ] at hh
  apply (budget_avg hC hη h₂ hq hd hs hb hT i).trans
  change 16*η + K/D ≤ δ
  rw [← le_sub_iff_add_le',div_le_iff₀ hp]
  unfold η
  linarith

end CountingColoring.Cavity.Erasure
