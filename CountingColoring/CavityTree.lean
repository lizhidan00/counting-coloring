module

public import CountingColoring.Cavity

/-!
# Quantitative comparison of the two finite cavity trees

Write s for the coloring response divided by the witness supremum, and
t for the negative logarithmic derivative in the ideal layer. In these
variables the two affine equations have matching negative child signs.
The hard-core damping factor can be applied to the difference of the two
equations at a cost of π |s|. This uses only |s| ≤ 1, uniformly in H.

The parameters at depth d are allowed errors linear in d. Two affine
supersolutions absorb this growth in a single induction on the tree.
In particular the resulting bounds do not depend on its height.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset

variable {V : Type*} {D δ k l x y : ℝ} {K H : V → ℝ}
    {S : Finset V} {X Y : V → ℝ} {d : ℕ}

def hard (D K : ℝ) (S : Finset V) (Y : V → ℝ) := K - (1 - avoid D S Y)/D

/-- Exact hard-core odds recursion written in the square-root coordinates. -/
theorem hard_eq (hd : 400 ≤ D) (hk : 11/25 ≤ k) (hy : Box S Y) :
    let π := prob D (update D (hard D k S Y) S Y)
    π / (1-π) = (1 / (D*k-1)) * avoid D S Y := by
  have hD : 0 < D := by linarith
  have hd' : 0 < D*k-1 := by nlinarith
  have ha := avoid_pos hd hy
  have hK : 0 < hard D k S Y := by
    unfold hard
    rw [sub_pos, div_lt_iff₀ hD]
    linarith
  have he : prob D (update D (hard D k S Y) S Y) =
      avoid D S Y / (D*k - 1 + avoid D S Y) := by
    unfold prob update
    rw [Real.sq_sqrt (div_pos ha hK).le, div_div, hard]
    congr 1
    field_simp
    ring
  rw [he]
  dsimp
  field_simp
  rw [add_sub_cancel_right, div_self hd'.ne']

lemma m_error (hd : 400 ≤ D) (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2)
    {e : ℝ} (he : |x-y| ≤ e) : D*|prob D x - prob D y| ≤ 4*e := by
  have hD : 0 < D := by linarith
  unfold prob
  rw [← sub_div, abs_div, abs_of_pos hD, mul_div_cancel₀ _ hD.ne',
    sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1)]
  exact mul_le_mul (by linarith [hx.2,hy.2]) he (abs_nonneg _) (by norm_num)

lemma odds_error (hd : 400 ≤ D) (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2)
    {e : ℝ} (he : |x-y| ≤ e) : D*|odds D x - odds D y| ≤ 8*e := by
  have hD : 0 < D := by linarith
  have hp := prob_bound hd hx
  have hq := prob_bound hd hy
  have h₁ : 0 < 1 - prob D x := by linarith
  have h₂ : 0 < 1 - prob D y := by linarith
  have h₃ : 1/2 ≤ (1-prob D x) * (1-prob D y) := by nlinarith [hp.1,hp.2,hq.1,hq.2]
  have eq : odds D x - odds D y =
      (prob D x - prob D y) / ((1-prob D x) * (1-prob D y)) := by
    unfold odds
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos (mul_pos h₁ h₂), ← mul_div_assoc, div_le_iff₀ (mul_pos h₁ h₂)]
  nlinarith [m_error hd hx hy he, (abs_nonneg _).trans he]

lemma odds_sum (hd : 400 ≤ D) (hs : (S.card:ℝ) ≤ D) (hx : Box S X)
    (hy : Box S Y) {e : ℝ} (he : 0 ≤ e) (hc : ∀ j ∈ S, |X j - Y j| ≤ e)
    {s : V → ℝ} (hn : ∀ j ∈ S, |s j| ≤ 1) :
    |∑ j ∈ S, (odds D (X j) - odds D (Y j)) * s j| ≤ 8*e := by
  have hD : 0 < D := by linarith
  apply (mul_le_mul_iff_right₀ hD).mp
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hD.le).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ S, 8*e := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (hn j hj)) hD.le).trans
        (odds_error hd (hx j hj) (hy j hj) (hc j hj))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)

/-- A weighted child sum with weights equal to hard-core odds contracts
in the scaled norm. The parent coordinate is y, the child coordinates Y. -/
lemma weighted_sum (hd : 400 ≤ D) (hs : (S.card:ℝ) ≤ D) (hl : 3/7 ≤ l)
    (hy : Box S Y) (eq : y = update D l S Y) {e : ℝ} (he : 0 ≤ e)
    {t : V → ℝ} (hc : ∀ j ∈ S, Y j * |t j| ≤ e) :
    y * |∑ j ∈ S, odds D (Y j) * t j| ≤ 24/25 * e := by
  have hn : 0 ≤ y := eq.symm ▸ Real.sqrt_nonneg _
  rw [← abs_of_nonneg hn, ← abs_mul, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have hu := row hd hs hl hy
  rw [← eq] at hu
  apply le_trans _ (mul_le_mul_of_nonneg_right hu he)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hcoeff := coeff_nonneg hd (hy j hj) hn
  rw [← mul_assoc, ← coeff_eq hd (hy j hj), abs_mul, abs_of_nonneg
    (mul_nonneg hcoeff (hy j hj).1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc j hj) hcoeff

def mErr (δ : ℝ) (d : ℕ) := 200 * (d+25 : ℝ) * δ
def sErr (δ : ℝ) (d : ℕ) := 100000 * (d+50 : ℝ) * δ

lemma hard_bounds (hd : 400 ≤ D) (hk : 11/25 ≤ k ∧ k ≤ 2) (hy : Box S Y) :
    3/7 ≤ hard D k S Y ∧ hard D k S Y ≤ 4 := by
  have hD : 0 < D := by linarith
  unfold hard
  have hh : (1 - avoid D S Y) / D ≤ 1/400 := (div_le_iff₀ hD).mpr
    (by linarith [avoid_pos hd hy])
  constructor
  · linarith [hk.1]
  · linarith [hk.2, div_nonneg (sub_nonneg.mpr (avoid_le hd hy)) hD.le]

lemma m_step (hd : 400 ≤ D) (hδ : 1/D ≤ δ) (hs : (S.card:ℝ) ≤ D)
    (hk : 11/25 ≤ k) (hl : 11/25 ≤ l ∧ l ≤ 2)
    (hx : Box S X) (hy : Box S Y) (hkl : |k-l| ≤ (d+1 : ℝ)*δ)
    (hc : ∀ j ∈ S, |X j - Y j| ≤ mErr δ (d+1)) :
    |update D k S X - update D (hard D l S Y) S Y| ≤ mErr δ d := by
  have hD : 0 < D := by linarith
  have hδ' : 0 ≤ δ := (by positivity : 0 ≤ 1/D).trans hδ
  have hK : 3/7 ≤ k := by linarith
  have hL := hard_bounds hd hl hy
  have hkl' : |k - hard D l S Y| ≤ (d+2 : ℝ)*δ := by
    rw [hard, ← sub_add]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (avoid_le hd hy)) hD.le)]
    linarith [div_le_div_of_nonneg_right (show 1 - avoid D S Y ≤ 1 by
      linarith [avoid_pos hd hy]) hD.le]
  have hm := contraction hd hs hK hx hy (by unfold mErr; positivity) hc
  have hp := parameter_error hd hK hL.1 hy
  refine (abs_sub_le _ (update D k S Y) _).trans ?_
  unfold mErr at *
  push_cast at hm
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hδ']

lemma signed_step (hd : 400 ≤ D) (hδ : 1/D ≤ δ) (hs : (S.card:ℝ) ≤ D)
    (hl : 3/7 ≤ l) (hx : Box S X) (hy : Box S Y)
    (hY : y = update D l S Y) (hb : 0 ≤ y ∧ y ≤ 2)
    {s t u v : ℝ} {r b : V → ℝ}
    (hcolor : s = -u - ∑ j ∈ S, odds D (X j)*r j)
    (hideal : t = (1-prob D y)*(-v - ∑ j ∈ S, odds D (Y j)*b j))
    (hn : |s| ≤ 1) (hn' : ∀ j ∈ S, |r j| ≤ 1)
    (hu : |u-v| ≤ (d+1 : ℝ)*δ)
    (hc : ∀ j ∈ S, |X j - Y j| ≤ mErr δ (d+1))
    (ht : ∀ j ∈ S, Y j * |r j - b j| ≤ sErr δ (d+1)) :
    y * |s-t| ≤ sErr δ d := by
  have hD : 0 < D := by linarith
  have hδ' : 0 ≤ δ := (by positivity : 0 ≤ 1/D).trans hδ
  have hp := prob_bound hd hb
  have hp' : prob D y ≤ 4*δ := by
    calc
      _ ≤ 4/D := div_le_div_of_nonneg_right (by nlinarith [hb.1,hb.2]) hD.le
      _ ≤ _ := by rw [← mul_one_div]; linarith
  let P := ∑ j ∈ S, (odds D (X j) - odds D (Y j)) * r j
  let Q := ∑ j ∈ S, odds D (Y j) * (r j - b j)
  have he : s-t = (1-prob D y)*((v-u)-P-Q) + prob D y*s := by
    have eq : P+Q = (∑ j ∈ S, odds D (X j)*r j) - (∑ j ∈ S, odds D (Y j)*b j) := by
      unfold P Q
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [hcolor, hideal, ← sub_add_eq_sub_sub (v-u) P Q, eq]
    ring
  have he' : |s-t| ≤ |v-u|+|P|+|Q|+4*δ := by
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hp.1,
      abs_of_nonneg (by linarith [hp.2] : 0 ≤ 1-prob D y)]
    apply add_le_add _ ((mul_le_of_le_one_right hp.1 hn).trans hp')
    apply (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hp.1])).trans
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hm : |P| ≤ 8*mErr δ (d+1) := odds_sum hd hs hx hy (by unfold mErr; positivity) hc hn'
  have ht' : y*|Q| ≤ 24/25 * sErr δ (d+1) :=
    weighted_sum hd hs hl hy hY (by unfold sErr; positivity) (t := fun j => r j - b j) ht
  have hu' := mul_le_mul hb.2 hu (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have hm' := mul_le_mul hb.2 hm (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  rw [abs_sub_comm] at hu'
  apply (mul_le_mul_of_nonneg_left he' hb.1).trans
  unfold mErr sErr at *
  push_cast at *
  linarith only [hm',hu',ht',hδ',mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hδ',
    mul_le_mul_of_nonneg_right hb.2 hδ']

/-- Synchronized finite cavity trees on allowed slots. The parameters K,H
are frozen throughout the ideal recursion. The coloring parameters L,U
vary and need only change by δ at each single cavity step. On removed
coordinates they may keep their previous values. At the current coloring
root k denotes κ/D, and u includes the signed error of anchoring g.

The indices are the current parameters L,U, site i, both scaled marginal
coordinates x,y and both normalized signed quantities s,t. -/
inductive Tree (D δ : ℝ) (K H : V → ℝ) :
    (V → ℝ) → (V → ℝ) → V → ℝ → ℝ → ℝ → ℝ → Prop where
  | branch {L U : V → ℝ} {i : V} {x y s t : ℝ}
      (S : Finset V) (hs : (S.card:ℝ) ≤ D)
      (k u : ℝ) (hK : 11/25 ≤ K i ∧ K i ≤ 2) (hk : 11/25 ≤ k ∧ k ≤ 2)
      (hk' : |k - L i| ≤ δ) (hu : |u - U i| ≤ δ)
      (X Y r b : V → ℝ)
      (L' U' : V → V → ℝ)
      (h₁ : ∀ j ∈ S, ∀ v, |L' j v - L v| ≤ δ)
      (h₂ : ∀ j ∈ S, ∀ v, |U' j v - U v| ≤ δ)
      (child : ∀ j ∈ S, Tree D δ K H (L' j) (U' j) j (X j) (Y j) (r j) (b j))
      (hx : x = update D k S X)
      (hy : y = update D (hard D (K i) S Y) S Y)
      (hn : |s| ≤ 1)
      (hcolor : s = -u - ∑ j ∈ S, odds D (X j)*r j)
      (hideal : t = (1-prob D y)*(-H i - ∑ j ∈ S, odds D (Y j)*b j)) :
      Tree D δ K H L U i x y s t

variable {L U : V → ℝ} {i : V} {s t : ℝ}

structure Bound (D δ x y s t : ℝ) (d : ℕ) : Prop where
  color_box : 0 ≤ x ∧ x ≤ 2
  ideal_box : 0 ≤ y ∧ y ≤ 2
  lower : 1/32 ≤ y
  norm : |s| ≤ 1
  marginal : |x-y| ≤ mErr δ d
  signed : y*|s-t| ≤ sErr δ d

/-- Joint comparison on a tree of arbitrary finite height. -/
theorem Tree.compare (h : Tree D δ K H L U i x y s t) (hd : 400 ≤ D)
    (hδ : 1/D ≤ δ) (hL : ∀ j, |L j - K j| ≤ d*δ)
    (hU : ∀ j, |U j - H j| ≤ d*δ) : Bound D δ x y s t d := by
  induction h generalizing d with
  | @branch L U i x y s t S hs k u hK hk hk' hu X Y r b L' U' h₁ h₂ child hx hy hn hcolor hideal ih =>
    have ch (j) (hj : j ∈ S) : Bound D δ (X j) (Y j) (r j) (b j) (d+1) := by
      apply ih j hj
      · intro v
        refine (abs_sub_le _ (L v) _).trans ?_
        push_cast
        linarith [h₁ j hj v, hL v]
      · intro v
        refine (abs_sub_le _ (U v) _).trans ?_
        push_cast
        linarith [h₂ j hj v, hU v]
    have hX : Box S X := fun j hj => (ch j hj).color_box
    have hY : Box S Y := fun j hj => (ch j hj).ideal_box
    have hB := hard_bounds hd hK hY
    have hxb := update_box hd hs (k := k) ⟨by linarith [hk.1], by linarith [hk.2]⟩ hX
    have hyb := update_box hd hs hB hY
    rw [← hx] at hxb
    rw [← hy] at hyb
    have hx' : 0 ≤ x ∧ x ≤ 2 := ⟨by linarith [hxb.1],hxb.2⟩
    have hy' : 0 ≤ y ∧ y ≤ 2 := ⟨by linarith [hyb.1],hyb.2⟩
    refine ⟨hx',hy',hyb.1,hn,?_,?_⟩
    · rw [hx,hy]
      apply m_step hd hδ hs hk.1 hK hX hY _ (fun j hj => (ch j hj).marginal)
      linarith [abs_sub_le k (L i) (K i), hL i]
    · apply signed_step hd hδ hs hB.1 hX hY hy hy' hcolor hideal hn
        (fun j hj => (ch j hj).norm) _ (fun j hj => (ch j hj).marginal)
        (fun j hj => (ch j hj).signed)
      linarith [abs_sub_le u (U i) (H i), hU i]

theorem Tree.root (h : Tree D δ K H K H i x y s t) (hd : 400 ≤ D)
    (hδ : 1/D ≤ δ) : Bound D δ x y s t 0 :=
  h.compare hd hδ (by simp) (by simp)

theorem Tree.transfer (h : Tree D δ K H K H i x y s t) (hd : 400 ≤ D)
    (hδ : 1/D ≤ δ) :
    D*|prob D x - prob D y| ≤ 20000*δ ∧ |s-t| ≤ 160000000*δ := by
  have b := h.root hd hδ
  constructor
  · have h₁ := m_error hd b.color_box b.ideal_box b.marginal
    norm_num [mErr] at h₁
    linarith
  have h₂ := b.signed
  norm_num [sErr] at h₂
  linarith [mul_le_mul_of_nonneg_right b.lower (abs_nonneg (s-t))]

/-- The scaled response in a hard-core layer has norm at most 50 times
the source norm. This uses only the ideal recurrence and the row bound. -/
theorem Tree.layer (h : Tree D δ K H L U i x y s t) (hd : 400 ≤ D)
    {a : ℝ} (ha : 0 ≤ a) (hH : ∀ v, |H v| ≤ a) :
    (0 ≤ y ∧ y ≤ 2) ∧ 1/32 ≤ y ∧ y*|t| ≤ 50*a := by
  induction h with
  | @branch L U i x y s t S hs k u hK hk hk' hu X Y r b L' U' h₁ h₂ child hx hy hn hcolor hideal ih =>
    have hY : Box S Y := fun j hj => (ih j hj).1
    have hB := hard_bounds hd hK hY
    have h := update_box hd hs hB hY
    rw [← hy] at h
    have hb : 0 ≤ y ∧ y ≤ 2 := ⟨by linarith [h.1],h.2⟩
    have hp := prob_bound hd hb
    have hw := weighted_sum hd hs hB.1 hY hy (show 0 ≤ 50*a by positivity)
      (t := b) (fun j hj => (ih j hj).2.2)
    refine ⟨hb,h.1,?_⟩
    rw [hideal, abs_mul, abs_of_nonneg (by linarith [hp.2] : 0 ≤ 1-prob D y)]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (abs_nonneg _) (show 1-prob D y ≤ 1 by linarith [hp.1])) hb.1)
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hb.1)
    rw [abs_neg, mul_add]
    linarith [mul_le_mul hb.2 (hH i) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

theorem Tree.single (h : Tree D δ K H L U i x y s t) (hd : 400 ≤ D)
    {a : ℝ} (ha : 0 ≤ a) (hH : ∀ v, |H v| ≤ a) :
    |t| ≤ 1600*a := by
  obtain ⟨_,hl,he⟩ := h.layer hd ha hH
  linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg t)]

end CountingColoring.Cavity
