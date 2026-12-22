module

public import CountingColoring.CovarianceShift
public import CountingColoring.CavityChange
public import CountingColoring.CavityList

/-!
# One-step stability along the cavity recursion

The two laws admit one common conditional projection of the global test
onto the union of two neighborhoods and the deleted vertex. This leaves
covariances unchanged while keeping all fourth moments of order D².
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Moments Stability
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i j v : Fin n} {C δ T : ℝ}
    {g : Coloring n q → ℝ} {P : Sites n}

theorem moments_within {s : Finset (Coloring n q)} {f : Coloring n q → ℝ} {A : ℝ}
    (hp : P.card ≤ 3*D)
    (hm : centeredMoment s f 2 ≤ P.card * A^2 ∧
      centeredMoment s f 4 ≤ 4*(P.card:ℝ)^2 * A^4) :
    centeredMoment s f 2 ≤ 3*D*A^2 ∧ centeredMoment s f 4 ≤ 4*(3*(D:ℝ))^2*A^4 := by
  have hp' : (P.card : ℝ) ≤ 3*D := by exact_mod_cast hp
  exact ⟨hm.1.trans (by gcongr), hm.2.trans (by gcongr)⟩

theorem Reach.cov_stability (h : Reach G L c U B) (hi : i ∈ B) (hj : j ∈ neighbors G B i)
    (hD : 400 ≤ D) (hq : 36*D ≤ 25*q) (hC : 1 ≤ C)
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hb : Below D q (10*C) (size G+1)) (hg : UnitTest g) (hv : v ∈ U.erase i)
    (ht : 0 < T) :
    let U' := U.erase i
    let B' := next B (neighbors G B i) i j
    let s := Color.states G L c U B
    let t := Color.states G L c U' B'
    let a := available G L c U B v
    let a' := available G L c U' B' v
    let A := 2*(10*C)
    let V := 3*(D:ℝ)*A^2
    let M := 4*(3*(D:ℝ))^2*A^4
    |meanK G L c U B v - meanK G L c U' B' v| ≤ 100*C+1 ∧
    |cov s g a - cov t g a'| ≤ 64*M/T^2 + 2*T*A*(100*C) + (V/T + T) ∧
    |cov t g a'| ≤ V := by
  intro U' B' s t a a' A V M
  have hq' : D < q := by omega
  have hc : 0 ≤ 10*C := by linarith
  have h' : Reach G L c U' B' := h.pin hi hj
  have hsn : s.Nonempty := h.ne hd hq' hs
  have htn : t.Nonempty := h'.ne hd hq' hs
  let P := insert i (G.neighborFinset i ∪ G.neighborFinset v)
  have hpi : G.neighborFinset i ⊆ P := fun _ hx =>
    mem_insert_of_mem (mem_union_left _ hx)
  have hpv : G.neighborFinset v ⊆ P := fun _ hx =>
    mem_insert_of_mem (mem_union_right _ hx)
  have hp : P.card ≤ 3 * D := by
    have he := card_insert_le i (G.neighborFinset i ∪ G.neighborFinset v)
    have he' := card_union_le (G.neighborFinset i) (G.neighborFinset v)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at he'
    unfold P
    have := hd i
    have := hd v
    omega
  have au : UnitTest a := available_unit G L c U B v
  have au' : UnitTest a' := available_unit G L c U' B' v
  have ac : ∀ x, |a x - a' x| ≤ 1 := available_change hv G L c B j
  have al : Moments.Local s P a := available_local P hpv L c U B s
  have al' : Moments.Local t P a := available_local P hpv L c U B t
  have at' : Moments.Local t P a' := available_local P hpv L c U' B' t
  have hw : MeanShift s t (100*C) := fun _ hf => h.pin_shift hi hj hD hq hC hd hs hb hf
  refine ⟨(abs_sub_le (avg s a) (avg t a) (avg t a')).trans
    (add_le_add (hw a au) (avg_difference t a a' zero_le_one fun x _ => ac x)),?_⟩
  let F := Cavity.projection G L c U B P g
  have he : F = Cavity.projection G L c U' B' P g := shared (mem_insert_self _ _) hpi L c U B j g
  have hF : Lip A F := fun _ _ _ hxy => h.projection_lip hd hq' hs hc hb hg P hxy
  have ha : Lip A a := fun i x y hd => (au i x y hd).trans (by unfold A; linarith)
  have f₁ : centeredMoment s F 4 ≤ M :=
    (moments_within hp (h.projected hd hq' hs hc hb hg P)).2
  have f₂ : centeredMoment t F 2 ≤ V ∧ centeredMoment t F 4 ≤ M := by
    rw [he]
    exact moments_within hp (h'.projected hd hq' hs hc hb hg P)
  have a₁ : centeredMoment s a 4 ≤ M :=
    (moments_within (s := s) (f := a) (A := A) hp
      (local_moments hsn (h.bounded hd hq' hs hc hb au) al)).2
  have a₂ : centeredMoment t a 4 ≤ M :=
    (moments_within (s := t) (f := a) (A := A) hp
      (local_moments htn (h'.bounded hd hq' hs hc hb au) al')).2
  have a₃ : centeredMoment t a' 2 ≤ V :=
    (moments_within (s := t) (f := a') (A := A) hp
      (local_moments htn (h'.bounded hd hq' hs hc hb au') at')).1
  have es : cov s F a = cov s g a := cov_projection al g
  have et : cov t F a' = cov t g a' := by rw [he]; exact cov_projection at' g
  rw [← es,← et]
  refine ⟨(abs_sub_le _ (cov t F a) _).trans ?_,cov_abs htn f₂.1 a₃⟩
  exact add_le_add
    (cov_shift hsn htn hw (by unfold A; linarith) (by linarith) ht hF ha f₁ f₂.2 a₁ a₂)
    (cov_change ht f₂.1 _ _ ac htn)


namespace Stability

/-- A threshold uniform in the instances and test functions. We choose
the clipping level proportional to D, with a coefficient depending on
the requested error and the Lipschitz and mean-shift bounds. -/
theorem ratio_threshold {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∀ {D : ℕ}, D₀ ≤ D →
      ∃ T : ℝ, 0 < T ∧ ∀ m m' x x' : ℝ, (D:ℝ)/3 ≤ m → (D:ℝ)/3 ≤ m' →
        |m-m'| ≤ B+1 →
        |x-x'| ≤ 64*(4*(3*(D:ℝ))^2*A^4)/T^2 + 2*T*A*B + (3*D*A^2/T + T) →
        |x'| ≤ 3*D*A^2 → |m'/D-m/D| ≤ δ ∧ |x'/m' - x/m| ≤ δ := by
  let r := δ/(6*(2*A*B+1))
  have hr : 0 < r := by unfold r; positivity
  let E := 64*(4*3^2*A^4)/r^2 + 3*A^2/r + 9*A^2*(B+1)
  have he : 0 < E := by unfold E; positivity
  obtain ⟨D₀,hD₀⟩ := exists_nat_gt ((6*E + (B+1))/δ)
  refine ⟨D₀,?_⟩
  intro D hD
  have hd := hD₀.trans_le (Nat.cast_le.mpr hD)
  have dp : 0 < (D : ℝ) := (by positivity : 0 < (6*E + (B+1))/δ).trans hd
  rw [div_lt_iff₀ hδ] at hd
  refine ⟨r*D,by positivity,?_⟩
  intro m m' x x' hm hm' hm₁ hx hx'
  have hp : 0 < m := by linarith
  have hp' : 0 < m' := by linarith
  constructor
  · rw [← sub_div,abs_div,abs_of_pos dp,abs_sub_comm,div_le_iff₀ dp]
    linarith
  have hc : |x'/m'| ≤ 9*A^2 := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    linarith only [hx',mul_le_mul_of_nonneg_left hm' (sq_nonneg A)]
  rw [abs_sub_comm, show x/m - x'/m' = (x - x' - (x'/m')*(m-m'))/m by
    field_simp; ring,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply (add_le_add hx (mul_le_mul hc hm₁ (abs_nonneg _) (by positivity))).trans
  have e₁ : 64*(4*(3*(D:ℝ))^2*A^4)/(r*D)^2 + 2*(r*D)*A*B +
      (3*D*A^2/(r*D) + r*D) + 9*A^2*(B+1) = E + (r*(2*A*B+1))*D := by
    unfold E
    field_simp; ring
  have e₂ : r*(2*A*B+1) = δ/6 := by
    unfold r; field_simp
  rw [e₁,e₂]
  linarith only [hb,hd,mul_le_mul_of_nonneg_left hm hδ.le]

end Stability

theorem scaled_shiftProfile (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Lists n q) (c : Fin q) (C : ℝ) (g : Coloring n q → ℝ) (U B : Sites n)
    (v : Fin n) :
    shiftProfile G L c (scaled C g) U B v = shiftProfile G L c g U B v / (10*C) := by
  unfold shiftProfile cov scaled
  simp_rw [div_mul_eq_mul_div,avg_div]
  ring

theorem change_threshold (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∀ {n q D : ℕ}, D₀ ≤ D → 36*D ≤ 25*q →
    ∀ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q},
    (∀ i, G.degree i ≤ D) → (∀ i, G.degree i + (q-D) ≤ (L i).card) →
    Below D q (10*C) (size G+1) → ∀ {g : Coloring n q → ℝ}, UnitTest g →
    ∀ {c U B i j}, Reach G L c U B → i ∈ B → j ∈ neighbors G B i →
    ∀ v ∈ U.erase i,
    |meanK G L c (U.erase i) (next B (neighbors G B i) i j) v / D -
      meanK G L c U B v / D| ≤ δ ∧
    |shiftProfile G L c (scaled C g) (U.erase i) (next B (neighbors G B i) i j) v -
      shiftProfile G L c (scaled C g) U B v| ≤ δ := by
  obtain ⟨D₀,hD₀⟩ := ratio_threshold (show 0 < 2*(10*C) by linarith)
    (show 0 < 100*C by linarith) hδ
  refine ⟨max D₀ 400,?_⟩
  intro n q D hD hq G _ L hd hs hb g hg c U B i j h hi hj v hv
  obtain ⟨hD₀',hd₄⟩ := max_le_iff.mp hD
  obtain ⟨T,ht,hm⟩ := hD₀ hD₀'
  have hq' : D < q := by omega
  have hlow : (D:ℝ)/3 ≤ ((q-D:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : D ≤ (q-D)*3)
  have hl := hlow.trans (h.meanK_lower hd hq' hs (mem_of_mem_erase hv))
  have hl' := hlow.trans ((h.pin hi hj).meanK_lower hd hq' hs hv)
  obtain ⟨hh,hx,hy⟩ := h.cov_stability hi hj hd₄ hq hC hd hs hb hg hv ht
  obtain ⟨hk,hb'⟩ := hm _ _ _ _ hl hl' hh hx hy
  refine ⟨hk,?_⟩
  rw [scaled_shiftProfile,scaled_shiftProfile,← sub_div,abs_div,abs_of_pos (by linarith : 0 < 10*C)]
  exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 10*C)).trans hb'

end CountingColoring.Cavity
