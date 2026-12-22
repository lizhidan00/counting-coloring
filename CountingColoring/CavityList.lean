module

public import CountingColoring.CavityBootstrap
public import CountingColoring.Star

/-!
# Local analytic inputs imply the uniform list bound

At a fixed degree sum the induction hypothesis gives the rough response
bound 10 C, so the arguments establishing local stability may use this
constant. The error needed below depends on the diagonal-witness constant
but is independent of n and of the number of cavity steps.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Separation Response Inverse
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i : Fin n} {C δ J : ℝ}
    {g : Coloring n q → ℝ} {K H : Fin n → ℝ}

def scaled (C : ℝ) (g : Coloring n q → ℝ) (x : Coloring n q) := g x / (10*C)

/-- Finite one-step hypotheses of Section 3. The anchor error is absorbed
in the second coordinate of site. No marginal comparison is assumed. -/
structure Shifts (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (c : Fin q) (g : Coloring n q → ℝ) (D δ : ℝ) (K H : Fin n → ℝ) where
  a : Sites n → Sites n → Fin n → ℝ
  b : Sites n → Sites n → Fin n → ℝ
  a0 : a univ (Color.allows L c) = K
  b0 : b univ (Color.allows L c) = H
  site : ∀ {U B i}, Reach G L c U B → i ∈ B →
    |Color.k G L c D U B i - a U B i| ≤ δ ∧ |Color.u G L c g U B i - b U B i| ≤ δ
  change : ∀ {U B i j}, Reach G L c U B → i ∈ B → j ∈ neighbors G B i →
    ∀ v ∈ U.erase i,
      |a (U.erase i) (next B (neighbors G B i) i j) v - a U B v| ≤ δ ∧
      |b (U.erase i) (next B (neighbors G B i) i j) v - b U B v| ≤ δ

omit [DecidableRel G.Adj] in
theorem scale_s (G : SimpleGraph (Fin n)) (L : Lists n q) (c : Fin q) (C : ℝ)
    (g : Coloring n q → ℝ) (U B : Sites n) (i : Fin n) :
    Color.s G L c (scaled C g) U B i = Color.s G L c g U B i / (10*C) := by
  unfold Color.s Cavity.resp scaled
  simp_rw [mean_eq,avg_div,sub_div]

def Shifts.toLocal (f : Shifts G L c (scaled C g) D δ K H)
    (hD : 400 ≤ D) (h₁ : 36*D ≤ 25*q) (h₂ : q ≤ 2*D) (hC : 1 ≤ C)
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hg : UnitTest g) (hyp : Below D q (10*C) (size G + 1)) :
    Local G L c (scaled C g) D δ K H where
  a := f.a
  b := f.b
  a0 := f.a0
  b0 := f.b0
  live h hi := h.live hd (by omega) hs hi
  norm := by
    intro U B i h hi
    have he : size (residual G Uᶜ) ≤ size G :=
      sum_le_sum fun j _ => (Nat.le_add_right _ _).trans (deg G Uᶜ j)
    have hb := h.response hi hyp (Nat.lt_succ_of_le he) hd (by omega) hs hg
    have hp : 0 < 10*C := by linarith
    rw [scale_s,abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr hb
  palette := by
    intro U B i h hi
    exact Color.k_bounds hD h₁ h₂ (hs i) hi (h.sub.1 hi) (h.live hd (by omega) hs hi)
  at_site := f.site
  change := f.change

/-- The generator row hypotheses and the two local star inequalities,
with the covariance matrix fixed by the actual independent-set law. -/
structure Rows (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (D J : ℝ) (K H : Fin n → ℝ) where
  Q : Fin n → Fin n → ℝ
  support : ∀ i, negative Q i ⊆ G.neighborFinset i
  diagonal : ∀ i, 0 ≤ Q i i
  witness : ∀ i, ∃ j, (H i)^2 ≤ J * Q j j
  row : ∀ i, (∑ j, Q i j) = H i * total
    (fun c => Ideal.covariance G D K (Color.allows L c)) H i
  star : Scalar.StarInputs Q (fun i => G.neighborFinset i) D K

/-- The only model-dependent inputs of the bootstrap theorem. -/
def Inputs (D q : ℕ) (C J δ : ℝ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q),
    (∀ i, G.degree i ≤ D) → (∀ i, G.degree i + (q-D) ≤ (L i).card) →
    Below D q (10*C) (size G + 1) →
    ∀ g : Coloring n q → ℝ, UnitTest g →
    ∃ K H : Fin n → ℝ, (∀ i, 11/25 ≤ K i ∧ K i ≤ 2) ∧
      (∀ c, Nonempty (Shifts G L c (scaled C g) D δ K H)) ∧ Nonempty (Rows G L D J K H)

lemma tighter (hδ : 0 ≤ δ) (hJ : 0 ≤ J) (hs : δ ≤ threshold J) :
    160000000*δ + 1600*(11998*J*budget (20000*δ) (160000000*δ)) ≤ 1/10 := by
  rw [threshold, le_div_iff₀ (by positivity)] at hs
  have hh : 40000*δ ≤ 1 := by linarith [mul_nonneg hδ hJ]
  have hb : budget (20000*δ) (160000000*δ) ≤ 321000000*δ := by
    unfold budget
    nlinarith
  linarith [mul_nonneg hδ hJ, mul_le_mul_of_nonneg_left hb hJ]

theorem bootstrap (hD : 400 ≤ D) (h₁ : 36*D ≤ 25*q) (h₂ : q ≤ 2*D)
    (hC : 1 ≤ C) (hJ : 0 ≤ J) (hδ : 1/(D:ℝ) ≤ δ) (he : δ ≤ threshold J)
    (h : Inputs D q C J δ) (hyp : Below D q C (size G))
    (hd : ∀ j, G.degree j ≤ D) (hs : ∀ j, G.degree j + (q-D) ≤ (L j).card)
    (hc : c ∈ L i) (hg : UnitTest g) :
    |avg (pinned (solutions G L) i c) g - avg (solutions G L) g| ≤ C := by
  have hD' : (400:ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0:ℝ) < D := by linarith
  have hδ' : 0 ≤ δ := (by positivity : 0 ≤ 1/(D:ℝ)).trans hδ
  have htol : 1/(D:ℝ) ≤ Scalar.tol := by
    rw [threshold,le_div_iff₀ (by positivity)] at he
    apply hδ.trans
    unfold Scalar.tol
    linarith [mul_nonneg hδ' hJ]
  have hcoarse : Below D q (10*C) (size G+1) := hyp.step hD h₁ hC
  obtain ⟨K,H,hk,sh,⟨row⟩⟩ := h G L hd hs hcoarse g hg
  let f (c : Fin q) := (sh c).some.toLocal hD h₁ h₂ hC hd hs hg hcoarse
  have hn : (solutions G L).Nonempty := solutions_nonempty G L (fun j => by have := hs j; omega)
  have hd' (j) : (G.degree j:ℝ) ≤ D := by exact_mod_cast hd j
  have hn' (j) : ((G.neighborFinset j).card : ℝ) ≤ D := by simpa using hd' j
  have hf := forest hD' hδ (by exact_mod_cast h₂) hd' hk hn f
  have hstar := Scalar.star_bounds (N := fun i => G.neighborFinset i) hp hn' row.support (fun j => (hk j).1) htol row.star
  have hl := fun j => Scalar.size_ratio (show Scalar.r ≤ K j from (hk j).1)
  have hi : i ∈ Color.allows L c := mem_filter.mpr ⟨mem_univ _,hc⟩
  have hy := ((f c).root hD' hδ' hk hd' hi).root hD' hδ
  have hpi : 0 < Ideal.π G D K (Color.allows L c) i := by
    rw [← Ideal.y_prob G hD' (fun j => (hk j).1)]
    apply div_pos _ hp
    exact sq_pos_of_pos (by linarith [hy.lower])
  have est := hf.comparison.response_bound (K := 11998*J) (by positivity)
    (fun _ hR hX => inverse_bound (N := fun i => G.neighborFinset i) hp hn' row.support row.diagonal
      (fun i => (hl i).1) (fun i => (hl i).2) hJ hR hX row.witness row.row hstar)
    hf.single i c hpi
  have fin := est.trans (tighter hδ' hJ he)
  have hp' : 0 < 10*C := by linarith
  rw [Color.response,ite_eq_left hc,scale_s,root_eq,abs_div,abs_of_pos hp',div_le_iff₀ hp'] at fin
  linarith

theorem list_bound (hD : 400 ≤ D) (h₁ : 36*D ≤ 25*q) (h₂ : q ≤ 2*D)
    (hC : 1 ≤ C) (hJ : 0 ≤ J) (hδ : 1/(D:ℝ) ≤ δ) (he : δ ≤ threshold J)
    (h : Inputs D q C J δ) : ListBound D q C := by
  have aux (m : ℕ) : Below D q C m := by
    induction m with
    | zero =>
      intro n G inst hsize
      omega
    | succ m ih =>
      intro n G inst hsize L hd hs i c hc g hg
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hsize) with hlt | heq
      · exact ih G hlt L hd hs i c hc g hg
      subst m
      exact bootstrap hD h₁ h₂ hC hJ hδ he h ih hd hs hc hg
  intro n G inst
  exact aux (size G + 1) G (Nat.lt_succ_self _)

end CountingColoring.Cavity
