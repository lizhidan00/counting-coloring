module

public import CountingColoring.GeneratorRows
public import CountingColoring.CavityList

/-!
# Connecting the exact coloring comparison to Poisson solutions

The larger state space used for the generator includes all subsets of
vertices. At a missing color its activity is zero. Restricting to the
positive support gives exactly the independent-set covariance used
in the cavity comparison.

The marginal comparison already controls the total layer occupancy.
It precedes the inverse estimate, so it supplies the diagonal witness
without using any conclusion of the inverse theorem.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset HC HC.Gen Transport
variable {n q : ℕ} {D δ : ℝ} {K H : Fin n → ℝ}
  {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q}
  {c : Fin q} {g : Coloring n q → ℝ}

def activity (D : ℝ) (K : Fin n → ℝ) (L : Lists n q) (c : Fin q) (i : Fin n) :=
  if c ∈ L i then 1/(D*K i-1) else 0

lemma act_nonneg (hd : 400 ≤ D) (hk : ∀ i, 11/25 ≤ K i) (L : Lists n q)
    (c : Fin q) (i : Fin n) : 0 ≤ activity D K L c i := by
  have h : 0 < D*K i-1 := by nlinarith [hk i]
  unfold activity
  split <;> positivity

lemma act_le (hd : 400 ≤ D) (hk : ∀ i, 11/25 ≤ K i) (L : Lists n q)
    (c : Fin q) (i : Fin n) : activity D K L c i ≤ 3/D := by
  have h : 0 < D*K i-1 := by nlinarith [hk i]
  have hp : 0 < D := by linarith
  unfold activity
  split
  · rw [div_le_div_iff₀ h hp]
    nlinarith [hk i]
  positivity

lemma activity_wt (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ)
    (K : Fin n → ℝ) (L : Lists n q) (c : Fin q) (I : Sites n) :
    wt G (activity D K L c) I =
      if I ∈ Ideal.sets G (Color.allows L c) then Ideal.weight D K I else 0 := by
  classical
  by_cases hI : I ∈ Ideal.sets G (Color.allows L c)
  · obtain ⟨hs,hi⟩ := (Ideal.mem_sets G).mp hI
    rw [wt,ite_eq_left (show indep G I from hi),ite_eq_left hI,Ideal.weight]
    exact prod_congr rfl fun j hj => ite_eq_left (mem_filter.mp (hs hj)).2
  rw [ite_eq_right hI,wt]
  split
  · rename_i hi
    have hn : ¬I ⊆ Color.allows L c := fun hs => hI ((Ideal.mem_sets G).mpr ⟨hs,hi⟩)
    obtain ⟨j,hj,hn⟩ := not_subset.mp hn
    exact prod_eq_zero hj (ite_eq_right (fun hc => hn (mem_filter.mpr ⟨mem_univ _,hc⟩)))
  rfl

lemma activity_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ)
    (K : Fin n → ℝ) (L : Lists n q) (c : Fin q) (f : Sites n → ℝ) :
    ∑ I, wt G (activity D K L c) I * f I =
      ∑ I ∈ Ideal.sets G (Color.allows L c), Ideal.weight D K I * f I := by
  simp_rw [activity_wt,ite_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]

lemma activity_z (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ)
    (K : Fin n → ℝ) (L : Lists n q) (c : Fin q) :
    Z G (activity D K L c) = Sphere.mass (Ideal.sets G (Color.allows L c)) (Ideal.weight D K) := by
  simpa [Z,Sphere.mass] using activity_sum G D K L c (fun _ => 1)

lemma activity_p (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ)
    (K : Fin n → ℝ) (L : Lists n q) (c : Fin q) (i : Fin n) :
    p G (activity D K L c) i = Ideal.π G D K (Color.allows L c) i := by
  unfold p μ Ideal.π freq
  simp_rw [div_mul_eq_mul_div,← sum_div,activity_z,activity_sum]
  congr 1
  have he : hit (Ideal.sets G (Color.allows L c)) (Ideal.occurs i) =
      (Ideal.sets G (Color.allows L c)).filter fun I => i ∈ I := by
    ext I
    simp [Ideal.occurs]
  rw [he,Sphere.mass,sum_filter]
  exact sum_congr rfl fun I _ => by simp [X]

lemma activity_cov (hd : 400 ≤ D) (hk : ∀ i, 11/25 ≤ K i)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) (c : Fin q) (i j : Fin n) :
    Poisson.gram (μ G (activity D K L c)) (centered G (activity D K L c)) i j =
      Ideal.covariance G D K (Color.allows L c) i j := by
  let l := activity D K L c
  have he := Poisson.centered_gram (μ_sum G l (act_nonneg hd hk L c)) X i j
  change Poisson.gram (μ G l) (centered G l) i j =
    (∑ I, μ G l I * X i I * X j I) - p G l i * p G l j at he
  unfold Ideal.covariance
  rw [he,← activity_p,← activity_p]
  congr 1
  unfold μ Ideal.pair l
  simp_rw [div_mul_eq_mul_div,← sum_div,activity_z]
  congr 1
  simp_rw [mul_assoc,activity_sum]
  have hit' (S : Finset (Sites n)) (i : Fin n) :
      hit S (Ideal.occurs i) = S.filter fun I => i ∈ I := by ext I; simp [Ideal.occurs]
  rw [hit',hit',Sphere.mass,filter_filter,sum_filter]
  exact sum_congr rfl fun I _ => by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [X,hi,hj]

theorem occupancy (hd : 400 ≤ D) (hδ : 1/D ≤ δ)
    (hsmall : δ ≤ threshold 400) (hq : (q:ℝ) ≤ 2*D)
    (hdeg : ∀ j, (G.degree j:ℝ) ≤ D) (hk : ∀ j, 11/25 ≤ K j ∧ K j ≤ 2)
    (live : (solutions G L).Nonempty) (f : ∀ c, Local G L c g D δ K H) (i : Fin n) :
    1/2 ≤ occ G (activity D K L) i ∧ occ G (activity D K L) i ≤ 2 := by
  have cmp := (forest hd hδ hq hdeg hk live f).comparison
  have hh := Response.layer_mass (cmp.prob i)
    (Response.marginal_error cmp.degree cmp.colors cmp.marginal_nonneg (cmp.marginal i))
  rw [abs_le] at hh
  unfold occ
  simp_rw [activity_p]
  norm_num [threshold] at hsmall
  constructor <;> linarith

/-- The only remaining condition on the simultaneous Poisson solutions
is the pair of local star inequalities in Section 6. -/
def Star (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (D : ℝ) (K H : Fin n → ℝ) : Prop :=
  ∀ u : Fin q → Sites n → ℝ,
    (∀ c, Poisson.Equation (Gen.L G (activity D K L c)) (u c)
      (centered G (activity D K L c)) H) →
    Scalar.StarInputs (Gen.Q G (activity D K L) u) (fun i => G.neighborFinset i) D K

theorem poisson_rows (hd : 400 ≤ D) (hδ : 1/D ≤ δ)
    (hsmall : δ ≤ threshold 400) (hq : (q:ℝ) ≤ 2*D)
    (hdeg : ∀ j, (G.degree j:ℝ) ≤ D) (hk : ∀ j, 11/25 ≤ K j ∧ K j ≤ 2)
    (live : (solutions G L).Nonempty) (f : ∀ c, Local G L c g D δ K H) (hs : Star G L D K H) :
    Nonempty (Rows G L D 400 K H) := by
  have hk' := fun j => (hk j).1
  have hn := act_nonneg hd hk' L
  choose u hu using fun c => exists_poisson G (activity D K L c) (hn c) H
  refine ⟨⟨Gen.Q G (activity D K L) u,support G _ u hn, Gen.diagonal G _ u hn,
    witness G _ u hd hdeg hn (act_le hd hk' L) hu (occupancy hd hδ hsmall hq hdeg hk live f),
    ?_,hs u hu⟩⟩
  intro i
  rw [Gen.row G (activity D K L) u hu]
  simp_rw [activity_cov hd hk' G L]
  rfl

variable {C : ℝ}

/-- Model-dependent inputs after eliminating the Poisson rows, the
diagonal witness, and the aggregate occupancy hypotheses. -/
def LocalStar (D q : ℕ) (C δ : ℝ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q),
    (∀ i, G.degree i ≤ D) → (∀ i, G.degree i + (q-D) ≤ (L i).card) →
    Below D q (10*C) (size G + 1) →
    ∀ g : Coloring n q → ℝ, UnitTest g →
    ∃ K H : Fin n → ℝ, (∀ i, 11/25 ≤ K i ∧ K i ≤ 2) ∧
      (∀ c, Nonempty (Shifts G L c (scaled C g) D δ K H)) ∧ Star G L D K H

theorem LocalStar.inputs {D : ℕ} (h : LocalStar D q C δ)
    (hd : 400 ≤ D) (h₁ : 36*D ≤ 25*q) (h₂ : q ≤ 2*D) (hC : 1 ≤ C)
    (hδ : 1/(D:ℝ) ≤ δ) (he : δ ≤ threshold 400) :
    Inputs D q C 400 δ := by
  intro n G inst L hdeg hs hyp g hg
  obtain ⟨K,H,hk,sh,hstar⟩ := h G L hdeg hs hyp g hg
  let f (c : Fin q) := (sh c).some.toLocal hd h₁ h₂ hC hdeg hs hg hyp
  have live : (solutions G L).Nonempty := solutions_nonempty G L (fun j => by have := hs j; omega)
  exact ⟨K,H,hk,sh,poisson_rows (by exact_mod_cast hd) hδ he (by exact_mod_cast h₂)
    (fun j => by exact_mod_cast hdeg j) hk live f hstar⟩

theorem LocalStar.list {D : ℕ} (h : LocalStar D q C δ)
    (hd : 400 ≤ D) (h₁ : 36*D ≤ 25*q) (h₂ : q ≤ 2*D) (hC : 1 ≤ C)
    (hδ : 1/(D:ℝ) ≤ δ) (he : δ ≤ threshold 400) : ListBound D q C :=
  list_bound hd h₁ h₂ hC (by norm_num) hδ he (h.inputs hd h₁ h₂ hC hδ he)

end CountingColoring.Cavity
