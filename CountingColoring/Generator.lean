module

public import CountingColoring.HardCore
public import CountingColoring.Poisson
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite hard-core generators and existence of Poisson solutions

All functions are defined on the whole powerset, including sets of mass
zero. An occupied vertex with a currently occupied neighbor can only occur
off the support. Giving such a vertex death rate 1+λ instead of 1 ensures
scaled idempotence on the whole function space. All inner products retain
the prescribed rates on the support.

A maximum principle proves existence of the Poisson solution. From any
configuration there is a positive-rate deletion path to the empty set,
including when some activities vanish.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.HC.Gen
open Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) (l : V → ℝ)

open Classical in
def rate (i : V) (I : Finset V) : ℝ :=
  (1+l i)*X i I - if free G i I then l i else 0

def delta (i : V) (u : Finset V → ℝ) (I : Finset V) :=
  u (insert i I) - u (I.erase i)

def L (i : V) (u : Finset V → ℝ) (I : Finset V) := rate G l i I * delta i u I

lemma rate_support (i : V) (I : Finset V) (hi : indep G I) :
    rate G l i I = Y G l i I := by
  by_cases h : i ∈ I
  · have he : free G i I := fun j hj => hi i h j hj
    simp [rate,X,Y,h,he]
  simp [rate,X,Y,h]
  split <;> simp_all

lemma delta_insert (i : V) (u : Finset V → ℝ) (I : Finset V) :
    delta i u (insert i I) = delta i u I := by
  by_cases hi : i ∈ I <;> simp [delta,hi]

lemma delta_erase (i : V) (u : Finset V → ℝ) (I : Finset V) :
    delta i u (I.erase i) = delta i u I := by
  by_cases hi : i ∈ I <;> simp [delta,hi]

lemma free_insert {i j : V} (hn : ¬G.Adj i j) (I : Finset V) :
    free G i (insert j I) ↔ free G i I := by
  simp [free,hn]

lemma free_erase {i j : V} (hn : ¬G.Adj i j) (I : Finset V) :
    free G i (I.erase j) ↔ free G i I := by
  constructor
  · intro h k hk
    by_cases he : k = j
    · subst k; exact hn
    exact h _ (mem_erase.mpr ⟨he,hk⟩)
  exact fun h k hk => h _ (mem_of_mem_erase hk)

lemma rate_diff (i : V) (I : Finset V) :
    rate G l i (insert i I) - rate G l i (I.erase i) = 1 + l i := by
  have hn : ¬G.Adj i i := fun h => h.ne rfl
  by_cases he : free G i I
  · simp [rate,X,(free_insert G hn I).mpr he,(free_erase G hn I).mpr he]
  simp [rate,X,mt (free_insert G hn I).mp he,mt (free_erase G hn I).mp he]

lemma proj : Poisson.ScaledProjections (L G l) (fun i => 1+l i) := by
  intro i f
  funext I
  unfold L
  rw [show delta i (fun J => rate G l i J * delta i f J) I =
      (1+l i) * delta i f I by
    rw [← rate_diff G l i I,sub_mul]
    exact congrArg₂ (·-·) (congrArg (rate G l i (insert i I) * ·) (delta_insert i f I))
      (congrArg (rate G l i (I.erase i) * ·) (delta_erase i f I))]
  ring

lemma rate_insert {i j : V} (hne : i ≠ j) (hn : ¬G.Adj i j) (I : Finset V) :
    rate G l i (insert j I) = rate G l i I := by
  by_cases he : free G i I
  · simp [rate,X,hne,he,(free_insert G hn I).mpr he]
  simp [rate,X,hne,he,mt (free_insert G hn I).mp he]

lemma rate_erase {i j : V} (hne : i ≠ j) (hn : ¬G.Adj i j) (I : Finset V) :
    rate G l i (I.erase j) = rate G l i I := by
  by_cases he : free G i I
  · simp [rate,X,hne,he,(free_erase G hn I).mpr he]
  simp [rate,X,hne,he,mt (free_erase G hn I).mp he]

lemma commute {i j : V} (hn : ¬G.Adj i j) (f : Finset V → ℝ) :
    L G l i (L G l j f) = L G l j (L G l i f) := by
  by_cases he : i = j
  · subst i; rfl
  have hn' : ¬G.Adj j i := fun h => hn h.symm
  funext I
  simp only [L,delta]
  rw [rate_insert G l he hn,rate_erase G l he hn,rate_insert G l (Ne.symm he) hn',
    rate_erase G l (Ne.symm he) hn',erase_insert_of_ne he,erase_insert_of_ne (Ne.symm he),
    insert_comm i j,erase_right_comm (a := i) (b := j)]
  ring

variable [Fintype V]

lemma support_mul (i : V) (I : Finset V) :
    μ G l I * rate G l i I = μ G l I * Y G l i I := by
  by_cases hi : indep G I
  · rw [rate_support G l i I hi]
  simp [μ,wt,hi]

/-- The Dirichlet form counts every occupied-site deletion exactly once. -/
theorem dirichlet (i : V) (u v : Finset V → ℝ) :
    Poisson.pair (μ G l) (L G l i u) v =
      ∑ I, μ G l I * X i I * (delta i u I * delta i v I) := by
  unfold Poisson.pair L
  simp_rw [← mul_assoc,support_mul,mul_assoc (μ G l _ * Y G l _ _)]
  rw [by_parts G l i (fun I => delta i u I * v I)]
  apply sum_congr rfl
  intro I _
  rw [delta_erase]
  by_cases hi : i ∈ I
  · rw [show delta i v I = v I - v (I.erase i) by simp [delta,hi]]
    ring
  simp [X,hi]

lemma symmetric : Poisson.SymmetricUpdates (μ G l) (L G l) := by
  intro i u v
  rw [Poisson.pair_comm _ u,dirichlet,dirichlet]
  exact sum_congr rfl fun I _ => by ring

lemma kill (i j : V) (h : i ≠ j) : L G l i (centered G l j) = 0 := by
  ext I
  simp [L,delta,centered,X,h.symm]

lemma test (i : V) : L G l i (centered G l i) = rate G l i := by
  ext I
  simp [L,delta,centered,X]

lemma mass_eq (i : V) :
    Poisson.mass (μ G l) (L G l) (centered G l) i = p G l i := by
  unfold Poisson.mass
  rw [dirichlet]
  simp [p,delta,centered,X]

lemma mean_zero (i : V) (f : Finset V → ℝ) : ∑ I, μ G l I * L G l i f I = 0 := by
  have h := dirichlet G l i f (fun _ => 1)
  simpa [Poisson.pair,delta] using h

def reg : (Finset V → ℝ) →ₗ[ℝ] (Finset V → ℝ) where
  toFun f I := (∑ i, L G l i f I) + ∑ J, μ G l J * f J
  map_add' := by
    intro u v
    funext I
    simp only [L,delta,Pi.add_apply]
    simp_rw [add_sub_add_comm,mul_add,sum_add_distrib]
    ring
  map_smul' := by
    intro a u
    funext I
    simp only [L,delta,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [mul_add,mul_sum,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring

lemma reg_mean (hl : ∀ i, 0 ≤ l i) (u : Finset V → ℝ) :
    ∑ I, μ G l I * reg G l u I = ∑ I, μ G l I * u I := by
  change ∑ I, μ G l I * ((∑ i, L G l i u I) + ∑ J, μ G l J * u J) = _
  simp_rw [mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm]
  simp_rw [mean_zero]
  simp only [sum_const_zero,zero_add]
  simp_rw [← mul_sum,← sum_mul,μ_sum G l hl,one_mul]

/-- A harmonic function attaining its maximum at I attains the same
maximum at the empty configuration. -/
lemma max_empty (hl : ∀ i, 0 ≤ l i) (u : Finset V → ℝ)
    (hu : ∀ I, ∑ i, L G l i u I = 0)
    (I : Finset V) (hI : ∀ J, u J ≤ u I) : u I = u ∅ := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h|⟨k,hk⟩
    · rw [h]
    have hpos (i : V) (hi : i ∈ I) : 0 < rate G l i I := by
      simp [rate,X,hi]
      split <;> linarith [hl i]
    have nn (i : V) (_ : i ∈ univ) : 0 ≤ L G l i u I := by
      by_cases hi : i ∈ I
      · apply mul_nonneg (hpos i hi).le
        rw [delta,insert_eq_of_mem hi]
        exact sub_nonneg.mpr (hI _)
      apply mul_nonneg_of_nonpos_of_nonpos
      · simp [rate,X,hi]
        split <;> linarith [hl i]
      rw [delta,erase_eq_of_notMem hi]
      exact sub_nonpos.mpr (hI _)
    have e := (sum_eq_zero_iff_of_nonneg nn).mp (hu I) k (mem_univ _)
    have e' := (mul_eq_zero.mp e).resolve_left (hpos k hk).ne'
    rw [delta,insert_eq_of_mem hk] at e'
    rw [sub_eq_zero.mp e']
    exact ih _ (erase_ssubset hk) (fun J => (hI J).trans_eq (sub_eq_zero.mp e'))

lemma reg_inj (hl : ∀ i, 0 ≤ l i) : Function.Injective (reg G l) := by
  intro f g he
  let u := f-g
  have hu : reg G l u = 0 := by rw [map_sub,he,sub_self]
  have hmean : ∑ I, μ G l I * u I = 0 := by rw [← reg_mean G l hl,hu]; simp
  have hsum (I) : ∑ i, L G l i u I = 0 := by
    have h := congrFun hu I
    change (∑ i, L G l i u I) + (∑ J, μ G l J * u J) = 0 at h
    simpa [hmean] using h
  have hneg (I) : ∑ i, L G l i (-u) I = 0 := by
    rw [← neg_zero,← hsum I,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [L,delta,Pi.neg_apply]
    ring
  obtain ⟨I,_,hI⟩ := univ.exists_max_image u univ_nonempty
  obtain ⟨J,_,hJ⟩ := univ.exists_max_image (-u) univ_nonempty
  have h₁ := max_empty G l hl u hsum I (fun B => hI B (mem_univ _))
  have h₂ := max_empty G l hl (-u) hneg J (fun B => hJ B (mem_univ _))
  have all (B) : u B = u ∅ := by
    exact le_antisymm ((hI B (mem_univ _)).trans_eq h₁)
      (neg_le_neg_iff.mp ((hJ B (mem_univ _)).trans_eq h₂))
  have hz : u ∅ = 0 := by
    rw [sum_congr rfl (fun B _ => congrArg (μ G l B * ·) (all B)),← sum_mul,μ_sum G l hl,
      one_mul] at hmean
    exact hmean
  exact sub_eq_zero.mp (funext fun B => (all B).trans hz)

theorem exists_poisson (hl : ∀ i, 0 ≤ l i) (H : V → ℝ) :
    ∃ u, Poisson.Equation (L G l) u (centered G l) H := by
  let g (I) := ∑ i, H i * centered G l i I
  have hg : ∑ I, μ G l I * g I = 0 := by
    unfold g
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    simp_rw [mul_left_comm (μ G l _) (H i),← mul_sum,centered,mul_sub,sum_sub_distrib,
      ← sum_mul,μ_sum G l hl,one_mul,p,sub_self,mul_zero]
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective (reg_inj G l hl) g
  have hmean : ∑ I, μ G l I * u I = 0 := by rw [← reg_mean G l hl,hu,hg]
  refine ⟨u,fun I => ?_⟩
  have h := congrFun hu I
  change (∑ i, L G l i u I) + (∑ J, μ G l J * u J) = g I at h
  rw [hmean,add_zero] at h
  exact h

end CountingColoring.HC.Gen
