module

public import CountingColoring.Generator

/-!
# Poisson rows and the uniform diagonal witness

A site test against the Poisson equation is estimated by applying the
Dirichlet identity in the updated coordinate. The oscillation of the
tested rate is 1+λ on its own coordinate, at most λ on neighboring
coordinates and zero elsewhere. Cauchy--Schwarz is taken jointly over
colors and configurations.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.HC.Gen

open Finset
variable {V C : Type} [DecidableEq V] (G : SimpleGraph V)
  (l : V → ℝ) [DecidableRel G.Adj] {D : ℝ}

def factor (D : ℝ) (i j : V) :=
  (if i = j then (2:ℝ) else 0) + if G.Adj i j then 3/D else 0

lemma factor_nonneg (hd : 400 ≤ D) (i j : V) : 0 ≤ factor G D i j := by
  have hD : 0 < D := by linarith
  unfold factor
  split_ifs <;> positivity

lemma rate_sensitivity (hd : 400 ≤ D) (hl : ∀ i, 0 ≤ l i) (hc : ∀ i, l i ≤ 3/D)
    (i j : V) (I : Finset V) :
    |delta j (rate G l i) I| ≤ factor G D i j := by
  have hD : 0 < D := by linarith
  by_cases he : i = j
  · subst j
    have hv : l i ≤ 1 := (hc i).trans ((div_le_one hD).mpr (by linarith))
    rw [delta,rate_diff,abs_of_nonneg (by linarith [hl i])]
    simp [factor]; linarith
  by_cases ha : G.Adj i j
  · simp only [factor,ite_eq_right he,ite_eq_left ha,zero_add]
    apply le_trans _ (hc i)
    unfold delta
    have hsame : X i (insert j I) = X i (I.erase j) := by simp [X,he]
    unfold rate
    rw [hsame]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hl i]
  rw [delta,rate_insert G l he ha,rate_erase G l he ha,sub_self,abs_zero]
  exact factor_nonneg G hd i j

variable [Fintype V]

lemma factor_sum (hd : 400 ≤ D) (i : V) (hdeg : (G.degree i : ℝ) ≤ D) :
    ∑ j, factor G D i j ≤ 5 := by
  have hp : 0 < D := by linarith
  have h : univ.filter (G.Adj i) = G.neighborFinset i := by ext j; simp
  unfold factor
  rw [sum_add_distrib, sum_ite_eq,ite_eq_left (mem_univ _), ← sum_filter, h, sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul, ← mul_div_assoc]
  have := (div_le_iff₀ hp).mpr (by linarith : (G.degree i:ℝ) * 3 ≤ 3*D)
  linarith

def entry (u : Finset V → ℝ) := Poisson.gram (μ G l) (Poisson.updates (L G l) u)

omit [DecidableRel G.Adj] in
theorem entry_nonneg (hl : ∀ i, 0 ≤ l i) (u : Finset V → ℝ) (i : V) :
    0 ≤ entry G l u i i := Poisson.pair_nonneg (μ_nonneg G l hl) _

omit [DecidableRel G.Adj] in
theorem energy_le (hl : ∀ i, 0 ≤ l i) (u : Finset V → ℝ) (i : V) :
    ∑ I, μ G l I * X i I * (delta i u I * delta i u I) ≤ entry G l u i i := by
  rw [← dirichlet G l i u u]
  have hp : 0 ≤ Poisson.pair (μ G l) (L G l i u) u := by
    rw [dirichlet]
    refine sum_nonneg fun I _ => mul_nonneg (mul_nonneg (μ_nonneg G l hl I) ?_) (mul_self_nonneg _)
    unfold X
    split <;> norm_num
  unfold entry Poisson.gram Poisson.updates
  rw [symmetric G l i u (L G l i u),proj G l i u,Poisson.pair_scale,Poisson.pair_comm _ u]
  exact le_mul_of_one_le_left hp (by linarith [hl i])

omit [DecidableRel G.Adj] in
lemma nonedge (hl : ∀ i, 0 ≤ l i) (u : Finset V → ℝ) {i j : V} (ha : ¬G.Adj i j) :
    0 ≤ entry G l u i j := by
  have hp := Poisson.pair_nonneg (μ_nonneg G l hl) (L G l i (L G l j u))
  rw [Poisson.mixed_energy (symmetric G l) (proj G l) i j (commute G l ha u)] at hp
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hp (by linarith [hl i]))
    (by linarith [hl j])

lemma cauchy {Ω : Type} [Fintype Ω] (w f g : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x, w x*f x*g x)^2 ≤
      (∑ x, w x*(f x*f x)) * ∑ x, w x*(g x*g x) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => √(w x)*f x) (fun x => √(w x)*g x)
  simp_rw [mul_pow,Real.sq_sqrt (hw _)] at h
  have he (x : Ω) : √(w x)*f x * (√(w x)*g x) = w x*f x*g x := by
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hw x),mul_assoc]
  simpa only [he, sq] using h

variable [Fintype C] (a : C → V → ℝ) (u : C → Finset V → ℝ)

def Q (i j : V) := ∑ c, entry G (a c) (u c) i j
def occ (j : V) := ∑ c, p G (a c) j
def tested (i j : V) := ∑ c, Poisson.pair (μ G (a c)) (rate G (a c) i) (L G (a c) j (u c))

omit [DecidableRel G.Adj] in
lemma diagonal (hl : ∀ c i, 0 ≤ a c i) (i : V) : 0 ≤ Q G a u i i :=
  sum_nonneg fun c _ => entry_nonneg G (a c) (hl c) (u c) i

theorem support (hl : ∀ c i, 0 ≤ a c i) (i : V) :
    Inverse.negative (Q G a u) i ⊆ G.neighborFinset i := by
  intro j hj
  rw [G.mem_neighborFinset]
  by_contra hn
  exact (not_lt_of_ge (sum_nonneg (s := univ)
    (fun c _ => nonedge G (a c) (hl c) (u c) hn))) (mem_filter.mp hj).2

lemma tested_bound (hd : 400 ≤ D) (hl : ∀ c i, 0 ≤ a c i)
    (hc : ∀ c i, a c i ≤ 3/D) (i j : V) :
    (tested G a u i j)^2 ≤ Q G a u j j * (occ G a j * (factor G D i j)^2) := by
  let W (x : C × Finset V) := μ G (a x.1) x.2 * X j x.2
  let F (x : C × Finset V) := delta j (u x.1) x.2
  let B (x : C × Finset V) := delta j (rate G (a x.1) i) x.2
  have hw (x) : 0 ≤ W x := by
    apply mul_nonneg (μ_nonneg G _ (hl _) _)
    unfold X
    split <;> norm_num
  have he : tested G a u i j = ∑ x, W x*F x*B x := by
    rw [tested,Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [Poisson.pair_comm,dirichlet]
    exact sum_congr rfl fun I _ => (mul_assoc _ _ _).symm
  have hw' : ∑ x, W x = occ G a j := by rw [Fintype.sum_prod_type]; rfl
  have hE : ∑ x, W x*(F x*F x) ≤ Q G a u j j := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun c _ => energy_le G (a c) (hl c) (u c) j
  have hB : ∑ x, W x*(B x*B x) ≤ occ G a j * (factor G D i j)^2 := by
    rw [← hw',sum_mul]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (rate_sensitivity G _ hd (hl x.1) (hc x.1) i j x.2) 2
  rw [he]
  exact (cauchy W F B hw).trans (mul_le_mul hE hB
    (sum_nonneg fun x _ => mul_nonneg (hw x) (mul_self_nonneg _)) (diagonal G a u hl _))

omit [DecidableRel G.Adj] in
lemma tested_eq {H : V → ℝ} (he : ∀ c, Poisson.Equation (L G (a c)) (u c) (centered G (a c)) H)
    (i : V) : ∑ j, tested G a u i j = H i * occ G a i := by
  unfold tested occ
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h := Poisson.test_source (symmetric G (a c)) (kill G (a c)) (he c) i
  rw [test,mass_eq] at h
  exact h

/-- The uniform occupancy estimates need only hold at the original
graph. They follow from the cavity marginal comparison even before the
inverse theorem is used. -/
theorem witness (hd : 400 ≤ D) (hdeg : ∀ i, (G.degree i:ℝ) ≤ D)
    (hl : ∀ c i, 0 ≤ a c i) (hc : ∀ c i, a c i ≤ 3/D)
    {H : V → ℝ} (he : ∀ c, Poisson.Equation (L G (a c)) (u c) (centered G (a c)) H)
    (hb : ∀ i, 1/2 ≤ occ G a i ∧ occ G a i ≤ 2) (i : V) :
    ∃ j, (H i)^2 ≤ 400 * Q G a u j j := by
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun j => Q G a u j j) ⟨i,mem_univ _⟩
  have hp := diagonal G a u hl j
  have hm (k) : |tested G a u i k| ≤ factor G D i k * (2 * √(Q G a u j j)) := by
    have h0 := factor_nonneg G hd i k
    have hk := diagonal G a u hl k
    have h₁ : Q G a u k k * occ G a k ≤ 4 * Q G a u j j := by
      have h' : Q G a u k k ≤ Q G a u j j := hj k (mem_univ _)
      nlinarith [mul_le_mul_of_nonneg_left (hb k).2 hk]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hp]
    refine (tested_bound G a u hd hl hc i k).trans ?_
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (factor G D i k))]
  have hbnd : |H i| * occ G a i ≤ 5 * (2 * √(Q G a u j j)) := by
    rw [← abs_of_nonneg (show 0 ≤ occ G a i by linarith [(hb i).1]), ← abs_mul,
      ← tested_eq G a u he i]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun k _ => hm k).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (factor_sum G hd i (hdeg i)) (by positivity)
  have hbnd' : |H i| ≤ 20 * √(Q G a u j j) := by
    linarith [mul_le_mul_of_nonneg_left (hb i).1 (abs_nonneg (H i))]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hbnd' 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hp] at hs
  exact ⟨j,by norm_num at hs; exact hs⟩

omit [DecidableRel G.Adj] in
theorem row {H : V → ℝ} (he : ∀ c, Poisson.Equation (L G (a c)) (u c) (centered G (a c)) H)
    (i : V) : ∑ j, Q G a u i j =
      H i * ∑ j, (∑ c, Poisson.gram (μ G (a c)) (centered G (a c)) i j) * H j := by
  simp only [Q,entry,sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset V)) (t := (univ : Finset C))
    (f := fun j c => Poisson.gram (μ G (a c)) (centered G (a c)) i j * H j),mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Poisson.row_identity (symmetric G (a c)) (kill G (a c)) (he c)]
  apply congrArg (H i * ·)
  exact sum_congr rfl fun j _ => mul_comm _ _

end CountingColoring.HC.Gen
