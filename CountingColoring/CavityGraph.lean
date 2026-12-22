module

public import CountingColoring.CavityColor

/-! Constructing synchronized trees on finite list coloring instances. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Sphere

variable {n q : ℕ} {D δ : ℝ} {K H : Fin n → ℝ}
  {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q}
  {c : Fin q} {U B : Sites n} {i : Fin n} {g : Coloring n q → ℝ}

/-- The pair (U,B) records the vertices still present, and the subset
still allowed to use c. Edges and other colors never change. -/
inductive Reach (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) (c : Fin q) :
    Sites n → Sites n → Prop where
  | start : Reach G L c univ (Color.allows L c)
  | pin {U B : Sites n} {i j : Fin n} (h : Reach G L c U B) (hi : i ∈ B)
      (hj : j ∈ neighbors G B i) :
      Reach G L c (U.erase i) (next B (neighbors G B i) i j)

lemma Reach.sub (h : Reach G L c U B) : B ⊆ U ∧ B ⊆ Color.allows L c := by
  induction h with
  | start => exact ⟨subset_univ _,Subset.rfl⟩
  | pin _ _ _ ih =>
    constructor
    · intro v hv
      obtain ⟨hne,hb⟩ := mem_erase.mp (mem_sdiff.mp hv).1
      exact mem_erase.mpr ⟨hne,ih.1 hb⟩
    exact fun _ hv => ih.2 (mem_of_mem_erase (mem_sdiff.mp hv).1)

def params (a : Sites n → Sites n → Fin n → ℝ) (U B : Sites n)
    (base : Fin n → ℝ) (j : Fin n) := if j ∈ U then a U B j else base j

/-- The two local profiles record the scaled expected palette and
normalized common shift. The assumptions only compare the current
vertex or one deletion with its parent. -/
structure Local (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (c : Fin q) (g : Coloring n q → ℝ) (D δ : ℝ) (K H : Fin n → ℝ) where
  a : Sites n → Sites n → Fin n → ℝ
  b : Sites n → Sites n → Fin n → ℝ
  a0 : a univ (Color.allows L c) = K
  b0 : b univ (Color.allows L c) = H
  live : ∀ {U B i}, Reach G L c U B → i ∈ B →
    (hit (Color.states G L c U B) (Color.uses c i)).Nonempty
  norm : ∀ {U B i}, Reach G L c U B → i ∈ B → |Color.s G L c g U B i| ≤ 1
  palette : ∀ {U B i}, Reach G L c U B → i ∈ B →
    11/25 ≤ Color.k G L c D U B i ∧ Color.k G L c D U B i ≤ 2
  at_site : ∀ {U B i}, Reach G L c U B → i ∈ B →
    |Color.k G L c D U B i - a U B i| ≤ δ ∧ |Color.u G L c g U B i - b U B i| ≤ δ
  change : ∀ {U B i j}, Reach G L c U B → i ∈ B → j ∈ neighbors G B i →
    ∀ v ∈ U.erase i,
      |a (U.erase i) (next B (neighbors G B i) i j) v - a U B v| ≤ δ ∧
      |b (U.erase i) (next B (neighbors G B i) i j) v - b U B v| ≤ δ

theorem Local.tree (f : Local G L c g D δ K H) (hd : 400 ≤ D) (hδ : 0 ≤ δ)
    (hk : ∀ j, 11/25 ≤ K j ∧ K j ≤ 2) (hdeg : ∀ j, (G.degree j:ℝ) ≤ D)
    (h : Reach G L c U B) (hi : i ∈ B)
    {a b : Fin n → ℝ} (ha : ∀ v ∈ U, a v = f.a U B v) (hb : ∀ v ∈ U, b v = f.b U B v) :
    Tree D δ K H a b i (Color.x G L c D U B i) (Ideal.y G D K B i)
      (Color.s G L c g U B i) (Ideal.t G D K H B i) := by
  induction U using Finset.strongInductionOn generalizing B i a b with
  | _ U ih =>
    let S := neighbors G B i
    have hs : (S.card : ℝ) ≤ D := by
      apply le_trans _ (hdeg i)
      rw [← G.card_neighborFinset_eq_degree]
      exact Nat.cast_le.mpr (card_le_card inter_subset_left)
    have hi' := h.sub.1 hi
    have hc := (mem_filter.mp (h.sub.2 hi)).2
    have hsite := f.at_site h hi
    have hc' := Color.step G L c hd g h.sub.1 hi hc (f.live h hi)
    have hh' := Ideal.step G hd (fun j => (hk j).1) H hi
    refine Tree.branch S hs (Color.k G L c D U B i) (Color.u G L c g U B i)
      (hk i) (f.palette h hi) (by rw [ha i hi']; exact hsite.1)
      (by rw [hb i hi']; exact hsite.2)
      (fun j => Color.x G L c D (U.erase i) (next B S i j) j)
      (fun j => Ideal.y G D K (next B S i j) j)
      (fun j => Color.s G L c g (U.erase i) (next B S i j) j)
      (fun j => Ideal.t G D K H (next B S i j) j)
      (fun j => params f.a (U.erase i) (next B S i j) a)
      (fun j => params f.b (U.erase i) (next B S i j) b)
      ?_ ?_ ?_ hc'.1 hh'.1 (f.norm h hi) hc'.2 hh'.2
    · intro j hj v
      by_cases hv : v ∈ U.erase i
      · rw [params,ite_eq_left hv,ha _ (mem_of_mem_erase hv)]
        exact (f.change h hi hj v hv).1
      simpa [params,hv] using hδ
    · intro j hj v
      by_cases hv : v ∈ U.erase i
      · rw [params,ite_eq_left hv,hb _ (mem_of_mem_erase hv)]
        exact (f.change h hi hj v hv).2
      simpa [params,hv] using hδ
    intro j hj
    exact ih _ (erase_ssubset hi') (.pin h hi hj) (next_mem G hj)
      (fun v hv => ite_eq_left hv) (fun v hv => ite_eq_left hv)

theorem Local.root (f : Local G L c g D δ K H) (hd : 400 ≤ D) (hδ : 0 ≤ δ)
    (hk : ∀ j, 11/25 ≤ K j ∧ K j ≤ 2) (hdeg : ∀ j, (G.degree j:ℝ) ≤ D)
    (hi : i ∈ Color.allows L c) :
    let B := Color.allows L c
    Tree D δ K H K H i (Color.x G L c D univ B i) (Ideal.y G D K B i)
      (Color.s G L c g univ B i) (Ideal.t G D K H B i) :=
  f.tree hd hδ hk hdeg .start hi (fun v _ => congrFun f.a0.symm v)
    (fun v _ => congrFun f.b0.symm v)

namespace Ideal

/-- Unnormalized pair weights divided by the partition function. -/
def pair (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ) (K : Fin n → ℝ)
    (B : Sites n) (i j : Fin n) :=
  mass (hit (hit (sets G B) (occurs i)) (occurs j)) (weight D K) /
    mass (sets G B) (weight D K)

def covariance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℝ) (K : Fin n → ℝ)
    (B : Sites n) (i j : Fin n) := pair G D K B i j - π G D K B i * π G D K B j

omit [DecidableRel G.Adj] in
lemma expand (F : Finset (Sites n)) (w : Sites n → ℝ) (H : Fin n → ℝ) :
    mass F (w * test H) = ∑ j, mass (hit F (occurs j)) w * (-H j) := by
  classical
  unfold mass hit test occurs
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [Pi.mul_apply,mul_sum]
  convert (sum_filter (s := univ) (p := fun j => j ∈ I) (f := fun j => w I * -H j)) using 1
  · simp
  exact sum_congr rfl fun j _ => by by_cases hj : j ∈ I <;> simp [hj]

theorem action (hd : 400 ≤ D) (hk : ∀ j, 11/25 ≤ K j) (B : Sites n) (i : Fin n)
    (H : Fin n → ℝ) :
    ∑ j, covariance G D K B i j * H j = -(π G D K B i * t G D K H B i) := by
  let S := sets G B
  let F := hit S (occurs i)
  let W := weight D K
  have hw := fun j => (weight_pos hd hk j).le
  have he : π G D K B i * mean F W (test H) = mass F (W * test H) / mass S W := by
    change (mass F W / mass S W) * _ = _
    rw [div_mul_eq_mul_div,mass_mul_mean _ hw]
  change _ = -(π G D K B i * (mean F W (test H) - mean S W (test H)))
  rw [mul_sub,he,mean,expand,expand,sum_div,sum_div,mul_sum,← sum_sub_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  change (mass (hit F (occurs j)) W / mass S W - π G D K B i *
    (mass (hit S (occurs j)) W / mass S W)) * H j = _
  ring

lemma missing (hi : i ∉ B) : π G D K B i = 0 := by
  have he : hit (sets G B) (occurs i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro I h
    obtain ⟨hI,hm⟩ := mem_hit.mp h
    exact hi (((mem_sets G).mp hI).1 hm)
  simp [π,freq,he,mass]

end Ideal

namespace Color

def response (G : SimpleGraph (Fin n)) (L : Lists n q)
    (g : Coloring n q → ℝ) (i : Fin n) (c : Fin q) :=
  if c ∈ L i then s G L c g univ (allows L c) i else 0

omit [DecidableRel G.Adj] in
lemma missing (hi : c ∉ L i) : p G L c univ (allows L c) i = 0 := by
  have he : hit (solutions G L) (uses c i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hs,he⟩ := mem_hit.mp hx
    exact hi ((show x i = c from he) ▸ ((mem_solutions _ _).mp hs).1 i (mem_univ _))
  simp [p,start,freq,he,mass]

omit [DecidableRel G.Adj] in
theorem centered (h : (solutions G L).Nonempty) (g : Coloring n q → ℝ) (i : Fin n) :
    ∑ c, p G L c univ (allows L c) i * response G L g i c = 0 := by
  have h₁ := Response.centered (solutions G L) (fun x => x)
    (w := unitW) (fun _ => zero_le_one) (mass_pos h (fun _ => zero_lt_one)) g 1 i
  apply Eq.trans _ h₁
  apply sum_congr rfl
  intro c _
  rw [div_one]
  have he : hit (solutions G L) (uses c i) = cell (solutions G L) (fun x => x) i c := by
    ext x
    simp [cell,uses]
  unfold response
  by_cases hc : c ∈ L i
  · rw [ite_eq_left hc,p,s,start,freq,resp,he]
    rfl
  have hz := missing (G := G) hc
  rw [p,start,freq,he] at hz
  rw [ite_eq_right hc,mul_zero,Sphere.marginal,hz,zero_mul]

omit [DecidableRel G.Adj] in
theorem mass_one (h : (solutions G L).Nonempty) (i : Fin n) :
    ∑ c, p G L c univ (allows L c) i = 1 := by
  apply Eq.trans _ (marginal_sum (solutions G L) (fun x => x)
    (w := unitW) (mass_pos h (fun _ => zero_lt_one)) i)
  apply sum_congr rfl
  intro c _
  have he : hit (solutions G L) (uses c i) = cell (solutions G L) (fun x => x) i c := by
    ext x
    simp [cell,uses]
  rw [p,start,freq,he]
  rfl

end Color

/-- Marginal comparison and the single-layer bound for concrete layer
covariances now follow from graph-local estimates. -/
theorem forest (hd : 400 ≤ D) (hδ : 1/D ≤ δ) (hq : (q:ℝ) ≤ 2*D)
    (hdeg : ∀ j, (G.degree j:ℝ) ≤ D) (hk : ∀ j, 11/25 ≤ K j ∧ K j ≤ 2)
    (live : (solutions G L).Nonempty) (f : ∀ c, Local G L c g D δ K H) :
    Forest D δ K H (fun c => Ideal.covariance G D K (Color.allows L c))
      (fun i c => Color.p G L c univ (Color.allows L c) i)
      (fun i c => Ideal.π G D K (Color.allows L c) i) (Color.response G L g) := by
  have hp : 0 < D := by linarith
  refine ⟨hd,hδ,by simpa using hq,Color.mass_one live,Color.centered live g,?_⟩
  intro i c
  let B := Color.allows L c
  have he := Ideal.action (G := G) hd (fun j => (hk j).1) B i H
  by_cases hc : c ∈ L i
  · have hi : i ∈ B := mem_filter.mpr ⟨mem_univ _,hc⟩
    refine Or.inr ⟨_,_,_, (Color.x_prob G L c hd _ _ _).symm,
      (Ideal.y_prob G hd (fun j => (hk j).1) _ _).symm, he, ?_⟩
    rw [Color.response,ite_eq_left hc]
    exact (f c).root hd ((by positivity : 0 ≤ 1/D).trans hδ) hk hdeg hi
  have hb : i ∉ B := fun h => hc (mem_filter.mp h).2
  have hz := Ideal.missing (G := G) (D := D) (K := K) hb
  rw [hz,zero_mul,neg_zero] at he
  exact Or.inl ⟨Color.missing hc,hz,ite_eq_right hc,he⟩

end CountingColoring.Cavity
