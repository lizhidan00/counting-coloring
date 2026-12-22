module

public import CountingColoring.CavityPalette
public import CountingColoring.CavityResidual
public import CountingColoring.TransportLists

/-!
# Uniform bootstrap for the normalization

Use induction on the sum of all degrees rather than on the number of
vertices. Deleted vertices may stay in the ambient space as isolated
coordinates. Every noninitial cavity call has deleted an incident edge.
A first counterexample to the target bound C therefore already enjoys
a coarse bound 10 C, by comparing pinned laws with a common deleted law.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Sphere Transport Separation
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i : Fin n} {C : ℝ}
    {g : Coloring n q → ℝ}

def size (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] := ∑ j, G.degree j

def Below (D q : ℕ) (C : ℝ) (m : ℕ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], size G < m →
    ∀ L : Lists n q, (∀ i, G.degree i ≤ D) → (∀ i, G.degree i + (q-D) ≤ (L i).card) →
      ∀ (r : Fin n) (a : Fin q), a ∈ L r → ∀ f : Coloring n q → ℝ, UnitTest f →
        |avg (pinned (solutions G L) r a) f - avg (solutions G L) f| ≤ C

def Lost (G : SimpleGraph (Fin n)) (U : Sites n) := ∃ i ∉ U, ∃ j, G.Adj i j

theorem Reach.boundary (h : Reach G L c U B) :
    U = univ ∧ B = Color.allows L c ∨ Lost G U := by
  cases h with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | @pin U B i j h hi hj =>
    exact Or.inr ⟨i,notMem_erase _ _,j,((mem_neighbors G).mp hj).1⟩

theorem Lost.lt (h : Lost G U) : size (residual G Uᶜ) < size G := by
  obtain ⟨i,hi,j,hj⟩ := h
  apply sum_lt_sum (fun j _ => (Nat.le_add_right _ _).trans (deg G Uᶜ j))
  refine ⟨i,mem_univ _,?_⟩
  have hp : 0 < G.degree i := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨j,(G.mem_neighborFinset i j).mpr hj⟩
  have he : (residual G Uᶜ).neighborFinset i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    exact (((residual G Uᶜ).mem_neighborFinset i j).mp hj).2.1 (mem_compl.mpr hi)
  rw [← (residual G Uᶜ).card_neighborFinset_eq_degree,he,card_empty]
  exact hp

omit [DecidableRel G.Adj] in
theorem mean_eq (S : Finset (Coloring n q)) (f : Coloring n q → ℝ) :
    mean S Color.unitW f = avg S f := by simp [mean,mass,Color.unitW,avg]

omit [DecidableRel G.Adj] in
theorem root_eq (G : SimpleGraph (Fin n)) (L : Lists n q) (c : Fin q) (i : Fin n)
    (f : Coloring n q → ℝ) :
    Color.s G L c f univ (Color.allows L c) i =
      avg (pinned (solutions G L) i c) f - avg (solutions G L) f := by
  have he : hit (solutions G L) (Color.uses c i) = pinned (solutions G L) i c := by
    ext x
    simp [pinned,Color.uses]
  rw [Color.s,Color.start,resp,he,mean_eq,mean_eq]

theorem avg_difference {Ω : Type*} (S : Finset Ω) (f g : Ω → ℝ)
    (hc : 0 ≤ C) (h : ∀ x ∈ S, |f x - g x| ≤ C) :
    |avg S f - avg S g| ≤ C := by
  by_cases hs : S.Nonempty
  · have h' : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
    rw [avg,avg,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos h',div_le_iff₀ h']
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _x ∈ S, C := sum_le_sum h
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  simpa [avg,not_nonempty_iff_eq_empty.mp hs] using hc

omit [DecidableRel G.Adj] in
def deleted (G : SimpleGraph (Fin n)) (L : Lists n q) (i : Fin n) :
    Finset (Coloring n q) := by
  classical
  exact univ.filter (LegalOn G L (univ.erase i))

omit [DecidableRel G.Adj] in
theorem delete_avg (i : Fin n) (c : Fin q) (G : SimpleGraph (Fin n)) (L : Lists n q)
    (g : Coloring n q → ℝ) :
    mean (Color.states G L c (univ.erase i) ((Color.allows L c).erase i)) Color.unitW g =
    avg (deleted G L i) (fun x => g (splice {i} (fun _ => c) x)) := by
  classical
  rw [mean_eq]
  symm
  apply avg_restore
  · intro x
    rw [deleted,mem_filter,Color.mem_states]
    have he j (hj : j ∈ univ.erase i) : splice {i} (fun _ => c) x j = x j := by
      simp [splice,(mem_erase.mp hj).1]
    constructor
    · rintro ⟨_,h⟩
      refine ⟨⟨fun j hj => by rw [he j hj]; exact h.1 j hj,
        fun j hj k hk => by rw [he j hj, he k hk]; exact h.2 j hj k hk⟩,?_,?_⟩
      · intro j hj
        have ha : j = i := by simpa using hj
        simp [ha,splice]
      intro j hj hj'
      rw [he j hj] at hj'
      exact mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_filter.mpr ⟨mem_univ _,hj' ▸ h.1 j hj⟩⟩
    intro h
    exact ⟨mem_univ _,fun j hj => by rw [← he j hj]; exact h.1.1 _ hj,
      fun j hj k hk => by rw [← he j hj,← he k hk]; exact h.1.2 _ hj _ hk⟩
  intro x hx j hj
  rw [mem_singleton.mp hj]
  exact ((Color.mem_states G L c).mp hx).2.1 i (notMem_erase _ _)

omit [DecidableRel G.Adj] in
theorem shift_diff (i : Fin n) (a c : Fin q) (G : SimpleGraph (Fin n)) (L : Lists n q)
    (hg : UnitTest g) :
    |Color.u G L a g univ (Color.allows L a) i -
      Color.u G L c g univ (Color.allows L c) i| ≤ 1 := by
  rw [Color.u,Color.u,Color.start,Color.start,delete_avg,delete_avg,sub_sub_sub_cancel_left]
  apply avg_difference _ _ _ zero_le_one
  intro x _
  apply hg i
  intro j hj
  simp [splice,hj]

theorem Reach.response {m : ℕ} (h : Reach G L c U B) (hi : i ∈ B)
    (hyp : Below D q C m) (hsize : size (residual G Uᶜ) < m)
    (hd : ∀ j, G.degree j ≤ D) (hq : D < q) (hs : ∀ j, G.degree j + (q-D) ≤ (L j).card)
    (hg : UnitTest g) : |Color.s G L c g U B i| ≤ C := by
  rw [h.resp hi g]
  refine hyp _ hsize _ (fun j => ?_) (h.slack hd hq hs) i c (h.allowed hi) _ ?_
  · exact ((Nat.le_add_right _ _).trans (deg G Uᶜ j)).trans (hd j)
  intro j x y hxy
  exact hg j _ _ (splice_diff _ _ hxy)

theorem sum_bound (hD : 400 ≤ D) (hq : 36*D ≤ 25*q) (hC : 1 ≤ C)
    (S : Sites n) (hs : S.card ≤ D) (p r : Fin n → ℝ)
    (hp : ∀ j ∈ S, 0 ≤ p j ∧ p j ≤ 1/((q-D:ℕ):ℝ))
    (hr : ∀ j ∈ S, |r j| ≤ C) :
    |∑ j ∈ S, p j/(1-p j) * r j| ≤ 3*C := by
  have hd : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hn : (0:ℝ) < ((q-D:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < q-D)
  have hdn : (D:ℝ) + 3 ≤ 3*((q-D:ℕ):ℝ) := by exact_mod_cast (by omega : D+3 ≤ 3*(q-D))
  have hcap : 1/((q-D:ℕ):ℝ)*(D+3) ≤ 3 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hn]
    exact hdn
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ S, (3/(D:ℝ))*C := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hp₁,hp₂⟩ := hp j hj
      have h₁ : 0 < 1-p j := by
        have hh : 1/((q-D:ℕ):ℝ) < 1 := (div_lt_one hn).mpr (by linarith)
        linarith
      rw [abs_mul,abs_of_nonneg (div_nonneg hp₁ h₁.le)]
      apply mul_le_mul _ (hr j hj) (abs_nonneg _) (by positivity)
      rw [div_le_div_iff₀ h₁ hd]
      linarith [mul_le_mul_of_nonneg_right hp₂ (by positivity : (0:ℝ) ≤ D+3)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      rw [← mul_div_assoc,div_le_iff₀ hd]
      linarith [show (S.card:ℝ) ≤ D by exact_mod_cast hs]

theorem root_ban (hyp : Below D q C (size G)) (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hC : 1 ≤ C) (hd : ∀ j, G.degree j ≤ D)
    (hs : ∀ j, G.degree j + (q-D) ≤ (L j).card)
    (hc : c ∈ L i) (hg : UnitTest g) :
    |Color.s G L c g univ (Color.allows L c) i +
      Color.u G L c g univ (Color.allows L c) i| ≤ 3*C := by
  let B := Color.allows L c
  let S := neighbors G B i
  have hi : i ∈ B := mem_filter.mpr ⟨mem_univ _,hc⟩
  have hq' : D < q := by omega
  have hstart : Reach G L c univ B := .start
  have hv := hstart.live hd hq' hs hi
  have hD' : (400:ℝ) ≤ D := by exact_mod_cast hD
  have he := (Color.step G L c hD' g (subset_univ _) hi hc hv).2
  dsimp only at he
  rw [he,show ∀ a b : ℝ, -a - b + a = -b by intros; ring,abs_neg]
  unfold odds
  simp_rw [Color.x_prob G L c hD']
  have hcard : S.card ≤ D := by
    apply le_trans _ (hd i)
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  apply sum_bound hD hq hC S hcard
  · intro j hj
    have h := Reach.pin hstart hi hj
    have hw : ∀ σ : Coloring n q, 0 ≤ Color.unitW σ := fun _ => zero_le_one
    exact ⟨div_nonneg (mass_nonneg _ hw) (mass_nonneg _ hw),h.prob hd hq' hs (next_mem G hj)⟩
  intro j hj
  have h := Reach.pin hstart hi hj
  have lost : Lost G (univ.erase i) := ⟨i,notMem_erase _ _,j,((mem_neighbors G).mp hj).1⟩
  exact h.response (next_mem G hj) hyp lost.lt hd hq' hs hg

theorem root_bound (hyp : Below D q C (size G)) (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hC : 1 ≤ C) (hd : ∀ j, G.degree j ≤ D)
    (hs : ∀ j, G.degree j + (q-D) ≤ (L j).card)
    (hc : c ∈ L i) (hg : UnitTest g) :
    |avg (pinned (solutions G L) i c) g - avg (solutions G L) g| ≤ 10*C := by
  let S := solutions G L
  let T := fun x : Coloring n q => avg (pinned S i (x i)) g
  have ht : avg S T = avg S g := tower S (fun x => x i) g T (fun _ _ => rfl)
  have hv : S.Nonempty := solutions_nonempty G L (fun i => by have := hs i; omega)
  have he : avg S (fun _ => avg (pinned S i c) g) = avg (pinned S i c) g := by
    rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hv).ne')]
  change |avg (pinned S i c) g - avg S g| ≤ 10*C
  rw [← ht,← he]
  apply avg_difference _ _ _ (by linarith)
  intro x hx
  have ha := ((mem_solutions _ _).mp hx).1 i (mem_univ _)
  have h₁ := root_ban hyp hD hq hC hd hs hc hg
  have h₂ := root_ban hyp hD hq hC hd hs ha hg
  have h₃ := shift_diff i c (x i) G L hg
  rw [root_eq] at h₁ h₂
  change |avg (pinned (solutions G L) i c) g - avg (pinned (solutions G L) i (x i)) g| ≤ 10*C
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem Below.step {m : ℕ} (hyp : Below D q C m)
    (hD : 400 ≤ D) (hq : 36*D ≤ 25*q) (hC : 1 ≤ C) : Below D q (10*C) (m+1) := by
  intro n G inst hsize L hd hs i c hc g hg
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hsize) with h | h
  · exact (hyp G h L hd hs i c hc g hg).trans (by linarith)
  subst m
  exact root_bound hyp hD hq hC hd hs hc hg

end CountingColoring.Cavity
