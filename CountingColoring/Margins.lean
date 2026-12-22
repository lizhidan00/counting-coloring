module

public import CountingColoring.Colorings
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! Recolorings and conditional list-coloring marginals in Section 2. -/
@[expose] public section
namespace CountingColoring.Margins
open Finset
noncomputable section
variable {n q : ℕ}
variable (G : SimpleGraph (Fin n)) (L : Lists n q)

/-- All assignments legal on U, agreeing with τ on B, and avoiding c on D.
Unrestricted coordinates outside U remain in the ambient space. -/
def family (U B : Finset (Fin n)) (τ : Coloring n q) (D : Finset (Fin n)) (c : Fin q) :
    Finset (Coloring n q) := by
  classical
  exact univ.filter fun σ => LegalOn G L U σ ∧ (∀ i ∈ B, σ i = τ i) ∧ ∀ i ∈ D, σ i ≠ c

variable {G L} {U B D : Finset (Fin n)} {τ σ : Coloring n q} {c : Fin q}

@[simp] theorem mem_family :
    σ ∈ family G L U B τ D c ↔
      LegalOn G L U σ ∧ (∀ i ∈ B, σ i = τ i) ∧ ∀ i ∈ D, σ i ≠ c := by
  classical
  simp [family]

private theorem replace_legal (v : Fin n) (b : Fin q) (hb : b ∈ L v)
    (h : LegalOn G L (U.erase v) σ)
    (hf : ∀ i ∈ U, G.Adj v i → σ i ≠ b) :
    LegalOn G L U (Function.update σ v b) := by
  constructor
  · intro i hi
    by_cases he : i = v
    · subst i; simpa using hb
    rw [Function.update_of_ne he]
    exact h.1 _ (mem_erase.mpr ⟨he, hi⟩)
  intro i hi j hj hadj
  by_cases hei : i = v
  · subst i
    rw [Function.update_self, Function.update_of_ne hadj.ne']
    exact (hf _ hj hadj).symm
  by_cases hej : j = v
  · subst j
    rw [Function.update_self, Function.update_of_ne hadj.ne]
    exact hf _ hi hadj.symm
  rw [Function.update_of_ne hei, Function.update_of_ne hej]
  exact h.2 _ (mem_erase.mpr ⟨hei, hi⟩) _ (mem_erase.mpr ⟨hej, hj⟩) hadj

private theorem restrict_legal (h : LegalOn G L U σ) (v : Fin n) : LegalOn G L (U.erase v) σ :=
  ⟨fun i hi => h.1 i (mem_of_mem_erase hi),
   fun i hi j hj => h.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)⟩

/-- Each assignment with a prescribed color at v has at least s legal
recolorings. Their images are disjoint since the original color is fixed. -/
theorem marginal_upper [DecidableRel G.Adj] {s : ℕ} (v : Fin n) (a : Fin q)
    (hb : v ∉ B) (hd : v ∉ D)
    (slack : (G.neighborFinset v ∩ U).card + s ≤ (L v).card) :
    ((family G L U B τ D c).filter (fun σ => σ v = a)).card * s ≤
      (family G L U B τ D c).card := by
  classical
  let S := (family G L U B τ D c).filter (fun σ => σ v = a)
  let N := G.neighborFinset v ∩ U
  let choices : Coloring n q → Finset (Fin q) := fun σ => L v \ N.image σ
  have hchoices (σ : Coloring n q) : s ≤ (choices σ).card := by
    have hle : (L v ∩ N.image σ).card ≤ N.card :=
      (card_le_card inter_subset_right).trans card_image_le
    have hh := card_sdiff_add_card_inter (L v) (N.image σ)
    change N.card + s ≤ (L v).card at slack
    unfold choices
    omega
  calc
    _ = ∑ _σ ∈ S, s := by rw [sum_const, smul_eq_mul]
    _ ≤ (S.sigma (α := fun _ => Fin q) choices).card := by
      rw [card_sigma]
      exact sum_le_sum (fun σ _ => hchoices σ)
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun z => Function.update z.1 v z.2)
      · rintro ⟨σ, b⟩ hz
        obtain ⟨hσ, hch⟩ := mem_sigma.mp hz
        obtain ⟨hs, he⟩ := mem_filter.mp hσ
        obtain ⟨h, agree, avoid⟩ := mem_family.mp hs
        obtain ⟨listed, fresh⟩ := mem_sdiff.mp hch
        refine mem_family.mpr ⟨replace_legal v b listed (restrict_legal h v) ?_, ?_, ?_⟩
        · intro i hi adj eq
          exact fresh (mem_image.mpr ⟨i, mem_inter.mpr
            ⟨(G.mem_neighborFinset v i).mpr adj, hi⟩, eq⟩)
        · intro i hi
          dsimp only
          rw [Function.update_of_ne (show i ≠ v by rintro rfl; exact hb hi)]
          exact agree i hi
        · intro i hi
          dsimp only
          rw [Function.update_of_ne (show i ≠ v by rintro rfl; exact hd hi)]
          exact avoid i hi
      · rintro ⟨σ, b⟩ hσ ⟨η, d⟩ hη he
        have hcol : b = d := by simpa using congrFun he v
        have heq : σ = η := by
          funext i
          by_cases hi : i = v
          · subst i
            exact (mem_filter.mp (mem_sigma.mp hσ).1).2.trans
              (mem_filter.mp (mem_sigma.mp hη).1).2.symm
          simpa [Function.update_of_ne hi] using congrFun he i
        subst η d
        rfl


/-- Successive color bans, exposing one site at a time. -/
theorem avoid_bound [DecidableRel G.Adj] {s : ℕ}
    (slack : ∀ v ∈ D, (G.neighborFinset v ∩ U).card + (s+1) ≤ (L v).card)
    (free : ∀ v ∈ D, v ∉ B) :
    (family G L U B τ ∅ c).card * s^D.card ≤
      (family G L U B τ D c).card * (s+1)^D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert v D hv ih =>
    have hD := ih (fun i hi => slack i (mem_insert_of_mem hi))
      (fun i hi => free i (mem_insert_of_mem hi))
    let S := family G L U B τ D c
    have hbad := marginal_upper (τ := τ) (c := c) v c (free v (mem_insert_self ..)) hv
      (slack v (mem_insert_self ..))
    have hsplit := card_filter_add_card_filter_not (s := S) (fun σ => σ v = c)
    have heq : S.filter (fun σ => ¬ σ v = c) = family G L U B τ (insert v D) c := by
      ext σ
      simp [S, and_comm, and_left_comm]
    rw [heq] at hsplit
    unfold S at hsplit
    have step : (family G L U B τ D c).card * s ≤
        (family G L U B τ (insert v D) c).card * (s+1) := by
      nlinarith only [hbad, hsplit, congrArg (· * s) hsplit]
    rw [card_insert_of_notMem hv, pow_succ, pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right s hD).trans
      (by rw [mul_right_comm, ← mul_assoc, mul_right_comm _ _ (s+1)]
          exact Nat.mul_le_mul_right _ step)


/-- The lower bound with exponent equal to the actual number of free
neighbors in the active set U. In the graph with v deleted, each such
neighbor has one additional unit of slack. The discarded coordinate
contributes a factor q in the reconstruction injection. -/
theorem marginal_lower [DecidableRel G.Adj] {s : ℕ} (v : Fin n)
    (hb : v ∉ B) (hc : c ∈ L v)
    (allowed : ∀ i ∈ B, i ∈ U → G.Adj v i → τ i ≠ c)
    (slack : ∀ i, G.degree i + s ≤ (L i).card) :
    let D := (G.neighborFinset v ∩ U) \ B
    (family G L U B τ ∅ c).card * s^D.card ≤
      ((family G L U B τ ∅ c).filter (fun σ => σ v = c)).card * q * (s+1)^D.card := by
  classical
  intro D
  have free (i) (hi : i ∈ D) := (mem_sdiff.mp hi).2
  have hmore (i) (hi : i ∈ D) :
      (G.neighborFinset i ∩ U.erase v).card + (s+1) ≤ (L i).card := by
    have adj := (G.mem_neighborFinset v i).mp (mem_inter.mp (mem_sdiff.mp hi).1).1
    have hv := (G.mem_neighborFinset i v).mpr adj.symm
    have hsub : G.neighborFinset i ∩ U.erase v ⊆ (G.neighborFinset i).erase v := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hj).2).1, (mem_inter.mp hj).1⟩
    have hlt := (card_le_card hsub).trans_lt (card_erase_lt_of_mem hv)
    rw [G.card_neighborFinset_eq_degree] at hlt
    have := slack i
    omega
  have havoid := avoid_bound (τ := τ) (c := c) hmore free
  have hsub : family G L U B τ ∅ c ⊆ family G L (U.erase v) B τ ∅ c := by
    intro σ hσ
    obtain ⟨h, a, b⟩ := mem_family.mp hσ
    exact mem_family.mpr ⟨restrict_legal h v, a, b⟩
  refine ((Nat.mul_le_mul_right _ (card_le_card hsub)).trans havoid).trans
    (Nat.mul_le_mul_right _ ?_)
  conv => rhs; rhs; rw [← Fintype.card_fin q, ← card_univ]
  rw [← card_product]
  apply card_le_card_of_injOn (fun σ => (Function.update σ v c, σ v))
  · intro σ hσ
    obtain ⟨h, agree, avoid⟩ := mem_family.mp hσ
    have fresh (i) (hi : i ∈ U) (adj : G.Adj v i) : σ i ≠ c := by
      by_cases hB : i ∈ B
      · rw [agree i hB]
        exact allowed i hB hi adj
      exact avoid i (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset v i).mpr adj, hi⟩, hB⟩)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_family.mpr
      ⟨replace_legal v c hc h fresh, ?_, by simp⟩, by simp⟩, mem_univ _⟩
    intro i hi
    simpa [Function.update_of_ne (show i ≠ v by rintro rfl; exact hb hi)] using agree i hi
  · intro σ _ η _ he
    have heq : Function.update σ v c = Function.update η v c := congrArg Prod.fst he
    funext i
    by_cases hi : i = v
    · subst i; exact congrArg Prod.snd he
    simpa [Function.update_of_ne hi] using congrFun heq i

/-- The two-sided probability bounds of (2.2) for any feasible pins. -/
theorem marginal_bounds [DecidableRel G.Adj] {s d : ℕ} (hs : 0 < s) (v : Fin n)
    (hb : v ∉ B) (hc : c ∈ L v)
    (allowed : ∀ i ∈ B, i ∈ U → G.Adj v i → τ i ≠ c)
    (slack : ∀ i, G.degree i + s ≤ (L i).card) (hdeg : G.degree v ≤ d)
    (hne : (family G L U B τ ∅ c).Nonempty) :
    let S := family G L U B τ ∅ c
    let p := (((S.filter (fun σ => σ v = c)).card : ℝ) / S.card)
    (1/(q:ℝ)) * ((s:ℝ)/(s+1))^d ≤ p ∧ p ≤ 1/(s:ℝ) := by
  classical
  intro S p
  let D := (G.neighborFinset v ∩ U) \ B
  let A := S.filter (fun σ => σ v = c)
  have hsmall : (G.neighborFinset v ∩ U).card ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  have hd : D.card ≤ d :=
    (card_le_card sdiff_subset).trans (hsmall.trans hdeg)
  have hS : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (Nat.zero_le c.val |>.trans_lt c.isLt)
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  constructor
  · have hlow : (S.card : ℝ)*s^D.card ≤ (A.card : ℝ)*q*((s:ℝ)+1)^D.card := by
      exact_mod_cast marginal_lower (U := U) v hb hc allowed slack
    have hpow := pow_le_pow_of_le_one (show (0:ℝ) ≤ s/(s+1) by positivity)
      (show (s:ℝ)/(s+1) ≤ 1 from (div_le_one (by positivity)).mpr (by linarith)) hd
    refine (mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ) ≤ 1/q)).trans ?_
    change _ ≤ (A.card : ℝ) / S.card
    rw [div_pow]
    field_simp
    linarith only [hlow]
  · have hu : (A.card : ℝ) * s ≤ S.card := by
      exact_mod_cast marginal_upper (G := G) (L := L) (τ := τ) (c := c) (D := ∅)
        (U := U) (s := s) v c hb (notMem_empty _) ((Nat.add_le_add_right hsmall s).trans (slack v))
    exact (div_le_div_iff₀ hS hs').mpr (by simpa using hu)

/-- A witness for the requested color is enough to discharge the local
compatibility and positive denominator conditions. -/
theorem marginal_of_witness [DecidableRel G.Adj] {s d : ℕ} (hs : 0 < s) (v : Fin n)
    (hv : v ∈ U) (hb : v ∉ B) (slack : ∀ i, G.degree i + s ≤ (L i).card)
    (hdeg : G.degree v ≤ d) (wit : ∃ σ ∈ family G L U B τ ∅ c, σ v = c) :
    let S := family G L U B τ ∅ c
    let p := (((S.filter (fun σ => σ v = c)).card : ℝ) / S.card)
    (1/(q:ℝ)) * ((s:ℝ)/(s+1))^d ≤ p ∧ p ≤ 1/(s:ℝ) := by
  obtain ⟨σ, hσ, eq⟩ := wit
  obtain ⟨hlegal, hagree, _⟩ := mem_family.mp hσ
  refine marginal_bounds hs v hb (eq ▸ hlegal.1 v hv) ?_ slack hdeg ⟨σ, hσ⟩
  intro i hi hiU hadj
  rw [← hagree i hi, ← eq]
  exact (hlegal.2 v hv i hiU hadj).symm

end
end CountingColoring.Margins
