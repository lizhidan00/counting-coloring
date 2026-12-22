module

public import CountingColoring.HardCore
public import CountingColoring.Polynomial
public import CountingColoring.EmptySet

/-!
# Deletion flow for a finite hard-core measure

The flow is defined by its marginals, with a uniformly selected next deletion
from a uniformly selected subset of the initial independent set.  The
conservation identity is proved separately for each initial set.  Zero mass
vertices and inadmissible configurations are retained in the ambient space,
but only positive mass states are used to index edges.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.HC.Flow
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (l : V → ℝ)

lemma mark (f : Finset V → V → ℝ) :
    ∑ I, ∑ j ∈ I, f I j = ∑ I : Finset V, ∑ j, if j ∉ I then f (insert j I) j else 0 := by
  have h (I : Finset V) : ∑ j ∈ I, f I j = ∑ j, if j ∈ I then f I j else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [h]
  rw [sum_comm, sum_comm (s := (univ : Finset (Finset V)))]
  refine sum_congr rfl fun j _ => ?_
  let e := Function.Involutive.toPerm (toggle j) (toggle_twice j)
  rw [← Equiv.sum_comp e (fun I => if j ∈ I then f I j else 0)]
  refine sum_congr rfl fun I _ => ?_
  change (if j ∈ toggle j I then f (toggle j I) j else 0) = _
  by_cases hj : j ∈ I <;> simp [toggle,hj]

omit [Fintype V] in
lemma wt_union_le (hl : ∀ i, 0 ≤ l i) {I J : Finset V} (hd : Disjoint I J) :
    wt G l (I ∪ J) ≤ wt G l I * wt G l J := by
  by_cases he : indep G (I ∪ J)
  · have hi : indep G I := fun i h j h' => he i (mem_union_left _ h) j (mem_union_left _ h')
    have hj : indep G J := fun i h j h' => he i (mem_union_right _ h) j (mem_union_right _ h')
    simp [wt,he,hi,hj,prod_union hd]
  rw [show wt G l (I ∪ J) = 0 from ite_eq_right he]
  exact mul_nonneg (wt_nonneg G l hl _) (wt_nonneg G l hl _)

omit [Fintype V] [DecidableEq V] in
lemma wt_single (j : V) : wt G l {j} = l j := by
  have h : indep G {j} := by simp [indep]
  simp [wt,h]

def mass (n : ℕ) := ∑ I : Finset V, if I.card = n then wt G l I else 0

lemma mark_mass (n : ℕ) :
    (n+1 : ℝ) * mass G l (n+1) =
      ∑ I : Finset V, ∑ j, if j ∉ I ∧ I.card = n then wt G l (insert j I) else 0 := by
  have h := mark (fun I : Finset V => fun _ => if I.card = n+1 then wt G l I else 0)
  refine Eq.trans ?_ (h.trans ?_)
  · rw [mass,mul_sum]
    refine sum_congr rfl fun I _ => ?_
    by_cases hi : I.card = n+1 <;> simp [hi]
  refine sum_congr rfl fun I _ => sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I
  · simp [hj]
  simp [hj,card_insert_of_notMem hj]

lemma mass_rec (hl : ∀ i, 0 ≤ l i) (n : ℕ) :
    (n+1 : ℝ) * mass G l (n+1) ≤ (∑ i, l i) * mass G l n := by
  rw [mark_mass,mass,mul_sum]
  refine sum_le_sum fun I _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  next h =>
    rw [ite_eq_left h.2, ← wt_single G l j]
    simpa only [singleton_union] using
      wt_union_le G l hl (show Disjoint {j} I from disjoint_singleton_left.mpr h.1)
  exact mul_nonneg (hl j) (by split; exact wt_nonneg G l hl _; exact le_rfl)

lemma mass_zero : mass G l 0 = 1 := by simp [mass,wt,indep]

lemma mass_one : mass G l 1 = ∑ i, l i := by
  have h := mark_mass G l 0
  rw [sum_comm] at h
  simpa [and_comm,ite_and,wt_single] using h

def law (n : ℕ) := mass G l n / Z G l

omit [DecidableEq V] in
lemma law_nonneg (hl : ∀ i, 0 ≤ l i) (n : ℕ) : 0 ≤ law G l n := by
  apply div_nonneg _ (Z_pos G l hl).le
  exact sum_nonneg fun I _ => by split; exact wt_nonneg G l hl _; exact le_rfl

lemma law_rec (hl : ∀ i, 0 ≤ l i) (n : ℕ) :
    (n+1 : ℝ) * law G l (n+1) ≤ (∑ i, l i) * law G l n := by
  rw [law,law,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mass_rec G l hl n) (Z_pos G l hl).le

omit [DecidableEq V] in
lemma law_test {N : ℕ} (hn : Fintype.card V ≤ N) (f : ℕ → ℝ) :
    ∑ n ∈ range (N+1), law G l n * f n = ∑ I, μ G l I * f I.card := by
  simp only [law,mass,sum_div,sum_mul,ite_div,zero_div,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  have hi : I.card < N+1 := Nat.lt_succ_of_le (I.card_le_univ.trans hn)
  simp [hi,μ]

omit [DecidableEq V] in
lemma law_sum (hl : ∀ i, 0 ≤ l i) {N : ℕ} (hn : Fintype.card V ≤ N) :
    ∑ n ∈ range (N+1), law G l n = 1 := by
  simpa [μ_sum G l hl] using law_test G l hn (fun _ => 1)

def step (S J : Finset V) : ℝ :=
  if S ⊆ J then 1 / ((S.card : ℝ) * (J.card.choose S.card : ℝ)) else 0

def flow (S : Finset V) := ∑ J, μ G l J * step S J

omit [Fintype V] in
lemma step_nonneg (S J : Finset V) : 0 ≤ step S J := by
  unfold step
  split <;> positivity

lemma flow_nonneg (hl : ∀ i, 0 ≤ l i) (S : Finset V) : 0 ≤ flow G l S :=
  sum_nonneg fun J _ => mul_nonneg (μ_nonneg G l hl J) (step_nonneg S J)

/-- Pointwise comparison by deleting the prescribed subset. -/
lemma flow_le (hl : ∀ i, 0 ≤ l i) {N : ℕ} (hn : Fintype.card V ≤ N)
    {S : Finset V} {k : ℕ} (hs : S.card = k+1) :
    flow G l S ≤ wt G l S * Deletion.rate (law G l) N k := by
  rw [Deletion.rate, law_test G l hn, mul_sum]
  let F (J : Finset V) := wt G l S * (μ G l J * Deletion.levelFactor k J.card)
  have hf (J : Finset V) : 0 ≤ F J := mul_nonneg (wt_nonneg G l hl S)
    (mul_nonneg (μ_nonneg G l hl J) (by unfold Deletion.levelFactor; positivity))
  let A := univ.filter (fun J : Finset V => S ⊆ J)
  have hA : flow G l S = ∑ J ∈ A, μ G l J * step S J := by
    symm
    apply sum_subset (subset_univ A)
    intro J _ hj
    have e : ¬ S ⊆ J := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [step,e]
  rw [hA]
  calc
    _ ≤ ∑ J ∈ A, F (J \ S) := by
      refine sum_le_sum fun J hj => ?_
      have h := (mem_filter.mp hj).2
      have hwt := wt_union_le G l hl (show Disjoint S (J \ S) from sdiff_disjoint.symm)
      rw [union_sdiff_of_subset h] at hwt
      have hc : k+1+(J \ S).card = J.card := by
        rw [← hs,card_sdiff_of_subset h,Nat.add_sub_of_le (card_le_card h)]
      unfold F
      rw [μ,μ,← mul_assoc,← mul_div_assoc]
      have he : Deletion.levelFactor k (J \ S).card = step S J := by
        rw [Deletion.levelFactor,hc,step,ite_eq_left h,hs,Nat.cast_add,Nat.cast_one]
      rw [he]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hwt (Z_pos G l hl).le)
        (step_nonneg S J)
    _ = ∑ J ∈ A.image (· \ S), F J := by
      symm
      apply sum_image
      intro I hi J hj e
      exact (sdiff_union_of_subset (mem_filter.mp hi).2).symm.trans
        ((congrArg (· ∪ S) e).trans (sdiff_union_of_subset (mem_filter.mp hj).2))
    _ ≤ ∑ J, F J := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun J _ _ => hf J

lemma flow_zero (hl : ∀ i, 0 ≤ l i) {S : Finset V} (hz : wt G l S = 0) :
    flow G l S = 0 := by
  have hp : S.Nonempty := by
    by_contra! he
    simp [he,wt,indep] at hz
  have he := flow_le G l hl le_rfl (show S.card = S.card - 1 + 1 from
    (Nat.sub_add_cancel (card_pos.mpr hp)).symm)
  exact le_antisymm (by simpa [hz] using he) (flow_nonneg G l hl S)

lemma flow_one (hl : ∀ i, 0 ≤ l i) {S : Finset V} (hs : S.card = 1) :
    wt G l S ≤ Z G l * flow G l S := by
  have he := single_le_sum (f := fun J => μ G l J * step S J)
    (fun J _ => mul_nonneg (μ_nonneg G l hl J) (step_nonneg S J)) (mem_univ S)
  have h : wt G l S / Z G l ≤ flow G l S := by simpa [μ,step,hs,flow] using he
  rw [mul_comm]
  exact (div_le_iff₀ (Z_pos G l hl)).mp h

lemma step_in (S J : Finset V) :
    (∑ j, if j ∉ S then step (insert j S) J else 0) =
      if S ⊆ J then ((J \ S).card : ℝ) * (1 / (((S.card : ℝ)+1) *
        (J.card.choose (S.card+1) : ℝ))) else 0 := by
  by_cases he : S ⊆ J
  · rw [ite_eq_left he, ← nsmul_eq_mul, ← sum_const]
    rw [← show (univ.filter (fun j => j ∈ J \ S)) = J \ S by ext; simp, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [hj,step,insert_subset_iff,he]
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro j _
  simp [step,insert_subset_iff,he]

private lemma choose_step {k n : ℕ} (hk : k < n) :
    ((n-k:ℕ):ℝ) * (1 / (((k:ℝ)+1) * (n.choose (k+1) : ℝ))) = 1 / (n.choose k : ℝ) := by
  have h1 : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have h2 : (0:ℝ) < n.choose (k+1) := by exact_mod_cast Nat.choose_pos hk
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) h1.ne',mul_one,one_mul,
    mul_comm,mul_comm ((k:ℝ)+1)]
  exact_mod_cast (Nat.choose_succ_right_eq n k).symm

lemma step_balance (S J : Finset V) :
    (S.card : ℝ) * step S J - (∑ j, if j ∉ S then step (insert j S) J else 0) =
      (if J = S then 1 else 0) - if (∅ : Finset V) = S then 1 else 0 := by
  rw [step_in,step]
  by_cases hs : S ⊆ J
  · rw [ite_eq_left hs,ite_eq_left hs,card_sdiff_of_subset hs]
    by_cases hj : J = S
    · subst J
      by_cases he : ∅ = S
      · simp [← he]
      have hp : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp (Ne.symm he))
      simp [he,hp]
    have hlt := lt_of_le_of_ne (card_le_card hs) (fun h => hj (eq_of_subset_of_card_le hs h.ge).symm)
    rw [choose_step hlt,ite_eq_right hj]
    by_cases he : ∅ = S
    · simp [← he]
    have hp : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp (Ne.symm he))
    rw [ite_eq_right he,← mul_div_assoc,mul_one,div_mul_eq_div_div,div_self hp]
    ring
  have hj : J ≠ S := fun h => hs (by rw [h])
  have he : ∅ ≠ S := fun h => hs (by rw [← h]; simp)
  simp [hs,hj,he]

lemma flow_balance (hl : ∀ i, 0 ≤ l i) (S : Finset V) :
    (S.card : ℝ) * flow G l S - (∑ j, if j ∉ S then flow G l (insert j S) else 0) =
      μ G l S - if (∅ : Finset V) = S then 1 else 0 := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun J _ => congrArg (μ G l J * ·) (step_balance S J))
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte, sum_ite_irrel,sum_const_zero, μ_sum G l hl] at h
  rw [← h,flow,mul_sum]
  congr 1
  · exact sum_congr rfl fun J _ => mul_left_comm _ _ _
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := (univ : Finset (Finset V)))]
  simp only [flow,sum_ite_irrel,sum_const_zero]

abbrev Edge := { e : Finset V × V // e.2 ∈ e.1 ∧ 0 < wt G l e.1 }

variable {G l}
def src (e : Edge G l) := e.val.1
def site (e : Edge G l) := e.val.2
def dst (e : Edge G l) := (src e).erase (site e)
def ρ (e : Edge G l) := wt G l (src e)
def prob (e : Edge G l) := flow G l (src e)

variable (G l)
lemma edge_sum (hl : ∀ i, 0 ≤ l i) (f : Finset V → V → ℝ)
    (hf : ∀ S j, wt G l S = 0 → f S j = 0) :
    ∑ e : Edge G l, f (src e) (site e) = ∑ S, ∑ j ∈ S, f S j := by
  let P (e : Finset V × V) := e.2 ∈ e.1 ∧ 0 < wt G l e.1
  have h := sum_subtype (p := P) (F := inferInstanceAs (Fintype (Edge G l))) (univ.filter P) (by simp) (fun e => f e.1 e.2)
  refine h.symm.trans ?_
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : 0 < wt G l I
  · simp only [hi,and_true,← sum_filter]
    simp
  simp [hi,hf I _ (le_antisymm (le_of_not_gt hi) (wt_nonneg G l hl I))]

lemma balance (hl : ∀ i, 0 ≤ l i) (S : Finset V) :
    (∑ e : Edge G l, if src e = S then prob e else 0) -
    (∑ e : Edge G l, if dst e = S then prob e else 0) =
    μ G l S - if (∅ : Finset V) = S then 1 else 0 := by
  unfold prob dst
  rw [← flow_balance G l hl S]
  congr 1
  · rw [edge_sum G l hl (fun I _ => if I = S then flow G l I else 0)
      (fun I _ hz => by simp [flow_zero G l hl hz])]
    simp
  rw [edge_sum G l hl (fun I j => if I.erase j = S then flow G l I else 0)
    (fun I _ hz => by simp [flow_zero G l hl hz]),mark,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem S (mem_univ _)]
  · by_cases hj : j ∈ S <;> simp [hj]
  intro I _ hi
  by_cases hj : j ∈ I <;> simp [hj,hi]


abbrev Level (k : ℕ) := {e : Edge G l // (src e).card = k+1}

lemma sum_level (k : ℕ) (f : Edge G l → ℝ) :
    ∑ e : Level G l k, f e.val =
      ∑ e : Edge G l, if (src e).card = k+1 then f e else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) f).symm

lemma first_mass (hl : ∀ i, 0 ≤ l i) :
    ∑ e : Level G l 0, ρ e.val = ∑ i, l i := by
  rw [sum_level G l 0 ρ,← mass_one G l]
  unfold ρ
  rw [edge_sum G l hl (fun I _ => if I.card = 0+1 then wt G l I else 0)
    (fun I _ hz => by simp [hz]),mass]
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : I.card = 1 <;> simp [hi]

lemma level_prob (hl : ∀ i, 0 ≤ l i) {N : ℕ} (hn : Fintype.card V ≤ N) (k : ℕ) :
    ∑ e : Level G l k, prob e.val = Deletion.levelProb (law G l) N k := by
  let f (n : ℕ) : ℝ := if k < n then 1 else 0
  have ht := EmptySet.deletion_telescope (E := Edge G l) src dst ∅ prob (μ G l)
    (fun I => f I.card) (balance G l hl)
  have hf : f (∅ : Finset V).card = 0 := by simp [f]
  rw [hf,zero_add,← law_test G l hn f] at ht
  rw [sum_level G l k prob]
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · refine sum_congr rfl fun e _ => ?_
    have hpos := card_pos.mpr (show (src e).Nonempty from ⟨site e,e.property.1⟩)
    rw [dst,card_erase_of_mem (show site e ∈ src e from e.property.1)]
    unfold f
    split_ifs <;> first | omega | ring
  simp [Deletion.levelProb,f,mul_ite]

lemma levels (f : Edge G l → ℝ) {N : ℕ} (hn : Fintype.card V ≤ N) :
    ∑ k ∈ range N, ∑ e : Level G l k, f e.val = ∑ e, f e := by
  simp_rw [sum_level G l _ f]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hpos := card_pos.mpr (show (src e).Nonempty from ⟨site e,e.property.1⟩)
  have hhi := (src e).card_le_univ.trans hn
  rw [sum_eq_single_of_mem ((src e).card-1) (mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega)]
  exact fun _ _ h => ite_eq_right (by omega)

/-- Hard-core deletion budget with no sign assumption beyond nonnegative activities. -/
theorem cost (hl : ∀ i, 0 ≤ l i) (hcap : ∑ i, l i ≤ 5/2)
    {γ : ℝ} (hγ : 1/2 + 21*(∑ i, l i)/100 ≤ γ) :
    (1+∑ i, l i)/Z G l + (∑ e : Edge G l, prob e ^ 2 / ρ e) / γ ≤ 3/2 := by
  let N := max 15 (Fintype.card V)
  have hn : Fintype.card V ≤ N := le_max_right _ _
  have hN : 15 ≤ N := le_max_left _ _
  rw [← levels G l (fun e => prob e ^ 2 / ρ e) hn]
  refine Deletion.flow_from_transitions (E := Level G l) (sum_nonneg fun i _ => hl i)
    hcap (Z_pos G l hl) hγ (law G l) (law_nonneg G l hl)
    (by rw [law,mass_zero]) (by rw [law,law,mass_one,mass_zero]; ring)
    (law_rec G l hl) hN (law_sum G l hl hn) (fun _ e => ρ e.val) (fun _ e => prob e.val)
    (fun _ e => e.val.property.2) (fun _ e => flow_nonneg G l hl _)
    (first_mass G l hl) (fun k _ => level_prob G l hl hn k) ?_ ?_
  · intro e
    rw [le_div_iff₀ (show 0 < ρ e.val from e.val.property.2),one_mul]
    exact flow_one G l hl e.property
  intro k _ e
  rw [div_le_iff₀ (show 0 < ρ e.val from e.val.property.2),mul_comm]
  exact flow_le G l hl hn e.property

end CountingColoring.HC.Flow
