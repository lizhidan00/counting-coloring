module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Fourier–Motzkin elimination with an objective coordinate

A row is the inequality b + t*y + a·x ≥ 0, with x nonnegative. The
coordinate y is left uneliminated and is assumed to lie in [0,1].
The algorithms operate on lists of rational rows. Theorems about the
projected set quantify over arbitrary real assignments.
-/

@[expose] public section
namespace CountingColoring.FM
open Finset

structure Row (ι : Type) where
  b : ℚ
  t : ℚ
  a : ι → ℚ

variable {ι : Type}

def combine (i : ι) (p m : Row ι) : Row ι :=
  let f := fun u v => p.a i * v - m.a i * u
  ⟨f p.b m.b, f p.t m.t, fun j => f (p.a j) (m.a j)⟩

/-- Keep each upper bound paired with the implicit lower bound zero,
and pair the positive and negative rows. -/
def eliminate (i : ι) (L : List (Row ι)) : List (Row ι) :=
  L.filter (fun r => decide (r.a i ≤ 0)) ++
  (L.filter (fun r => decide (0 < r.a i))).flatMap fun p =>
    (L.filter (fun r => decide (r.a i < 0))).map (combine i p)

def project : List ι → List (Row ι) → List (Row ι)
  | [], L => L
  | i :: is, L => project is (eliminate i L)

def lower : List (Row ι) → ℚ
  | [] => 0
  | r :: L => if 0 < r.t then max (-r.b / r.t) (lower L) else lower L

def upper : List (Row ι) → ℚ
  | [] => 1
  | r :: L => if r.t < 0 then min (-r.b / r.t) (upper L) else upper L

/-- The caller supplies a duplicate-free list of variables and a feasible
system. This function uses only rational arithmetic and comparisons. -/
def solve (I : List ι) (L : List (Row ι)) : ℚ × ℚ :=
  let J := project I L
  (lower J, upper J)

noncomputable section

def eval (r : Row ι) (I : Finset ι) (x : ι → ℝ) (y : ℝ) :=
  r.b + (r.t : ℝ) * y + ∑ j ∈ I, (r.a j : ℝ) * x j

def possible (I : Finset ι) (L : List (Row ι)) (y : ℝ) : Prop :=
  ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ r ∈ L, 0 ≤ eval r I x y

theorem eval_combine (i : ι) (p m : Row ι) (I : Finset ι) (x : ι → ℝ) (y : ℝ) :
    eval (combine i p m) I x y =
      (p.a i : ℝ) * eval m I x y - (m.a i : ℝ) * eval p I x y := by
  simp only [eval, combine, Rat.cast_sub, Rat.cast_mul, sub_mul, sum_sub_distrib,
    mul_assoc, ← mul_sum]
  ring

theorem mem_eliminate (i : ι) (L : List (Row ι)) (r : Row ι) :
    r ∈ eliminate i L ↔
    (r ∈ L ∧ r.a i ≤ 0) ∨
      ∃ p ∈ L, 0 < p.a i ∧ ∃ m ∈ L, m.a i < 0 ∧ combine i p m = r := by
  simp only [eliminate, List.mem_append, List.mem_filter, decide_eq_true_eq,
    List.mem_flatMap, List.mem_map, and_assoc]

variable [DecidableEq ι]

theorem eval_insert {i : ι} {I : Finset ι} (hi : i ∉ I)
    (r : Row ι) (x : ι → ℝ) (y : ℝ) :
    eval r (insert i I) x y = eval r I x y + r.a i * x i := by
  rw [eval, eval, sum_insert hi]
  ring

theorem eval_update {i : ι} {I : Finset ι} (hi : i ∉ I)
    (r : Row ι) (x : ι → ℝ) (y v : ℝ) :
    eval r (insert i I) (Function.update x i v) y = eval r I x y + r.a i * v := by
  rw [eval_insert hi, Function.update_self]
  unfold eval
  congr 2
  exact sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]

theorem eliminate_iff {i : ι} {I : Finset ι} (hi : i ∉ I) (L : List (Row ι)) (y : ℝ) :
    possible (insert i I) L y ↔ possible I (eliminate i L) y := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,fun r hr => ?_⟩
    rcases (mem_eliminate i L r).mp hr with ⟨hr,he⟩ | ⟨p,hp,hp',m,hm,hm',rfl⟩
    · have hb := h r hr
      rw [eval_insert hi] at hb
      exact le_trans hb (add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast he) (hx i)))
    rw [eval_combine]
    have hp0 : (0:ℝ) < p.a i := by exact_mod_cast hp'
    have hm0 : (m.a i : ℝ) < 0 := by exact_mod_cast hm'
    have h₁ := mul_nonneg hp0.le (h m hm)
    have h₂ := mul_nonpos_of_nonpos_of_nonneg hm0.le (h p hp)
    rw [eval_insert hi] at h₁ h₂
    linarith only [h₁, h₂]
  rintro ⟨x,hx,h⟩
  classical
  let f (r : Row ι) := -eval r I x y / r.a i
  let B := insert 0 ((L.toFinset.filter (fun r => 0 < r.a i)).image f)
  obtain ⟨v,hv,hm⟩ := B.exists_max_image id ⟨0, mem_insert_self _ _⟩
  have hv0 : 0 ≤ v := hm 0 (mem_insert_self _ _)
  refine ⟨Function.update x i v, fun j => ?_, fun r hr => ?_⟩
  · by_cases he : j = i
    · simpa [he] using hv0
    rw [Function.update_of_ne he]
    exact hx j
  rw [eval_update hi]
  by_cases he : 0 < r.a i
  · have hle : f r ≤ v := hm _ (mem_insert_of_mem
      (mem_image_of_mem _ (mem_filter.mpr ⟨List.mem_toFinset.mpr hr,he⟩)))
    have hp : (0:ℝ) < r.a i := by exact_mod_cast he
    exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀' hp).mp hle)
  have hm0 := le_of_not_gt he
  have hbase := h r ((mem_eliminate i L r).mpr (Or.inl ⟨hr,hm0⟩))
  rcases hm0.eq_or_lt with heq | hlt
  · simpa [heq] using hbase
  rcases mem_insert.mp hv with hz | hp
  · simpa [hz] using hbase
  obtain ⟨p, hp, hvp⟩ := mem_image.mp hp
  obtain ⟨hp, hp'⟩ := mem_filter.mp hp
  have hp0 : (0:ℝ) < p.a i := by exact_mod_cast hp'
  have hc := h _ ((mem_eliminate i L _).mpr (Or.inr
    ⟨p,List.mem_toFinset.mp hp,hp',r,hr,hlt,rfl⟩))
  rw [eval_combine] at hc
  rw [← hvp]
  unfold f
  field_simp
  linarith only [hc]

theorem project_iff {I : List ι} (hI : I.Nodup) (L : List (Row ι)) (y : ℝ) :
    possible I.toFinset L y ↔
    ∀ r ∈ project I L, 0 ≤ (r.b : ℝ) + (r.t : ℝ)*y := by
  induction I generalizing L with
  | nil =>
    simp only [List.toFinset_nil, project, possible, eval, sum_empty, add_zero]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun _ => 0,fun _ => le_rfl,h⟩⟩
  | cons i I ih =>
    obtain ⟨hi, hI⟩ := List.nodup_cons.mp hI
    rw [List.toFinset_cons, eliminate_iff (by simpa using hi), project, ih hI]

omit [DecidableEq ι] in
theorem interval_iff (L : List (Row ι)) (y : ℝ)
    (hz : ∀ r ∈ L, r.t = 0 → (0 : ℝ) ≤ r.b) :
    (0 ≤ y ∧ y ≤ 1 ∧ ∀ r ∈ L, 0 ≤ (r.b : ℝ) + (r.t : ℝ)*y) ↔
      (lower L : ℝ) ≤ y ∧ y ≤ (upper L : ℝ) := by
  induction L with
  | nil => simp [lower, upper]
  | cons r L ih =>
    have h := ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))
    simp only [List.forall_mem_cons, lower, upper]
    rcases lt_trichotomy r.t 0 with ht | ht | ht
    · have ht' : (r.t : ℝ) < 0 := by exact_mod_cast ht
      rw [ite_eq_right (not_lt_of_gt ht), ite_eq_left ht, Rat.cast_min, le_min_iff,
        Rat.cast_div, Rat.cast_neg, le_div_iff_of_neg' ht']
      grind
    · have hb := hz r List.mem_cons_self ht
      simpa [ht,hb] using h
    · have ht' : (0:ℝ) < r.t := by exact_mod_cast ht
      rw [ite_eq_left ht, ite_eq_right (not_lt_of_gt ht), Rat.cast_max, max_le_iff,
        Rat.cast_div, Rat.cast_neg, div_le_iff₀' ht', neg_le_iff_add_nonneg']
      grind

/-- Exact projected image, including both endpoints. -/
theorem solve_correct {I : List ι} (hI : I.Nodup) (L : List (Row ι))
    {S : Set ℝ} (hne : S.Nonempty)
    (spec : ∀ y, y ∈ S ↔ 0 ≤ y ∧ y ≤ 1 ∧ possible I.toFinset L y) :
    S = Set.Icc ((solve I L).1 : ℝ) ((solve I L).2 : ℝ) := by
  obtain ⟨a,ha⟩ := hne
  have ha' := (project_iff hI L a).mp ((spec a).mp ha).2.2
  ext y
  rw [spec, project_iff hI]
  apply interval_iff
  intro r hr hz
  simpa [hz] using ha' r hr

theorem solve_extrema {I : List ι} (hI : I.Nodup) (L : List (Row ι))
    {S : Set ℝ} (hne : S.Nonempty)
    (spec : ∀ y, y ∈ S ↔ 0 ≤ y ∧ y ≤ 1 ∧ possible I.toFinset L y) :
    ((solve I L).1 : ℝ) = sInf S ∧ ((solve I L).2 : ℝ) = sSup S := by
  have he := solve_correct hI L hne spec
  rw [he] at hne ⊢
  have h := Set.nonempty_Icc.mp hne
  exact ⟨(csInf_Icc h).symm,(csSup_Icc h).symm⟩

end
end CountingColoring.FM
