module

public import CountingColoring.Elimination
public import CountingColoring.Recursion

/-!
# Rational sphere programs

Enumerate all reachable prefixes, including the empty cells. Each prefix
gives a pair of linear rows for every remaining site and color. The LP
uses unit mass. Rescaling identifies its projection with the entire
homogeneous feasible image used by the real interval recursion.
-/

@[expose] public section
namespace CountingColoring.FM
open Finset Sphere

variable {Ω I C : Type} [DecidableEq I] [DecidableEq C]

/-- A list representation is used for enumeration. The caller may supply
any ordering of the variables, sites and colors. -/
structure Data (Ω I C : Type) where
  states : Finset Ω
  sites : Finset I
  coord : Ω → I → C
  f : Ω → ℚ
  l : Finset Ω → Finset I → I → C → ℚ
  u : Finset Ω → Finset I → I → C → ℚ

namespace Data

variable (A : Data Ω I C) (is : List I) (cs : List C)

def prefixes : ℕ → List (Finset Ω × Finset I)
  | 0 => [(A.states, A.sites)]
  | d + 1 =>
    let prev := prefixes d
    prev ++ prev.flatMap fun z =>
      (is.filter fun i => decide (i ∈ z.2)).flatMap fun i =>
      cs.map fun c => (cell z.1 A.coord i c, z.2.erase i)

theorem mem_sound {s : Finset Ω} {J : Finset I} {d : ℕ}
    (h : (s,J) ∈ A.prefixes is cs d) :
    Prefix A.coord A.states A.sites s J := by
  induction d generalizing s J with
  | zero =>
    simp only [prefixes,List.mem_singleton,Prod.mk.injEq] at h
    rw [h.1,h.2]
    exact .root
  | succ d ih =>
    rw [prefixes] at h
    rcases List.mem_append.mp h with h | h
    · exact ih h
    obtain ⟨⟨s',J'⟩,hm,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hh
    obtain ⟨c,_,he⟩ := List.mem_map.mp hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact .pin (ih hm) (of_decide_eq_true (List.mem_filter.mp hi).2) c

theorem card_bound {s : Finset Ω} {J : Finset I}
    (h : Prefix A.coord A.states A.sites s J) : J.card ≤ A.sites.card := by
  induction h with
  | root => exact le_rfl
  | pin _ _ _ ih => exact card_erase_le.trans ih

theorem mem_complete (hi : ∀ i, i ∈ is) (hc : ∀ c, c ∈ cs)
    {s : Finset Ω} {J : Finset I}
    (h : Prefix A.coord A.states A.sites s J)
    (d : ℕ) (hd : A.sites.card ≤ J.card + d) :
    (s,J) ∈ A.prefixes is cs d := by
  induction h generalizing d with
  | root =>
    induction d with
    | zero => simp [prefixes]
    | succ d ih =>
      rw [prefixes]
      exact List.mem_append_left _ (ih (by omega))
  | @pin s J i h hJ c ih =>
    have hle := A.card_bound h
    have hcard := card_erase_add_one hJ
    cases d with
    | zero => omega
    | succ d =>
      rw [prefixes]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(s,J),ih d (by omega),
        List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨hi _,decide_eq_true hJ⟩,
          List.mem_map.mpr ⟨c,hc c,rfl⟩⟩⟩)

variable [DecidableEq Ω]

def mark (s : Finset Ω) (v : Ω → ℚ) (j : Ω) : ℚ := if j ∈ s then v j else 0

def ind (s : Finset Ω) := mark s (fun _ => 1)

def baseRows : List (Row Ω) :=
  [⟨-1, 0, ind A.states⟩, ⟨1, 0, fun j => -ind A.states j⟩,
   ⟨0, -1, mark A.states A.f⟩, ⟨0, 1, fun j => -mark A.states A.f j⟩]

def pair (s : Finset Ω) (J : Finset I) (i : I) (c : C) : List (Row Ω) :=
  let t := cell s A.coord i c
  [⟨0, 0, fun j => ind t j - A.l s J i c * ind s j⟩,
   ⟨0, 0, fun j => A.u s J i c * ind s j - ind t j⟩]

def rows : List (Row Ω) :=
  A.baseRows ++ (A.prefixes is cs A.sites.card).flatMap fun z =>
    (is.filter fun i => decide (i ∈ z.2)).flatMap fun i =>
      cs.flatMap (A.pair z.1 z.2 i)

def optimize (vars : List Ω) := solve vars (A.rows is cs)

noncomputable section

variable [Fintype Ω]

omit [DecidableEq I] [DecidableEq C] in
lemma mark_sum (s : Finset Ω) (v : Ω → ℚ) (x : Ω → ℝ) :
    (∑ j, (mark s v j : ℝ) * x j) = mass s (x * fun j => (v j : ℝ)) := by
  rw [mass, ← sum_filter_of_ne (p := fun j => j ∈ s) (s := univ) (f := fun j => (mark s v j : ℝ) * x j) (by
    intro j _ hj
    by_contra hn
    simp [mark, hn] at hj)]
  simp only [filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun j hj => ?_
  simp [mark,hj,mul_comm]

omit [DecidableEq I] [DecidableEq C] in
lemma ind_sum (s : Finset Ω) (x : Ω → ℝ) :
    (∑ j, (ind s j : ℝ) * x j) = mass s x := by
  unfold ind
  rw [mark_sum]
  simp [mass]

omit [DecidableEq I] [DecidableEq C] in
lemma base_iff (x : Ω → ℝ) (y : ℝ) :
    (∀ r ∈ A.baseRows, 0 ≤ eval r univ x y) ↔
      mass A.states x = 1 ∧ y = mass A.states (x * fun j => (A.f j : ℝ)) := by
  simp only [baseRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, eval, Rat.cast_neg, Rat.cast_zero, Rat.cast_one, neg_mul,
    sum_neg_distrib, ind_sum, mark_sum]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    constructor <;> linarith
  rintro ⟨h₁,h₂⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

omit [DecidableEq I] in
lemma pair_iff (s : Finset Ω) (J : Finset I) (i : I) (c : C) (x : Ω → ℝ) (y : ℝ) :
    (∀ r ∈ A.pair s J i c, 0 ≤ eval r univ x y) ↔
    (A.l s J i c : ℝ) * mass s x ≤ mass (cell s A.coord i c) x ∧
    mass (cell s A.coord i c) x ≤ (A.u s J i c : ℝ) * mass s x := by
  simp only [pair, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, eval, Rat.cast_zero, zero_mul, zero_add, Rat.cast_sub, Rat.cast_mul,
    sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, ind_sum, sub_nonneg]

theorem rows_iff (hi : ∀ i, i ∈ is) (hc : ∀ c, c ∈ cs) (x : Ω → ℝ) (y : ℝ) :
    (∀ r ∈ A.rows is cs, 0 ≤ eval r univ x y) ↔
      (mass A.states x = 1 ∧ y = mass A.states (x * fun j => (A.f j : ℝ))) ∧
      Feasible A.states A.sites A.coord x
        (fun s J i c => (A.l s J i c : ℝ)) (fun s J i c => (A.u s J i c : ℝ)) := by
  simp only [rows, List.forall_mem_append, base_iff, List.forall_mem_flatMap,
    List.forall_mem_filter, decide_eq_true_eq, pair_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h s J hp i hJ c
    exact h (s,J) (A.mem_complete is cs hi hc hp _ (by omega)) i (hi i) hJ c (hc c)
  rintro h ⟨s,J⟩ hp i _ hJ c _
  exact h s J (A.mem_sound is cs hp) i hJ c

end
end Data
end CountingColoring.FM

namespace CountingColoring.Node
open Finset Sphere FM

/-- Rational input to a sphere optimization, independent of the true weights. -/
structure Encoding (T : Node) where
  f : T.Ω → ℚ
  l : Finset T.Ω → Finset T.I → T.I → T.C → ℚ
  u : Finset T.Ω → Finset T.I → T.I → T.C → ℚ
  hf : ∀ j, (f j : ℝ) = T.f j
  hl : ∀ s J i c, (l s J i c : ℝ) = T.l s J i c
  hu : ∀ s J i c, (u s J i c : ℝ) = T.u s J i c

namespace Encoding
variable {T : Node} (e : Encoding T)

def data : FM.Data T.Ω T.I T.C :=
  ⟨T.states,T.sites,T.coord,e.f,e.l,e.u⟩

variable [DecidableEq T.Ω] [Fintype T.Ω]

theorem projected (is : List T.I) (cs : List T.C)
    (hi : ∀ i, i ∈ is) (hc : ∀ c, c ∈ cs) (y : ℝ) :
    y ∈ T.values ↔ 0 ≤ y ∧ y ≤ 1 ∧ possible univ (e.data.rows is cs) y := by
  have hr (x : T.Ω → ℝ) :
      (∀ r ∈ e.data.rows is cs, 0 ≤ eval r univ x y) ↔
      (mass T.states x = 1 ∧ y = mass T.states (x*T.f)) ∧
        Feasible T.states T.sites T.coord x T.l T.u := by
    simpa only [data, e.hf, e.hl, e.hu] using e.data.rows_iff is cs hi hc x y
  constructor
  · intro hy
    obtain ⟨hl,hu⟩ := T.values_unit hy
    obtain ⟨x,hx,hm,hfe,he⟩ := hy
    let z : T.Ω → ℝ := fun j => x j / mass T.states x
    have m (s : Finset T.Ω) : mass s z = mass s x / mass T.states x := by
      simp only [z,mass,sum_div]
    refine ⟨hl,hu,z,fun j => div_nonneg (hx j) hm.le,(hr z).mpr
      ⟨⟨(m _).trans (div_self hm.ne'),?_⟩,?_⟩⟩
    · rw [he]
      simp only [mean,mass,Pi.mul_apply,z,div_mul_eq_mul_div,sum_div]
    intro s J hp i hi c
    obtain ⟨h₁,h₂⟩ := hfe s J hp i hi c
    rw [m, m, ← mul_div_assoc, ← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right h₁ hm.le, div_le_div_of_nonneg_right h₂ hm.le⟩
  rintro ⟨_,_,x,hx,h⟩
  obtain ⟨⟨hm,he⟩,hf⟩ := (hr x).mp h
  exact ⟨x,hx,hm.symm ▸ one_pos,hf,by rw [mean,hm,div_one,he]⟩

theorem optimize_extrema (vars : List T.Ω) (is : List T.I) (cs : List T.C)
    (hv : vars.Nodup) (hall : vars.toFinset = univ)
    (hi : ∀ i, i ∈ is) (hc : ∀ c, c ∈ cs) (hne : T.values.Nonempty) :
    ((e.data.optimize is cs vars).1 : ℝ) = sInf T.values ∧
      ((e.data.optimize is cs vars).2 : ℝ) = sSup T.values :=
  solve_extrema hv _ hne (by rw [hall]; exact e.projected is cs hi hc)

end Encoding
end CountingColoring.Node
