module

public import CountingColoring.RationalProgram
public import Mathlib.Data.Rat.Lemmas

/-!
# Bit lengths in rational elimination

Bits b x bounds both components of the reduced fraction by 2^b in
magnitude. Thus b+1 magnitude bits suffice, with a separate sign.
Each Fourier–Motzkin pass multiplies the bound by at most five.
-/

@[expose] public section
namespace CountingColoring.FM
open Finset

def Bits (b : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ 2^b ∧ x.den ≤ 2^b

namespace Bits
variable {a b : ℕ} {x y : ℚ}

theorem mono (h : Bits a x) (hab : a ≤ b) : Bits b x :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) hab),h.2.trans (Nat.pow_le_pow_right (by decide) hab)⟩

theorem zero (b : ℕ) : Bits b 0 := by
  simpa [Bits] using Nat.one_le_pow b 2 (by decide)

theorem one (b : ℕ) : Bits b 1 := by
  simpa [Bits] using Nat.one_le_pow b 2 (by decide)

theorem ofNat {n : ℕ} (hn : n ≤ 2^b) : Bits b n := by
  simpa [Bits] using And.intro hn (Nat.one_le_pow b 2 (by decide))

theorem neg (h : Bits b x) : Bits b (-x) := by simpa [Bits] using h

theorem max (h : Bits b x) (h' : Bits b y) : Bits b (max x y) := by
  rcases le_total x y with he|he
  · rwa [max_eq_right he]
  rwa [max_eq_left he]

theorem min (h : Bits b x) (h' : Bits b y) : Bits b (min x y) := by
  rcases le_total x y with he|he
  · rwa [min_eq_left he]
  rwa [min_eq_right he]

theorem divInt {n d : ℤ} (hn : n.natAbs ≤ 2^b) (hd : d.natAbs ≤ 2^b) :
    Bits b (Rat.divInt n d) := by
  by_cases hz : d = 0
  · simpa [hz] using zero b
  obtain ⟨c,h₁,h₂⟩ := Rat.num_den_mk (q := Rat.divInt n d) hz rfl
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (fun h => hz (by simpa [h] using h₂))
  have h₃ := congrArg Int.natAbs h₁
  have h₄ := congrArg Int.natAbs h₂
  rw [Int.natAbs_mul] at h₃ h₄
  rw [Int.natAbs_natCast] at h₄
  exact ⟨(Nat.le_mul_of_pos_left _ hc).trans (h₃ ▸ hn),
    (Nat.le_mul_of_pos_left _ hc).trans (h₄ ▸ hd)⟩

theorem mul (hx : Bits a x) (hy : Bits b y) : Bits (a+b) (x*y) := by
  rw [Rat.mul_eq_mkRat, Rat.mkRat_eq_divInt]
  apply divInt
  · rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul hx.1 hy.1
  rw [Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul hx.2 hy.2

theorem div (hx : Bits a x) (hy : Bits b y) : Bits (a+b) (x/y) := by
  rw [Rat.div_def']
  apply divInt
  · rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul hx.1 hy.2
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul hx.2 hy.1

theorem add (hx : Bits a x) (hy : Bits b y) : Bits (a+b+1) (x+y) := by
  rw [Rat.add_num_den]
  apply divInt
  · apply (Int.natAbs_add_le _ _).trans
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    rw [pow_succ,pow_add,mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ,pow_add]
  exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem sub (hx : Bits a x) (hy : Bits b y) : Bits (a+b+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem pow (hx : Bits a x) (k : ℕ) : Bits (k*a) (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one _
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hx

theorem prod {ι : Type} {T : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ T, Bits b (f i)) :
    Bits (T.card*b) (∏ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [prod_empty]; exact one _
  | @insert i T hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (hf _ (mem_insert_self _ _)).mul (ih (fun _ hj => hf _ (mem_insert_of_mem hj)))

end Bits

variable {ι : Type} {b : ℕ}

def Small (b : ℕ) (r : Row ι) : Prop :=
  Bits b r.b ∧ Bits b r.t ∧ ∀ i, Bits b (r.a i)

theorem Small.mono {a : ℕ} {r : Row ι} (h : Small a r) (h' : a ≤ b) : Small b r :=
  ⟨h.1.mono h',h.2.1.mono h',fun i => (h.2.2 i).mono h'⟩

theorem combine_small {p m : Row ι} (hb : 0 < b) (hp : Small b p) (hm : Small b m) (i : ι) :
    Small (5*b) (combine i p m) := by
  have h (x y : ℚ) (hx : Bits b x) (hy : Bits b y) :
      Bits (5*b) (p.a i * y - m.a i * x) :=
    (((hp.2.2 i).mul hy).sub ((hm.2.2 i).mul hx)).mono (by omega)
  exact ⟨h _ _ hp.1 hm.1, h _ _ hp.2.1 hm.2.1,fun j => h _ _ (hp.2.2 j) (hm.2.2 j)⟩

theorem eliminate_small {L : List (Row ι)} (hb : 0 < b) (h : ∀ r ∈ L, Small b r) (i : ι) :
    ∀ r ∈ eliminate i L, Small (5*b) r := by
  intro r hr
  rcases (mem_eliminate i L r).mp hr with ⟨hr,_⟩|⟨p,hp,_,m,hm,_,rfl⟩
  · exact (h _ hr).mono (by omega)
  exact combine_small hb (h _ hp) (h _ hm) _

theorem project_small {L : List (Row ι)} (hb : 0 < b) (h : ∀ r ∈ L, Small b r) (I : List ι) :
    ∀ r ∈ project I L, Small (5^I.length*b) r := by
  induction I generalizing L b with
  | nil => simpa [project] using h
  | cons i I ih =>
    rw [project,List.length_cons,pow_succ,mul_assoc]
    exact ih (by omega) (eliminate_small hb h i)

theorem lower_upper_bits {L : List (Row ι)} (h : ∀ r ∈ L, Small b r) :
    Bits (b+b) (lower L) ∧ Bits (b+b) (upper L) := by
  induction L with
  | nil => exact ⟨Bits.zero _, Bits.one _⟩
  | cons r L ih =>
    obtain ⟨hl,hu⟩ := ih (fun p hp => h _ (List.mem_cons_of_mem r hp))
    have hr := h r List.mem_cons_self
    have hd := hr.1.neg.div hr.2.1
    rw [lower, upper]
    constructor
    · split
      · exact hd.max hl
      exact hl
    split
    · exact hd.min hu
    exact hu

namespace Data
variable {Ω I C : Type} [DecidableEq Ω] [DecidableEq I] [DecidableEq C]
    (A : Data Ω I C)

omit [DecidableEq I] [DecidableEq C] in
theorem mark_bits (s : Finset Ω) (v : Ω → ℚ) (hv : ∀ j, Bits b (v j)) (j : Ω) :
    Bits b (mark s v j) := by
  rw [mark]
  split
  · exact hv j
  exact Bits.zero _

omit [DecidableEq I] [DecidableEq C] in
theorem ind_bits (s : Finset Ω) (j : Ω) : Bits 0 (ind s j) :=
  mark_bits _ _ (fun _ => Bits.one _) _

omit [DecidableEq I] [DecidableEq C] in
theorem base_small (hf : ∀ j, Bits b (A.f j)) :
    ∀ r ∈ A.baseRows, Small b r := by
  simp only [baseRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  have h (j) := (ind_bits A.states j).mono (Nat.zero_le b)
  have h' := mark_bits A.states A.f hf
  exact ⟨⟨(Bits.one _).neg,Bits.zero _,h⟩, ⟨Bits.one _,Bits.zero _,fun j => (h j).neg⟩,
    ⟨Bits.zero _,(Bits.one _).neg,h'⟩, ⟨Bits.zero _,Bits.one _,fun j => (h' j).neg⟩⟩

omit [DecidableEq I] in
theorem pair_small (hb : 0 < b) (s : Finset Ω) (J : Finset I) (i : I) (c : C)
    (hl : Bits b (A.l s J i c)) (hu : Bits b (A.u s J i c)) :
    ∀ r ∈ A.pair s J i c, Small (3*b) r := by
  simp only [pair, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  let t := Sphere.cell s A.coord i c
  exact ⟨⟨Bits.zero _,Bits.zero _,fun j =>
      ((ind_bits t j).sub (hl.mul (ind_bits s j))).mono (by omega)⟩,
    ⟨Bits.zero _,Bits.zero _,fun j =>
      ((hu.mul (ind_bits s j)).sub (ind_bits t j)).mono (by omega)⟩⟩

theorem rows_small (hb : 0 < b)
    (hf : ∀ j, Bits b (A.f j)) (hl : ∀ s J i c, Bits b (A.l s J i c))
    (hu : ∀ s J i c, Bits b (A.u s J i c)) (is : List I) (cs : List C) :
    ∀ r ∈ A.rows is cs, Small (3*b) r := by
  rw [rows,List.forall_mem_append]
  refine ⟨fun _ hr => (A.base_small hf _ hr).mono (by omega),?_⟩
  simp only [List.forall_mem_flatMap]
  intro z _ i _ c _ r hr
  exact A.pair_small hb z.1 z.2 i c (hl _ _ _ _) (hu _ _ _ _) r hr

/-- Bit growth of a full spherical LP at arbitrary input precision. -/
theorem optimize_bits (hb : 0 < b)
    (hf : ∀ j, Bits b (A.f j)) (hl : ∀ s J i c, Bits b (A.l s J i c))
    (hu : ∀ s J i c, Bits b (A.u s J i c)) (is : List I) (cs : List C) (vars : List Ω) :
    Bits ((6*5^vars.length)*b) (A.optimize is cs vars).1 ∧
    Bits ((6*5^vars.length)*b) (A.optimize is cs vars).2 := by
  rw [show 6*5^vars.length*b = 5^vars.length*(3*b) + 5^vars.length*(3*b) by ring]
  exact lower_upper_bits (project_small (by omega) (A.rows_small hb hf hl hu is cs) vars)

end Data
end CountingColoring.FM

namespace CountingColoring.Program
open FM Finset Separation

def initial (n q D : ℕ) := 1 + 2*n*q + q + D*(2*q+1)

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {L : Lists n q}
    [DecidableRel G.Adj] (A : Program G L) (Q : Query G L)

theorem ratBase_bits :
    Bits (initial n q A.D) A.ratBase.1 ∧ Bits (initial n q A.D) A.ratBase.2 := by
  have hs : Bits q A.s := Bits.ofNat (A.hq.trans Nat.lt_two_pow_self.le)
  have hq : Bits q q := Bits.ofNat Nat.lt_two_pow_self.le
  have hp : Bits (q+1) ((A.s:ℚ)+1) := hs.add (Bits.one 0)
  have he : Bits (2*q+1) ((A.s:ℚ)/(A.s+1)) :=
    (hs.div hp).mono (by omega)
  exact ⟨(((Bits.one 0).div hq).mul (he.pow A.D)).mono (by unfold initial; omega),
    ((Bits.one 0).div hs).mono (by unfold initial; omega)⟩

omit [DecidableRel G.Adj] in
theorem ratFixed_bits (k : ℕ) : Bits k (ratFixed Q) := by
  rw [ratFixed]
  split
  · exact Bits.one _
  exact Bits.zero _

theorem ratData_bits (p : Query G L → ℚ × ℚ) (j : A.S Q.r → Fin q) :
    Bits (initial n q A.D) ((A.ratData Q p).f j) := by
  have hcard (T : Finset (Coloring n q)) :
      Bits (n*q) ((T.image (part (A.U Q.r))).card : ℚ) := by
    apply Bits.ofNat
    refine card_image_le.trans ((card_le_univ _).trans ?_)
    rw [show Fintype.card (Coloring n q) = q^n from by simp [Coloring],
      mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  simp only [ratData]
  split
  · exact ((hcard _).div (hcard _)).mono (by unfold initial; nlinarith)
  exact Bits.one _

variable {m : ℕ} (hm : ∀ i, (A.S i).card ≤ m)

include hm in
theorem runRat_bits (d : ℕ) :
    Bits ((6*5^(q^m))^d*initial n q A.D) (A.runRat d Q).1 ∧
    Bits ((6*5^(q^m))^d*initial n q A.D) (A.runRat d Q).2 := by
  let K := 6*5^(q^m)
  have hk : 0 < K := by unfold K; positivity
  have hi : 0 < initial n q A.D := by unfold initial; omega
  have hlo (d : ℕ) : initial n q A.D ≤ K^d*initial n q A.D :=
    Nat.le_mul_of_pos_left _ (pow_pos hk d)
  induction d generalizing Q with
  | zero =>
    rw [runRat,pow_zero,one_mul]
    split
    · exact A.ratBase_bits
    exact ⟨ratFixed_bits _ _,ratFixed_bits _ _⟩
  | succ d ih =>
    rw [runRat]
    split
    · let b := K^d*initial n q A.D
      have hb : 0 < b := Nat.mul_pos (pow_pos hk _) hi
      let V := (univ : Finset (A.S Q.r → Fin q)).toList
      have hq : 0 < q := A.hs.trans_le A.hq
      have hlen : V.length ≤ q^m := by
        simp only [V,length_toList,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
        exact Nat.pow_le_pow_right hq (hm Q.r)
      have hopt := (A.ratData Q (A.runRat d)).optimize_bits hb
        (fun j => (A.ratData_bits Q _ j).mono (hlo d))
        (fun _ _ _ _ => (ih _).1) (fun _ _ _ _ => (ih _).2) univ.toList univ.toList V
      have hstep : 6*5^V.length*b ≤ K^(d+1)*initial n q A.D := by
        rw [pow_succ',mul_assoc K]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hlen))
      exact ⟨(A.ratBase_bits.1.mono (hlo _)).max (hopt.1.mono hstep),
        (A.ratBase_bits.2.mono (hlo _)).min (hopt.2.mono hstep)⟩
    exact ⟨ratFixed_bits _ _,ratFixed_bits _ _⟩

variable {σ : Coloring n q} (legal : σ ∈ solutions G L)

include hm in
theorem ratIntervals_bits (d i : ℕ) :
    Bits ((6*5^(q^m))^d*initial n q A.D) (A.ratIntervals legal d i).1 ∧
    Bits ((6*5^(q^m))^d*initial n q A.D) (A.ratIntervals legal d i).2 := by
  rw [ratIntervals]
  split
  · exact A.runRat_bits _ hm _
  exact ⟨Bits.one _,Bits.one _⟩

include hm in
theorem ratUpper_bits (d : ℕ) :
    Bits (n*((6*5^(q^m))^d*initial n q A.D)) (A.ratUpper legal d) := by
  have h := Bits.prod (T := range n) (fun i _ => (A.ratIntervals_bits hm legal d i).1)
  rw [card_range] at h
  exact ((Bits.one 0).div h).mono (by omega)

include hm in
theorem ratLower_bits (d : ℕ) :
    Bits (n*((6*5^(q^m))^d*initial n q A.D)) (A.ratLower legal d) := by
  have h := Bits.prod (T := range n) (fun i _ => (A.ratIntervals_bits hm legal d i).2)
  rw [card_range] at h
  exact ((Bits.one 0).div h).mono (by omega)

end CountingColoring.Program
