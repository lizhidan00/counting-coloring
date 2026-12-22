module

public import CountingColoring.TableauWidth

/-!
# Width audit independent of query realizability

The arithmetic audit below uses no witness, no LP feasibility and no assumption
on the contents of a pin set. In particular a cached call on an empty prefix,
an inconsistent raw query, or a radius at which the stopping test fails has
the same width guarantees. We bound arbitrary intermediate projections,
all partial endpoint scans, input scores, and cached child intervals.
-/

@[expose] public section
namespace CountingColoring.FM

variable {b : ℕ} {ι : Type}

/-- Intermediate integer magnitudes in comparison, multiplication, division
and addition or subtraction before any rational reduction. -/
structure Scratch (b : ℕ) (x y : ℚ) : Prop where
  nn : (x.num*y.num).natAbs ≤ 2^b
  nd : (x.num*y.den).natAbs ≤ 2^b
  dn : ((x.den:ℤ)*y.num).natAbs ≤ 2^b
  dd : x.den*y.den ≤ 2^b
  add : (x.num*y.den + (x.den:ℤ)*y.num).natAbs ≤ 2^b
  sub : (x.num*y.den - (x.den:ℤ)*y.num).natAbs ≤ 2^b

theorem Bits.scratch {x y : ℚ} (hx : Bits b x) (hy : Bits b y) :
    Scratch (2*b+1) x y := by
  have h : 2^(2*b+1) = (2:ℕ)^b * 2^b + 2^b * 2^b := by rw [pow_succ,two_mul,pow_add,mul_two]
  have he : 2^b * 2^b ≤ (2:ℕ)^(2*b+1) := by rw [h]; omega
  constructor
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul hx.1 hy.1).trans he
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hx.1 hy.2).trans he
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hx.2 hy.1).trans he
  · exact (Nat.mul_le_mul hx.2 hy.2).trans he
  · apply (Int.natAbs_add_le _ _).trans
    rw [h,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  rw [sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [h,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)

/-- Bound all products in the construction of an elimination row,
including both operands of the final subtraction, for every column. -/
def products (b : ℕ) (p m : Row ι) (i : ι) : Prop :=
  Bits b (p.a i*m.b) ∧ Bits b (p.a i*m.t) ∧ ∀ j, Bits b (p.a i*m.a j)

structure PassWidth (b : ℕ) (L : List (Row ι)) : Prop where
  rows : ∀ r ∈ L, Small b r
  ratios : ∀ r ∈ L, Bits b (-r.b / r.t)
  products : ∀ p ∈ L, ∀ m ∈ L, ∀ i, FM.products b p m i
  scans : ∀ M : List (Row ι), M ⊆ L → Bits b (lower M) ∧ Bits b (upper M)

theorem passWidth_of_small {a : ℕ} {L : List (Row ι)}
    (h : ∀ r ∈ L, Small a r) (ha : a + a ≤ b) : PassWidth b L := by
  refine ⟨fun _ hr => (h _ hr).mono (by omega),
    fun r hr => ((h r hr).1.neg.div (h r hr).2.1).mono ha,?_,?_⟩
  · intro p hp m hm i
    have he := (h p hp).2.2 i
    exact ⟨(he.mul (h m hm).1).mono ha,(he.mul (h m hm).2.1).mono ha,
      fun j => (he.mul ((h m hm).2.2 j)).mono ha⟩
  intro M hm
  have he := lower_upper_bits (L := M) (fun r hr => h r (hm hr))
  exact ⟨he.1.mono ha,he.2.mono ha⟩

end CountingColoring.FM

namespace CountingColoring.Memo
open Finset FM Adaptive Complexity

variable {n q D K d e k b : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} (A : Program G L)

def fits (b : ℕ) (x : ℚ × ℚ) := Bits b x.1 ∧ Bits b x.2

lemma fits_mono {b' : ℕ} {x : ℚ × ℚ} (h : fits b x) (hb : b ≤ b') : fits b' x :=
  ⟨h.1.mono hb,h.2.mono hb⟩

lemma assignments_bits (hq : 0 < q) {U : Finset (Fin n)} (T : Finset (U → Fin q)) :
    Bits (n*q) (T.card:ℚ) := by
  apply Bits.ofNat
  refine (card_le_univ T).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,mul_comm,pow_mul]
  exact (Nat.pow_le_pow_right hq (by simpa using U.card_le_univ : U.card ≤ n)).trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

lemma score_bits (R : Exec.Raw n q) (j : A.S R.r → Fin q) :
    Bits (Program.initial n q A.D) ((shellInput A R).f j) := by
  have hq := A.hs.trans_le A.hq
  simp only [shellInput,Exec.data,Local.score]
  split
  · exact ((assignments_bits hq _).div (assignments_bits hq _)).mono
      (by unfold Program.initial; nlinarith)
  exact Bits.one _

variable {m : ℕ} (hm : ∀ i, (A.S i).card ≤ m)

include hm in
lemma raw_bits (b k d : ℕ) (R : Exec.Raw n q) :
    fits ((6*5^(q^m))^d*Program.initial n q A.D) (run A k b d R).1 := by
  rw [run_eq]
  let X := 6*5^(q^m)
  have hp : 0 < X := by unfold X; positivity
  have hi : 0 < Program.initial n q A.D := by unfold Program.initial; omega
  have hbase (d : ℕ) : Program.initial n q A.D ≤ X^d*Program.initial n q A.D :=
    Nat.le_mul_of_pos_left _ (pow_pos hp d)
  induction d generalizing R with
  | zero =>
    rw [Exec.run,pow_zero,one_mul]
    split
    · exact A.ratBase_bits
    dsimp only
    split <;> first | exact ⟨Bits.one _,Bits.one _⟩ | exact ⟨Bits.zero _,Bits.zero _⟩
  | succ d ih =>
    rw [Exec.run]
    split
    · let Y := X^d * Program.initial n q A.D
      have hy : 0 < Y := Nat.mul_pos (pow_pos hp d) hi
      let V := Exec.vars (A.hs.trans_le A.hq) (A.S R.r)
      have hv : V.length ≤ q^m := by
        unfold V
        rw [Exec.vars_length]
        exact Nat.pow_le_pow_right (A.hs.trans_le A.hq) (hm _)
      have hstep : 6 * 5^V.length * Y ≤ X^(d+1)*Program.initial n q A.D := by
        rw [pow_succ',mul_assoc X]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hv))
      have h := (Exec.data A R (Exec.run A d)).optimize_bits hy
        (fun j => (score_bits A R j).mono (hbase d))
        (fun s J i c => (ih (Exec.child R (A.S R.r) s J i c)).1)
        (fun s J i c => (ih (Exec.child R (A.S R.r) s J i c)).2)
        (Exec.order (A.S R.r)) (List.finRange q) V
      exact ⟨(A.ratBase_bits.1.mono (hbase _)).max (h.1.mono hstep),
        (A.ratBase_bits.2.mono (hbase _)).min (h.2.mono hstep)⟩
    dsimp only
    split <;> first | exact ⟨Bits.one _,Bits.one _⟩ | exact ⟨Bits.zero _,Bits.zero _⟩


def cache (k b e : ℕ) (R : Exec.Raw n q) :=
  tabulate (shellInput A R) (fun u => run A k b e (sub A R u))

lemma read_bits {S : Finset (Fin n)} (tbl : Table S q)
    (ht : ∀ x ∈ tbl, fits b x.2.1) (u : Index S q) : fits b (read tbl u) := by
  induction tbl with
  | nil => exact ⟨Bits.zero _,Bits.zero _⟩
  | cons x xs ih =>
    obtain ⟨i,v⟩ := x
    by_cases hi : u = i
    · simpa [read,hi] using ht (i,v) List.mem_cons_self
    simpa only [read,List.lookup_cons, beq_eq_false_iff_ne.mpr hi] using
      ih (fun y hy => ht y (List.mem_cons_of_mem _ hy))

def budget (n q D m d : ℕ) := (6*5^(q^m))^d * Program.initial n q D

include hm in
lemma cache_bits (k b e : ℕ) (R : Exec.Raw n q) :
    ∀ x ∈ cache A k b e R, fits (budget n q A.D m e) x.2.1 := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact raw_bits A hm _ _ _ _

include hm in
lemma matrix_bits (k b e : ℕ) (R : Exec.Raw n q)
    (J : List (A.S R.r → Fin q))
    (hj : J.length ≤ (Exec.vars (A.hs.trans_le A.hq) (A.S R.r)).length) :
    PassWidth (budget n q A.D m (e+1)) (project J (matrix A R k b e)) := by
  let T := withTable (shellInput A R) (cache A k b e R)
  let B := budget n q A.D m e
  have hi : 0 < Program.initial n q A.D := by unfold Program.initial; omega
  have hp : 0 < 6*5^(q^m) := by positivity
  have hb : 0 < B := Nat.mul_pos (pow_pos hp _) hi
  have hbase : Program.initial n q A.D ≤ B := Nat.le_mul_of_pos_left _ (pow_pos hp e)
  have he := read_bits _ (cache_bits A hm k b e R)
  have h := T.rows_small hb (fun j => (score_bits A R j).mono hbase)
    (fun s I i c => (he (s,I,i,c)).1) (fun s I i c => (he (s,I,i,c)).2)
    (Exec.order (A.S R.r)) (List.finRange q)
  have hj' : J.length ≤ q^m := by
    rw [Exec.vars_length] at hj
    exact hj.trans (Nat.pow_le_pow_right (A.hs.trans_le A.hq) (hm _))
  apply passWidth_of_small (project_small (by omega : 0 < 3*B) h J)
  calc
    _ = 6*5^J.length*B := by ring
    _ ≤ 6*5^(q^m)*B := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj'))
    _ = budget n q A.D m (e+1) := by
      unfold B budget
      rw [pow_succ']; ring

lemma pass_mono {a : ℕ} {ι : Type} {L : List (FM.Row ι)}
    (h : PassWidth a L) (ha : a ≤ b) : PassWidth b L where
  rows r hr := (h.rows r hr).mono ha
  ratios r hr := (h.ratios r hr).mono ha
  products p hp m hm i :=
    let t := h.products p hp m hm i
    ⟨t.1.mono ha,t.2.1.mono ha, fun j => (t.2.2 j).mono ha⟩
  scans M hM := ⟨(h.scans M hM).1.mono ha,(h.scans M hM).2.mono ha⟩

/-- A bound on the actual rational data of a call. The only precondition
for a matrix is a positive depth. An inactive call need not build it. -/
structure RawWidth (k b d : ℕ) (R : Exec.Raw n q) : Prop where
  base : fits b A.ratBase
  powers : ∀ t ≤ A.D, Bits b (((A.s:ℚ)/(A.s+1))^t)
  scores : ∀ j, Bits b ((shellInput A R).f j)
  counts : ∀ T : Finset (A.U R.r → Fin q), Bits b (T.card:ℚ)
  result : fits b (run A k b d R).1
  values : ∀ e, d = e+1 → ∀ x ∈ cache A k b e R, fits b x.2.1
  reads : ∀ e, d = e+1 → ∀ u, fits b (read (cache A k b e R) u)
  passes : ∀ e, d = e+1 → ∀ J : List (A.S R.r → Fin q),
    J.length ≤ (Exec.vars (A.hs.trans_le A.hq) (A.S R.r)).length →
    PassWidth b (project J (matrix A R k b e))

include hm in
lemma raw_width_of_budget (k b d : ℕ) (R : Exec.Raw n q)
    (hb : budget n q A.D m d ≤ b) : RawWidth A k b d R := by
  have hpow : 0 < 6*5^(q^m) := by positivity
  have hi : Program.initial n q A.D ≤ b := (Nat.le_mul_of_pos_left _ (pow_pos hpow d)).trans hb
  have hmid (e : ℕ) (he : d = e+1) : budget n q A.D m e ≤ b := by
    apply le_trans _ hb
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpow (by omega))
  have hv (e : ℕ) (he : d = e+1) : ∀ x ∈ cache A k b e R, fits b x.2.1 :=
    fun _ hx => fits_mono (cache_bits A hm k b e R _ hx) (hmid e he)
  refine ⟨fits_mono A.ratBase_bits hi,?_,fun j => (score_bits A R j).mono hi,
    fun T => (assignments_bits (A.hs.trans_le A.hq) T).mono (le_trans ?_ hi),
    fits_mono (raw_bits A hm _ _ _ _) hb,hv,fun e he => read_bits _ (hv e he),?_⟩
  · intro t ht
    have hs : Bits q A.s := Bits.ofNat (A.hq.trans Nat.lt_two_pow_self.le)
    have hp := (hs.div (hs.add (Bits.one 0))).pow t
    apply hp.mono
    refine le_trans (Nat.mul_le_mul_right _ ht) (le_trans ?_ hi)
    unfold Program.initial
    rw [show q+(q+0+1) = 2*q+1 by omega]
    omega
  · unfold Program.initial
    nlinarith
  intro e he J hj
  subst d
  exact pass_mono (matrix_bits A hm k b e R J hj) hb

variable {δ : ℚ} (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)

theorem raw_width (hD : 0 < D) (hk : k ≤ K)
    (hd' : d ≤ depthRat n D q hδ) (R : Exec.Raw n q) :
    RawWidth (program G hd hq k) k (precision n D q K hδ) d R := by
  apply raw_width_of_budget _ (sphere_bound hd hD hk)
  have hg : 0 < growth D q K := by unfold growth; positivity
  have h := Nat.mul_le_mul_right (Program.initial n q D) (Nat.pow_le_pow_right hg hd')
  rw [depthRat_eq] at h
  exact h.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (le_max_right _ _))

/-- All radii, including every failed attempt. The quantification over
all raw nodes contains every descendant regardless of its starting site,
pinned assignment, reveal order or recursive branch. -/
theorem all_raw_widths (hD : 0 < D) (hj : Exec.index G hd hq hδ hδ' ≤ K) :
    let b := precision n D q K hδ
    ∀ k ≤ (execute G hd hq hδ b).2.1, ∀ d ≤ depthRat n D q hδ,
      ∀ R : Exec.Raw n q, RawWidth (program G hd hq k) k b d R := by
  intro b k hk d h R
  rw [(execute_eq G hd hq hδ hδ' b).2.1] at hk
  exact raw_width hd hq hδ hD (hk.trans hj) h R

end CountingColoring.Memo
