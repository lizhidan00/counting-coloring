module

public import CountingColoring.MeasuredTime
public import Mathlib.Data.Nat.Size

/-!
# Intermediate precision of the measured search

For every valid local query and every LP up to the chosen depth, all
rational rows, including every intermediate elimination tableau, fit in
the accounting precision. The rational endpoint extraction and every
partial product satisfy the same bound. Depth and stopping comparisons
need at most a constant factor more.
-/

@[expose] public section
namespace CountingColoring.Memo
open Finset FM Adaptive Complexity

variable {n q D K d e k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} (A : Program G L)

def matrix (R : Exec.Raw n q) (k b e : ℕ) :=
  let tbl := tabulate (shellInput A R) (fun u => run A k b e (sub A R u))
  let M := withTable (shellInput A R) tbl
  M.rows (Exec.order (A.S R.r)) (List.finRange q)

/-- Every entry of the cached tableau agrees with the semantic rational
matrix. This includes calls with arbitrary defaults on unpinned sites. -/
theorem matrix_eq (Q : Query G L) {σ : Coloring n q} (h : ∀ i ∈ Q.pins, σ i = Q.σ i)
    (k b e : ℕ) :
    matrix A ⟨Q.pins,σ,Q.r,Q.a⟩ k b e =
      (A.ratData Q (A.runRat e)).rows (Exec.order (A.S Q.r)) (List.finRange q) := by
  let R : Exec.Raw n q := ⟨Q.pins,σ,Q.r,Q.a⟩
  let B := A.ratData Q (A.runRat e)
  unfold matrix
  rw [table_rows]
  refine FM.Data.rows_ext _ _ _ _ ?_ rfl rfl ?_ ?_
  · dsimp only [Exec.data,Program.ratData]
    rw [Local.choices_eq _ _ _ _ _ A.site_slack,Exec.restrict_eq Q h]
  · funext ξ
    change Local.score G L Q.pins σ (A.U Q.r) (A.S Q.r) Q.r (A.inside _) Q.a ξ = _
    rw [Local.score,Local.choices_eq _ _ _ _ _ A.site_slack,
      Local.completions_eq _ _ _ _ _ _ A.site_slack,Exec.restrict_eq Q h]
    dsimp only
    rw [filter_image]
    rfl
  intro s J hp i c
  have he := Exec.run_eq A e _ _ (Exec.child_match (R := R) (Q := Q)
    ⟨rfl,rfl,rfl,h⟩ (A.S Q.r) hp i c)
  rw [← run_eq A k b] at he
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

variable (hd : ∀ i, G.degree i ≤ D) (hq : D < q) (hD : 0 < D) (hk : k ≤ K)

include hD hk in
theorem tableau (Q : Query G (full n q)) {σ : Coloring n q}
    (h : ∀ i ∈ Q.pins, σ i = Q.σ i)
    (he : e+1 ≤ d) (b : ℕ)
    (J : List (Balls.shell G (k+2) Q.r → Fin q))
    (hj : J.length ≤ q^sphereSize D K)
    (r : Row (Balls.shell G (k+2) Q.r → Fin q))
    (hr : r ∈ project J (matrix (program G hd hq k) ⟨Q.pins,σ,Q.r,Q.a⟩ k b e)) :
    Small (growth D q K ^ d * Program.initial n q D) r ∧
    Bits (growth D q K ^ d * Program.initial n q D) (-r.b / r.t) := by
  let A := program G hd hq k
  let Z := A.ratData Q (A.runRat e)
  let B := growth D q K ^ e * Program.initial n q D
  have hg : 0 < growth D q K := by unfold growth; positivity
  have hi : 0 < Program.initial n q D := by unfold Program.initial; omega
  have hb : 0 < B := Nat.mul_pos (pow_pos hg _) hi
  have hm : ∀ i, (A.S i).card ≤ sphereSize D K := sphere_bound hd hD hk
  have hcoeff (j) : Bits B (Z.f j) :=
    (A.ratData_bits Q _ j).mono (Nat.le_mul_of_pos_left _ (pow_pos hg e))
  have hrow := Z.rows_small hb hcoeff
    (fun s J i c => (A.runRat_bits (Q.next _ s J i c) hm e).1)
    (fun s J i c => (A.runRat_bits (Q.next _ s J i c) hm e).2)
    (Exec.order (A.S Q.r)) (List.finRange q)
  rw [matrix_eq A Q h] at hr
  have hs := project_small (by omega : 0 < 3*B) hrow J r hr
  have ht : 5^J.length*(3*B) + 5^J.length*(3*B) ≤ growth D q K ^ d * Program.initial n q D := by
    calc
      _ = 6*5^J.length*B := by ring
      _ ≤ growth D q K * B := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hj))
      _ = growth D q K ^ (e+1) * Program.initial n q D := by rw [pow_succ',mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg he)
  exact ⟨hs.mono ((Nat.le_add_right _ _).trans ht),(hs.1.neg.div hs.2.1).mono ht⟩

variable {δ : ℚ} (hδ : 0 < δ)

theorem input_bits (δ : ℚ) : Bits (inputBits δ) δ :=
  ⟨(Nat.lt_size_self _).le.trans (by
    exact Nat.pow_le_pow_right (by decide) (by unfold inputBits; omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold inputBits; omega))⟩

theorem precision_base (n D q K : ℕ) :
    inputBits δ ≤ precision n D q K hδ ∧
    n ≤ precision n D q K hδ ∧
    depthRat n D q hδ ≤ precision n D q K hδ ∧
    Program.initial n q D ≤ precision n D q K hδ := by
  have hg : 0 < growth D q K := by unfold growth; positivity
  unfold precision width
  rw [depthRat_eq]
  exact ⟨le_trans (by unfold size; omega) (le_max_left _ _),
    le_trans (by unfold size; omega) (le_max_left _ _),
    depth_le_width _ _ _ _ _ _,
    le_trans ((Nat.le_mul_of_pos_left _ (pow_pos hg _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))) (le_max_right _ _)⟩

include hD hk in
theorem partial_product (T : Finset ℕ)
    (ht : T.card ≤ n) (upper : Bool) :
    let p := (program G hd hq k).ratIntervals (Greedy.witness_valid G hd hq) (depthRat n D q hδ)
    Bits (precision n D q K hδ) (∏ i ∈ T, if upper then (p i).1 else (p i).2) := by
  let A := program G hd hq k
  intro p
  have hm (i : ℕ) := A.ratIntervals_bits (sphere_bound hd hD hk)
    (Greedy.witness_valid G hd hq) (depthRat n D q hδ) i
  have hp (i : ℕ) : Bits (growth D q K ^ depthRat n D q hδ * Program.initial n q D)
      (if upper then (p i).1 else (p i).2) := by
    split
    · exact (hm i).1
    exact (hm i).2
  refine (Bits.prod (T := T) (fun i _ => hp i)).mono ?_
  rw [depthRat_eq]
  exact le_trans (Nat.mul_le_mul_right _ (ht.trans (Nat.le_succ n))) (le_max_right _ _)

include hD hk in
theorem comparison_bits :
    let b := precision n D q K hδ
    let p := attempt G hd hq hδ b k
    Bits b p.1.2 ∧ Bits (2*b+1) ((1+δ)*p.1.1) := by
  intro b p
  have hprod (u : Bool) := partial_product hd hq hD hk hδ (Finset.range n)
    (by simp) u
  have hi := (input_bits δ).mono (precision_base hδ n D q K).1
  have hu : Bits b p.1.2 := by
    rw [show p.1 = _ from (trial_eq G hd hq hδ b k).1,Exec.interval_eq]
    exact ((Bits.one 0).div (hprod true)).mono (by omega)
  have hl : Bits b p.1.1 := by
    rw [show p.1 = _ from (trial_eq G hd hq hδ b k).1,Exec.interval_eq]
    exact ((Bits.one 0).div (hprod false)).mono (by omega)
  exact ⟨hu,(((Bits.one 0).add hi).mul hl).mono (by unfold b; omega)⟩

include hD hk in
theorem tableau_precision (Q : Query G (full n q)) {σ : Coloring n q}
    (h : ∀ i ∈ Q.pins, σ i = Q.σ i)
    (he : e+1 ≤ depthRat n D q hδ)
    (J : List (Balls.shell G (k+2) Q.r → Fin q))
    (hj : J.length ≤ (Exec.vars ((Nat.zero_le D).trans_lt hq)
      (Balls.shell G (k+2) Q.r)).length)
    (r : Row (Balls.shell G (k+2) Q.r → Fin q))
    (hr : r ∈ project J (matrix (program G hd hq k) ⟨Q.pins,σ,Q.r,Q.a⟩ k
      (precision n D q K hδ) e)) :
    Small (precision n D q K hδ) r ∧
      Bits (precision n D q K hδ) (-r.b / r.t) := by
  rw [Exec.vars_length] at hj
  have hv := hj.trans (Nat.pow_le_pow_right ((Nat.zero_le D).trans_lt hq)
    (sphere_bound hd hD hk _))
  obtain ⟨h₁,h₂⟩ := tableau hd hq hD hk Q h he _ J hv r hr
  have hl : growth D q K ^ depthRat n D q hδ * Program.initial n q D ≤
      precision n D q K hδ := by
    rw [depthRat_eq]
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) (le_max_right _ _)
  exact ⟨h₁.mono hl,h₂.mono hl⟩

include hd hq in
theorem depth_comparison_bits (K : ℕ) (he : e ≤ depthRat n D q hδ) :
    let b := precision n D q K hδ
    Bits (3*b+2) (4*n*factorRat D q) ∧ Bits (2*b) (2^e*δ) := by
  let b := precision n D q K hδ
  intro _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := precision_base hδ n D q K
  have hn : Bits b n := Bits.ofNat (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) h₂))
  have h₂' : Bits 1 2 := by norm_num [Bits]
  have h₄' : Bits 2 4 := by norm_num [Bits]
  have hf : Bits (b+b) (factorRat D q) :=
    let hx := (program G hd hq 0).ratBase_bits
    (hx.2.mono h₄).div (hx.1.mono h₄)
  exact ⟨((h₄'.mul hn).mul hf).mono (by unfold b; omega),
    ((h₂'.pow e).mul ((input_bits δ).mono h₁)).mono (by omega)⟩

end CountingColoring.Memo
