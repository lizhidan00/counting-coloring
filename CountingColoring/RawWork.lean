module

public import CountingColoring.RawWidth

/-!
# Audited work of the adaptive algorithm

Every attempt up to and including the successful one has the stated
width and cardinality bounds. The estimates hold uniformly over the
raw inputs to a call, including every child. A local assignment is
enumerated only on the current sphere or on the current ball.

Work uses the rational arithmetic and graph-scan blocks of Memo.block.
The count is a mathematical cost model. It is independent of any
particular compiler, memory allocator or representation of the graph.
-/

@[expose] public section
namespace CountingColoring.FM

lemma projected_length {ι : Type} (I : List ι) (L : List (Row ι)) :
    (project I L).length + 1 ≤ (L.length+1)^(2^I.length) := by
  induction I generalizing L with
  | nil => simp [project]
  | cons i I ih =>
    rw [project,List.length_cons,pow_succ',pow_mul]
    exact (ih (eliminate i L)).trans (Nat.pow_le_pow_left (elimination_size i L) _)

end CountingColoring.FM

namespace CountingColoring.Memo
open Finset FM Adaptive Complexity

variable {n q D K d k b : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} (A : Program G L)

def rowLimit (D q K : ℕ) :=
  (maxRows (sphereSize D K) q + 1)^(2^(q^sphereSize D K))

def candidates (D q K : ℕ) := q^((K+3)*sphereSize D K)

/-- The assignment spaces, the size of the memo table, and intermediate
matrix size are bounded by constants depending only on D, q and K. -/
structure Dimensions (K k b : ℕ) (R : Exec.Raw n q) : Prop where
  sphere : (A.S R.r).card ≤ sphereSize A.D K
  ball : (A.U R.r ∪ A.S R.r).card ≤ (K+3)*sphereSize A.D K
  enumeration : ∀ T ⊆ A.U R.r ∪ A.S R.r, Fintype.card (T → Fin q) ≤ candidates A.D q K
  states : (shellInput A R).states.card ≤ q^sphereSize A.D K
  keyCount : (keys (shellInput A R)).length ≤ arity A.D q K
  table : ∀ e, (cache A k b e R).length ≤ arity A.D q K
  varCount : (Exec.vars (A.hs.trans_le A.hq) (A.S R.r)).length ≤ q^sphereSize A.D K
  rows : ∀ e, (matrix A R k b e).length ≤ maxRows (sphereSize A.D K) q
  projected : ∀ e, ∀ J : List (A.S R.r → Fin q), J.length ≤ q^sphereSize A.D K →
    (project J (matrix A R k b e)).length + 1 ≤ rowLimit A.D q K
  reads : ∀ s ≤ q^sphereSize A.D K, FM.reads s ≤ 5^(q^sphereSize A.D K)
  operations : ∀ e,
    FM.ops (Exec.vars (A.hs.trans_le A.hq) (A.S R.r)) (matrix A R k b e) ≤
      maxOps (q^sphereSize A.D K) (maxRows (sphereSize A.D K) q)

lemma dim_of_local (K k b : ℕ) (R : Exec.Raw n q)
    (hm : (A.S R.r).card ≤ sphereSize A.D K)
    (hu : (A.U R.r ∪ A.S R.r).card ≤ (K+3)*sphereSize A.D K) :
    Dimensions A K k b R := by
  have hq := A.hs.trans_le A.hq
  have hv : (Exec.vars hq (A.S R.r)).length ≤ q^sphereSize A.D K := by
    rw [Exec.vars_length]
    exact Nat.pow_le_pow_right hq hm
  have ht : (keys (shellInput A R)).length ≤ arity A.D q K := by
    rw [← List.toFinset_card_of_nodup (keys_nodup _)]
    exact (card_le_univ _).trans (table_size hm hq)
  have hr (e : ℕ) : (matrix A R k b e).length ≤ maxRows (sphereSize A.D K) q := by
    let B := withTable (shellInput A R) (cache A k b e R)
    refine (B.row_count (Exec.order (A.S R.r)) (List.finRange q)).trans ?_
    have he : B.sites.card = (A.S R.r).card := card_univ.trans (Fintype.card_coe _)
    rw [he,Exec.order_length,List.length_finRange]
    unfold maxRows
    gcongr
    omega
  refine ⟨hm,hu,?_,?_,ht,?_,hv,hr,?_,?_,?_⟩
  · intro T h
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    exact Nat.pow_le_pow_right hq ((card_le_card h).trans hu)
  · refine (card_le_univ _).trans ?_
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    exact Nat.pow_le_pow_right hq hm
  · intro e
    simpa only [cache,tabulate,List.length_map] using ht
  · intro e J hJ
    apply (projected_length J _).trans
    unfold rowLimit
    have h := hr e
    gcongr
    omega
  · intro s hs
    exact (reads_bound s).trans (Nat.pow_le_pow_right (by decide) hs)
  intro e
  apply (FM.ops_bound _ _).trans
  unfold maxOps
  have h := hr e
  gcongr
  omega

variable (hd : ∀ i, G.degree i ≤ D) (hq : D < q)

theorem raw_dimensions (hD : 0 < D) (hk : k ≤ K) (b : ℕ) (R : Exec.Raw n q) :
    Dimensions (program G hd hq k) K k b R :=
  dim_of_local _ _ _ _ R (sphere_bound hd hD hk R.r) (Exec.region_bound hd hD hk R.r)

/-- A bound on the full measured work of a call on any raw query.
The proof uses the size of the actual key table and is independent of
the semantic query type. -/
theorem raw_work (hD : 0 < D) (hk : k ≤ K) (b d : ℕ) (R : Exec.Raw n q) :
    (run (program G hd hq k) k b d R).2 ≤
      cap D q K * block n b * (arity D q K+1)^d := by
  let A := program G hd hq k
  let W := cap D q K * block n b
  let M := arity D q K
  have small : 32*(1+q+A.D+k)*block n b ≤ W :=
    Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)) cap_ge)
  have hW (e : ℕ) : W ≤ W*(M+1)^e := Nat.le_mul_of_pos_right _ (by positivity)
  induction d generalizing R with
  | zero =>
    rw [run]
    split <;> exact small.trans (hW 0)
  | succ d ih =>
    rw [run]
    split
    · apply (solve_bound hd hq hD hk b R _).trans
      let F := shellInput A R
      let f := fun u => run A k b d (sub A R u)
      rw [subcost_eq]
      have hb := sum_le_card_nsmul (keys F).toFinset (fun u => (f u).2) (W*(M+1)^d)
        (fun u _ => ih (sub A R u))
      rw [smul_eq_mul] at hb
      have hcard : (keys F).toFinset.card ≤ M :=
        (card_le_univ _).trans (table_size (sphere_bound hd hD hk _) (A.hs.trans_le A.hq))
      apply (Nat.add_le_add (hW d) (hb.trans (Nat.mul_le_mul_right _ hcard))).trans
      change _ ≤ W*(M+1)^(d+1)
      exact le_of_eq (by ring)
    exact small.trans (hW _)


variable {δ : ℚ} (hδ : 0 < δ)

/-- All arithmetic and enumeration certificates for one execution.
The width of unreduced operations also covers the depth comparisons. -/
structure Audit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q) (hδ : 0 < δ) (K : ℕ) : Prop where
  input : FM.Bits (precision n D q K hδ) δ
  integers : ∀ x y : ℚ, let b := precision n D q K hδ
    FM.Bits (3*b+2) x → FM.Bits (3*b+2) y → FM.Scratch (2*(3*b+2)+1) x y
  depth : ∀ e ≤ depthRat n D q hδ, let b := precision n D q K hδ
    FM.Bits (3*b+2) (4*n*factorRat D q) ∧ FM.Bits (2*b) (2^e*δ)
  trials : let b := precision n D q K hδ
    ∀ k ≤ (execute G hd hq hδ b).2.1,
      (let z := attempt G hd hq hδ b k
       FM.Bits b z.1.2 ∧ FM.Bits (2*b+1) ((1+δ)*z.1.1)) ∧
      (∀ R : Exec.Raw n q, Dimensions (program G hd hq k) K k b R) ∧
      ∀ d ≤ depthRat n D q hδ, ∀ R : Exec.Raw n q,
        RawWidth (program G hd hq k) k b d R ∧
        (run (program G hd hq k) k b d R).2 ≤
          cap D q K * block n b * (arity D q K+1)^d

theorem audit (hδ' : δ ≤ 1) (hD : 0 < D) (hj : Exec.index G hd hq hδ hδ' ≤ K) :
    Audit G hd hq hδ K := by
  refine ⟨(input_bits δ).mono (precision_base hδ n D q K).1,
    fun _ _ hx hy => hx.scratch hy,fun e he => depth_comparison_bits hd hq hδ K he,?_⟩
  intro b k hk
  rw [(execute_eq G hd hq hδ hδ' b).2.1] at hk
  have h := hk.trans hj
  exact ⟨comparison_bits hd hq hD h hδ,raw_dimensions hd hq hD h b,
    fun d he R => ⟨raw_width hd hq hδ hD h he R,raw_work hd hq hD h b d R⟩⟩

noncomputable section

/-- Polynomial counting with one set of constants for the output,
the measured execution, and every intermediate tableau. -/
def Audited (D q : ℕ) : Prop :=
  ∃ (hq : D < q) (K a p : ℕ),
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hd : ∀ i, G.degree i ≤ D) (δ : ℚ) (hδ : 0 < δ) (_hδ' : δ < 1),
      let Z := (solutions G (full n q)).card
      let X := size n δ (inputBits δ)
      let b := precision n D q K hδ
      let Y := execute G hd hq hδ b
      Y.2.1 ≤ K ∧
      (Z : ℚ) ≤ Y.1 ∧ Y.1 ≤ (1+δ)*Z ∧
      Y.1 = (execute G hd hq hδ 0).1 ∧
      FM.Bits b Y.1 ∧ b ≤ bitCoeff D q K * X^bitExp D q K ∧
      Y.2.2 ≤ a*X^p ∧ Audit G hd hq hδ K

theorem audited_of_polynomial (hD : 0 < D) (h : PolynomialCounting D q) : Audited D q := by
  obtain ⟨hQ,K,a,p,H⟩ := h
  refine ⟨hQ,K,a,p,?_⟩
  intro n G inst hd δ hd₁ hd₂
  obtain ⟨hj,h₁,h₂,h₃,h₄,h₅,h₆⟩ := H G hd δ hd₁ hd₂
  refine ⟨hj,h₁,h₂,h₃,h₄,h₅,h₆,audit hd hQ hd₁ hd₂.le hD ?_⟩
  rw [← (execute_eq G hd hQ hd₁ hd₂.le (precision n D q K hd₁)).2.1]
  exact hj

theorem audited_of_radius (hD : 0 < D) (hq : D < q) (hk : Radius D q K) : Audited D q :=
  audited_of_polynomial hD (polynomial_of_radius hD hq hk)

theorem audited_of_responses {D₀ : ℕ} (h : Responses D₀) :
    ∃ D₁, ∀ D ≥ D₁, ∀ q, 36 * D ≤ 25 * q → Audited D q := by
  obtain ⟨D₁,h₁⟩ := polynomial_of_responses h
  refine ⟨D₁+1,?_⟩
  intro D hD q hq
  exact audited_of_polynomial (by omega) (h₁ D (by omega) q hq)

end
end CountingColoring.Memo
