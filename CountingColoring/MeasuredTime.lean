module

public import CountingColoring.Measured

/-!
# Polynomial work from a bounded successful radius

All costs refer to the graph-scan and rational arithmetic blocks of
Memo.block with an explicit accounting precision. The precision bounds
the rational output of the search and the bit growth in each sphere
program. The estimate is independent of the accounting parameter.
-/

@[expose] public section
namespace CountingColoring.Memo
open Finset Complexity Adaptive

variable {n D q K k d b : ℕ} {δ : ℚ}

theorem setup_le (hd : d ≤ b) : setup n q d b ≤ cap D q K * block n b := by
  have ha : 16*(q+1) ≤ cap D q K :=
    (show 16*(q+1) ≤ 32*(1+q+D+K) by omega).trans cap_ge
  unfold setup block
  calc
    _ ≤ cap D q K * (n+1)^4 * (b+1) * (b+1)^3 := by gcongr
    _ = _ := by ring

theorem charge_le (hn : n+1 ≤ b) :
    cap D q K * block n b ≤ (16*cap D q K) * b^8 := by
  have hb : b+1 ≤ 2*b := by omega
  unfold block
  calc
    _ ≤ cap D q K * (b^4 * (2*b)^4) := by gcongr
    _ = _ := by ring

theorem depth_le_width {ε : ℝ} (D q K n d b : ℕ) :
    d ≤ width D q K n d ε b := by
  have hg : 2 ≤ growth D q K := by
    unfold growth
    have := Nat.one_le_pow (q^sphereSize D K) 5 (by decide)
    omega
  have hp : 0 < Program.initial n q D := by unfold Program.initial; omega
  exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hg d).trans
    ((Nat.le_mul_of_pos_right _ hp).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (le_max_right _ _))))

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)

theorem execution_work (hD : 0 < D) (hj : Exec.index G hd hq hδ hδ' ≤ K)
    (hb : depthRat n D q hδ ≤ b) :
    (execute G hd hq hδ b).2.2 ≤
      work (charges G q (cap D q K * block n b)) (Greedy.witness_valid G hd hq)
        (depthRat n D q hδ) (Exec.index G hd hq hδ hδ') := by
  rw [(execute_eq G hd hq hδ hδ' b).2.2,work]
  apply Nat.add_le_add (setup_le hb)
  apply sum_le_sum
  intro k hk
  have hk' : k ≤ K := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hj
  rw [(trial_eq G hd hq hδ b k).2]
  have hmin : 16 ≤ cap D q K :=
    (show 16 ≤ 32*(1+q+D+K) by omega).trans cap_ge
  apply Nat.add_le_add (Nat.mul_le_mul_right _ hmin)
  apply sum_le_sum
  intro i _
  exact run_bound hd hq hD hk' _ _ _ _ ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

noncomputable section

def precision (n D q K : ℕ) (hδ : 0 < δ) :=
  width D q K n (depth n D q (Rat.cast_pos.mpr hδ)) δ (inputBits δ)

def coefficient (D q K : ℕ) := costCoeff D q K (16*cap D q K) 8
def exponent (D q K : ℕ) := costExp D q K 8

theorem execution_poly (hD : 0 < D) (hj : Exec.index G hd hq hδ hδ' ≤ K) :
    (execute G hd hq hδ (precision n D q K hδ)).2.2 ≤
      coefficient D q K * size n δ (inputBits δ) ^ exponent D q K := by
  let b := precision n D q K hδ
  have hn : n+1 ≤ b := by
    apply le_trans _ (le_max_left _ _)
    unfold size
    omega
  have hb : depthRat n D q hδ ≤ b := by
    rw [depthRat_eq]
    exact depth_le_width _ _ _ _ _ _
  have hw := execution_work G hd hq hδ hδ' hD hj hb
  rw [depthRat_eq] at hw
  apply hw.trans
  apply polynomial_work hd hD hq (Greedy.witness_valid G hd hq) (Rat.cast_pos.mpr hδ)
    (a := 16 * cap D q K) (p := 8) (b := inputBits δ) hj
  have hc := charge_le (D := D) (q := q) (K := K) hn
  exact ⟨hc,fun _ _ => hc,fun _ _ _ _ _ => hc⟩

/-- The executable uses a rational input, computes a greedy witness, and
returns a rational value. The index, output bits, and work of its cached
evaluation are bounded uniformly over graphs and requested tolerances. -/
def PolynomialCounting (D q : ℕ) : Prop :=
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
      Y.2.2 ≤ a*X^p

theorem polynomial_of_radius (hD : 0 < D) (hq : D < q)
    (hk : Radius D q K) : PolynomialCounting D q := by
  refine ⟨hq,K,coefficient D q K,exponent D q K,?_⟩
  intro n G inst hd δ hδ hδ'
  let h := Greedy.witness_valid G hd hq
  let b := precision n D q K hδ
  have hr := hk G hd hq h (Rat.cast_pos.mpr hδ) (cast_le_one hδ'.le)
  have hj : Exec.index G hd hq hδ hδ'.le ≤ K := by
    rw [Exec.index_eq,searchIndex_eq]
    exact hr
  have hh := execute_eq G hd hq hδ hδ'.le b
  have hz := execute_correct G hd hq hδ hδ'.le b
  have bits : FM.Bits b (execute G hd hq hδ b).1 := by
    rw [hh.1,Exec.estimate_eq,answer_eq]
    exact rational_width hd hD hq h _ _ hr _
  exact ⟨hh.2.1.trans_le hj,hz.1,hz.2,
    hh.1.trans (execute_eq G hd hq hδ hδ'.le 0).1.symm,bits,
    width_bound n K _ hq _,execution_poly G hd hq hδ hδ'.le hD hj⟩

/-- The remaining analytic premise has precisely the list-response
quantifiers in the manuscript. No local work or cost premise is needed
for this weighted arithmetic model. -/
theorem polynomial_of_responses {D₀ : ℕ} (h : Responses D₀) :
    ∃ D₁, ∀ D ≥ D₁, ∀ q, 36 * D ≤ 25 * q → PolynomialCounting D q := by
  refine ⟨max D₀ 2,?_⟩
  intro D hD q hq
  obtain ⟨K,hK⟩ := radius_of_responses h hD hq
  exact polynomial_of_radius (by omega) (by omega) hK

end
end CountingColoring.Memo
