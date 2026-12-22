module

public import CountingColoring.RationalBits
public import CountingColoring.Executable
public import CountingColoring.Complexity

/-!
# Operation counts for the sphere tableau

We count a dense tableau. Each elimination pass scans the old rows and
all ordered pairs. Each emitted coefficient takes two products and one
subtraction, with two extra columns for the objective and the constant.
All row counts below apply to the actual rational elimination algorithm.
-/

@[expose] public section
namespace CountingColoring.FM

theorem length_flatMap_le {α β : Type} {f : α → List β} (l : List α) (b : ℕ)
    (h : ∀ a, (f a).length ≤ b) : (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add ih (h a)

variable {ι : Type}

/-- One pass retains at most all existing rows and adds at most one
row per ordered pair. The extra one covers an empty list. -/
theorem elimination_size (i : ι) (L : List (Row ι)) :
    (eliminate i L).length + 1 ≤ (L.length+1)^2 := by
  rw [eliminate,List.length_append]
  have f (p) := List.length_filter_le p L
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add (f _)
    ((length_flatMap_le _ L.length (fun _ => ?_)).trans
      (Nat.mul_le_mul_right L.length (f _)))) 1) ?_
  · rw [List.length_map]
    exact f _
  nlinarith

def ops : List ι → List (Row ι) → ℕ
  | [], L => 8*(L.length+1)
  | i::is, L => 20*(is.length+3)*(L.length+1)^2 + ops is (eliminate i L)

/-- Cost of all passes and the final scan for lower and upper endpoints. -/
theorem ops_bound (I : List ι) (L : List (Row ι)) :
    ops I L ≤ 20 * (I.length+1) * (I.length+3) * (L.length+1)^(2^I.length) := by
  induction I generalizing L with
  | nil => simp only [ops,List.length_nil,pow_zero,pow_one]; nlinarith
  | cons i is ih =>
    rw [ops,List.length_cons]
    have hp : 2 ≤ (2:ℕ)^(is.length+1) := Nat.le_pow (by omega)
    have h := ih (eliminate i L)
    have hr : ((eliminate i L).length + 1)^(2^is.length) ≤
        (L.length+1)^(2^(is.length+1)) := by
      rw [pow_succ',pow_mul]
      exact Nat.pow_le_pow_left (elimination_size i L) _
    have h' := h.trans (Nat.mul_le_mul_left _ hr)
    have h₁ := Nat.mul_le_mul_left (20*(is.length+3))
      (Nat.pow_le_pow_right (Nat.succ_pos L.length) hp)
    refine (Nat.add_le_add h₁ h').trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by nlinarith)

/-- The functional coefficient representation can read the four
parent coefficients again when a derived column is used. This recurrence
charges even full replay, without sharing any such projection. -/
def reads : ℕ → ℕ
  | 0 => 1
  | i+1 => 1 + 4*reads i

theorem reads_bound (i : ℕ) : reads i ≤ 5^i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [reads,pow_succ]
    have := Nat.one_le_pow i 5 (by decide)
    omega

theorem input_width {b : ℕ} (hb : 0 < b) (I : List ι) (L : List (Row ι))
    (h : ∀ r ∈ L, Small b r) (J : List ι) (hj : J.length ≤ I.length)
    (r : Row ι) (hr : r ∈ project J L) :
    Small (5^I.length*b) r :=
  (project_small hb h J r hr).mono
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj))

namespace Data
variable {Ω I C : Type} [DecidableEq I] [DecidableEq C]
    (A : Data Ω I C) (is : List I) (cs : List C)

/-- This bound includes duplicate prefixes resulting from distinct reveal orders. -/
theorem prefix_count (d : ℕ) :
    (A.prefixes is cs d).length ≤ (1 + is.length*cs.length)^d := by
  induction d with
  | zero => simp [prefixes]
  | succ d ih =>
    rw [prefixes,List.length_append,pow_succ,mul_add,mul_one]
    refine Nat.add_le_add ih ((length_flatMap_le _ _ ?_).trans
      (Nat.mul_le_mul_right (is.length*cs.length) ih))
    intro z
    refine (length_flatMap_le _ cs.length ?_).trans
      (Nat.mul_le_mul_right _ (List.length_filter_le _ is))
    intro i
    simp

variable [DecidableEq Ω]

theorem row_count :
    (A.rows is cs).length ≤
      4 + (1 + is.length*cs.length)^A.sites.card*(is.length*(cs.length*2)) := by
  rw [rows,List.length_append]
  refine Nat.add_le_add (by simp [baseRows]) ((length_flatMap_le _ _ ?_).trans
    (Nat.mul_le_mul_right _ (A.prefix_count is cs _)))
  intro z
  refine (length_flatMap_le _ _ ?_).trans
    (Nat.mul_le_mul_right _ (List.length_filter_le _ is))
  intro i
  exact length_flatMap_le _ _ (fun _ => le_rfl)

end Data
end CountingColoring.FM

namespace CountingColoring.Exec
open Finset Complexity

variable {n q D K k : ℕ} (S : Finset (Fin n))

theorem order_length : (order S).length = S.card := by
  rw [order,length_sort,card_univ,Fintype.card_coe]

theorem vars_length (hq : 0 < q) : (vars hq S).length = q^S.card := by
  rw [← List.toFinset_card_of_nodup (show (vars hq S).Nodup from List.nodup_dedup _),
    vars_all,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]

theorem functions_length {ι : Type} [DecidableEq ι] (hq : 0 < q) (is : List ι) :
    (functions hq is).length ≤ q^is.length := by
  induction is with
  | nil => simp [functions]
  | cons i is ih =>
    rw [functions,List.length_cons,pow_succ]
    refine (FM.length_flatMap_le _ q ?_).trans (Nat.mul_le_mul_right _ ih)
    intro j
    simp

section Balls
variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem interior_bound (hd : ∀ i, G.degree i ≤ D) (hD : 0 < D)
    {R : ℕ} (hr : R ≤ K+2) (r : Fin n) :
    (Balls.core G R r).card ≤ R * sphereSize D K := by
  induction R with
  | zero => change (∅ : Finset (Fin n)).card ≤ _; simp
  | succ R ih =>
    rw [Balls.core_succ,Nat.succ_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (ih (by omega))
      ((Balls.size G hd _ _).trans (Nat.pow_le_pow_right hD (by omega))))

theorem region_bound (hd : ∀ i, G.degree i ≤ D) (hD : 0 < D)
    (hk : k ≤ K) (r : Fin n) :
    (Balls.core G (k+2) r ∪ Balls.shell G (k+2) r).card ≤ (K+3)*sphereSize D K := by
  rw [show (K+3)*sphereSize D K = (K+2)*sphereSize D K + sphereSize D K by ring]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((interior_bound hd hD (Nat.add_le_add_right hk 2) r).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 2))) (sphere_bound hd hD hk r))

end Balls
end CountingColoring.Exec
