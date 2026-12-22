module

public import CountingColoring.Memo

/-!
# A uniform bound on each charged local computation

The constants use only the degree bound, the palette and an upper
bound on the successful index. The arity estimate counts every possible
child key, even those skipped by the executable table.
-/

@[expose] public section
namespace CountingColoring.Memo
open Finset Complexity Adaptive
variable {n q D K k : ℕ}

def maxRows (m q : ℕ) :=
  4 + (1+m*q)^m * (m*(q*2))

def maxOps (v r : ℕ) :=
  20 * (v+1) * (v+3) * (r+1)^(2^v)

/-- A fixed coefficient, independent of the input graph order or precision. -/
def cap (D q K : ℕ) :=
  let m := sphereSize D K
  let v := q^m
  let p := (1+m*q)^m
  let r := maxRows m q
  units q D K m ((K+3)*m) v p r (maxOps v r)

theorem cap_ge : 32*(1+q+D+K) ≤ cap D q K := by
  unfold cap units
  dsimp only
  omega

theorem units_bound {m u v p r o : ℕ} (hq : 0 < q) (hk : k ≤ K)
    (hm : m ≤ sphereSize D K) (hu : u ≤ (K+3)*sphereSize D K)
    (hv : v ≤ q^sphereSize D K) (hp : p ≤ (1+m*q)^m) (hr : r ≤ maxRows m q)
    (ho : o ≤ maxOps v r) :
    units q D k m u v p r o ≤ cap D q K := by
  have hh : (1+m*q)^m ≤ (1+sphereSize D K*q)^sphereSize D K := by
    gcongr
    omega
  have hpre := hp.trans hh
  have hrow : r ≤ maxRows (sphereSize D K) q := by
    apply hr.trans
    unfold maxRows
    exact Nat.add_le_add_left (Nat.mul_le_mul hh (Nat.mul_le_mul_right _ hm)) _
  have hop : o ≤ maxOps (q^sphereSize D K) (maxRows (sphereSize D K) q) := by
    apply ho.trans
    unfold maxOps
    gcongr
    omega
  dsimp only [units,cap]
  gcongr

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q) (hD : 0 < D) (hk : k ≤ K)

include hD hk in
theorem solve_bound (b : ℕ) (R : Exec.Raw n q)
    (tbl : Table ((program G hd hq k).S R.r) q) :
    (solve (program G hd hq k) k b R tbl).2 ≤ cap D q K * block n b + subcost tbl := by
  let A := program G hd hq k
  let S := A.S R.r
  let M := withTable (shellInput A R) tbl
  let V := Exec.vars (A.hs.trans_le A.hq) S
  let I := Exec.order S
  let C := List.finRange q
  let L := M.rows I C
  have hq' : 0 < q := by omega
  have hm : S.card ≤ sphereSize D K := sphere_bound hd hD hk R.r
  have hv : V.length ≤ q^sphereSize D K := by
    rw [show V.length = q^S.card from Exec.vars_length S _]
    exact Nat.pow_le_pow_right hq' hm
  have hp : (M.prefixes I C M.sites.card).length ≤ (1+S.card*q)^S.card := by
    apply (M.prefix_count I C M.sites.card).trans
    have he : M.sites.card = S.card := (card_univ.trans (Fintype.card_coe S))
    rw [he,show I.length = S.card from Exec.order_length S,
      show C.length = q from List.length_finRange]
  have hr : L.length ≤ maxRows S.card q := by
    apply (M.row_count I C).trans
    have he : M.sites.card = S.card := (card_univ.trans (Fintype.card_coe S))
    rw [he,show I.length = S.card from Exec.order_length S,
      show C.length = q from List.length_finRange]
    exact le_rfl
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (units_bound hq' hk hm
    (Exec.region_bound hd hD hk R.r) hv hp hr (FM.ops_bound V L))) _

/-- A uniform charge for comparison with the larger tree containing
all possible keys. -/
def charges (G : SimpleGraph (Fin n)) (q w : ℕ) : Charges G q where
  setup := w
  test _ := w
  node _ _ _ := w

include hD hk in
theorem run_bound (b d : ℕ) (R : Exec.Raw n q) (Q : Query G (full n q))
    (hm : Exec.Match R Q) :
    (run (program G hd hq k) k b d R).2 ≤
      tree (charges G q (cap D q K * block n b)) k d Q := by
  let A := program G hd hq k
  let w := charges G q (cap D q K * block n b)
  have small : 32*(1+q+A.D+k)*block n b ≤ cap D q K * block n b :=
    Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)) cap_ge)
  induction d generalizing Q R with
  | zero =>
    rw [run,tree]
    split <;> exact small
  | succ d ih =>
    obtain ⟨P,σ,r,a⟩ := R
    obtain ⟨hP,hr,ha,h⟩ := hm
    dsimp only at hP hr ha h
    subst P r a
    let R : Exec.Raw n q := ⟨Q.pins,σ,Q.r,Q.a⟩
    let F := shellInput A R
    let f := fun u => run A k b d (sub A R u)
    rw [run,tree]
    by_cases he : Q.Active
    · rw [ite_eq_left ((Exec.active_iff A Q h).mpr he),ite_eq_left he]
      apply (solve_bound hd hq hD hk b R (tabulate F f)).trans
      apply Nat.add_le_add le_rfl
      rw [subcost_eq]
      have heq : F.states = Separation.states G Q.lists (A.S Q.r) := by
        change Local.choices G (full n q) Q.pins σ (A.S Q.r) = _
        rw [Local.choices_eq _ _ _ _ _ A.site_slack, Exec.restrict_eq Q h]
      let t (u : Index (A.S Q.r) q) := tree w k d (Complexity.child Q _ u)
      apply le_trans _ (sum_le_sum_of_subset (f := t) (subset_univ (keys F).toFinset))
      apply sum_le_sum
      intro u hu
      have hp := (keys_iff F u).mp (List.mem_toFinset.mp hu)
      rw [heq] at hp
      exact ih _ _ (Exec.child_match (R := R) (Q := Q) ⟨rfl,rfl,rfl,h⟩ (A.S Q.r)
        hp u.2.2.1 u.2.2.2)
    rw [ite_eq_right (mt (Exec.active_iff A Q h).mp he),ite_eq_right he,add_zero]
    exact small

end CountingColoring.Memo
