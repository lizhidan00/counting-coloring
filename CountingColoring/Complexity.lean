module

public import CountingColoring.TransportLists
public import CountingColoring.RationalBits

/-!
# Cost of the adaptive sphere recursion

The cost model evaluates an entire table of child intervals once per
node. Each LP row can then look up an entry of the table, including a
repeated occurrence of a prefix. We count even the unreachable cells.
Local costs for initial setup, radius tests and individual calls are
separate parameters. Their required bounds are stated explicitly.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Complexity
open Finset Adaptive Transport Classical
variable {n q D : ℕ} {ε : ℝ}

/-- A degree bound in the range relevant to the response theorem. -/
def enlarged (D q : ℕ) := max D ((q+1)/2)

theorem enlarged_spec (hD : 2 ≤ D) (h : 36*D ≤ 25*q) :
    D ≤ enlarged D q ∧ 36*enlarged D q ≤ 25*q ∧ q ≤ 2*enlarged D q ∧ enlarged D q < q := by
  unfold enlarged
  omega

/-- Uniform response in the range q ≤ 2D. Slack here is q-D, which
is at least 11D/25 throughout this range. -/
def Responses (D₀ : ℕ) : Prop :=
  ∀ D ≥ D₀, ∀ q : ℕ, 36*D ≤ 25*q → q ≤ 2*D → ∃ C : ℝ, 0 < C ∧ ListBound D q C

def Radius (D q K : ℕ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q) {σ : Coloring n q}
    (legal : σ ∈ solutions G (full n q)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1),
    first G hd hq legal hε hε' ≤ K

theorem radius_of_responses {D₀ : ℕ} (h : Responses D₀) (hD : max D₀ 2 ≤ D)
    (hq : 36*D ≤ 25*q) : ∃ K : ℕ, Radius D q K := by
  obtain ⟨he,hl,hu,hs⟩ := enlarged_spec (by omega : 2 ≤ D) hq
  obtain ⟨C,hC,hb⟩ := h (enlarged D q) (by omega) q hl hu
  obtain ⟨k,hk⟩ := uniform_of_pair (by omega : 0 < D) (by omega : D < q)
    (by positivity : 0 < 2*C)
  refine ⟨k,?_⟩
  intro n G inst hd hq' σ legal ε hε hε'
  exact hk G hd legal hε hε' (pair_of_list (fun i => (hd i).trans he) hs hb)

/-- The first-passing depth overshoots its target by less than a factor
of two unless the depth is zero. -/
theorem depth_bound (n : ℕ) (hq : D < q) (hε : 0 < ε) :
    (2:ℝ) ^ depth n D q hε ≤ 1 + 8*n*factor D q*(1/ε) := by
  have hf := factor_pos hq
  cases heq : depth n D q hε with
  | zero => rw [pow_zero]; exact le_add_of_nonneg_right (by positivity)
  | succ k =>
    have hk := Nat.find_min (depth_exists n D q hε)
      (show k < depth n D q hε by omega)
    change ¬ 4 * n * factor D q ≤ 2^k * ε at hk
    rw [pow_succ, ← mul_div_assoc, mul_one]
    have h : (2:ℝ)^k * 2 ≤ 8*n*factor D q/ε := (le_div_iff₀ hε).mpr (by linarith)
    linarith

theorem power_depth (n K : ℕ) (hq : D < q) (hε : 0 < ε) :
    (K : ℝ)^depth n D q hε ≤ (1+8*n*factor D q*(1/ε))^K := by
  have h : (K:ℝ) ≤ 2^K := by exact_mod_cast (Nat.lt_two_pow_self (n:=K)).le
  apply (pow_le_pow_left₀ (by positivity) h _).trans
  rw [← pow_mul, mul_comm K, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (depth_bound n hq hε) _

/-- Input parameter. The argument b is the bit length of ε. -/
def size (n : ℕ) (ε : ℝ) (b : ℕ) := n + ⌈1/ε⌉₊ + b + 2
def coeff (D q : ℕ) := 1 + 8 * ⌈factor D q⌉₊

theorem power_nat (n K b : ℕ) (hq : D < q) (hε : 0 < ε) :
    K^depth n D q hε ≤ (coeff D q)^K * (size n ε b)^(2*K) := by
  rw [pow_mul, ← mul_pow]
  have hf := factor_pos hq
  have h₁ : (1:ℝ) ≤ size n ε b := by exact_mod_cast (show 1 ≤ size n ε b by unfold size; omega)
  have hn : (n:ℝ) ≤ size n ε b := by exact_mod_cast (show n ≤ size n ε b by unfold size; omega)
  have hm : (1:ℝ)/ε ≤ size n ε b := (Nat.le_ceil _).trans (by
    exact_mod_cast (show ⌈1/ε⌉₊ ≤ size n ε b by unfold size; omega))
  have hs : 1 + 8 * n * factor D q * (1/ε) ≤ (coeff D q : ℝ) * (size n ε b)^2 := by
    unfold coeff
    push_cast
    rw [add_mul, one_mul, mul_right_comm 8 (n:ℝ), mul_assoc]
    exact add_le_add (one_le_pow₀ h₁)
      (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
        (by rw [sq]; exact mul_le_mul hn hm (by positivity) (by positivity)) (by positivity)
        (by positivity))
  have ht := (power_depth n K hq hε).trans (pow_le_pow_left₀ (by positivity) hs K)
  exact_mod_cast ht

def sphereSize (D K : ℕ) := D^(K+2)
def growth (D q K : ℕ) := 6*5^(q^sphereSize D K)

/-- A bit envelope for the recursive outputs, the final products and
the original input. -/
def width (D q K n d : ℕ) (ε : ℝ) (b : ℕ) :=
  max (size n ε b) ((n+1) * (growth D q K ^ d * Program.initial n q D))

def bitCoeff (D q K : ℕ) := 1 + (coeff D q)^growth D q K * Program.initial 1 q D
def bitExp (D q K : ℕ) := 2 * growth D q K + 2

theorem initial_bound (n q D : ℕ) (ε : ℝ) (b : ℕ) :
    Program.initial n q D ≤ Program.initial 1 q D * size n ε b := by
  have h₁ : 0 < size n ε b := by unfold size; omega
  have hn : n ≤ size n ε b := by unfold size; omega
  have hc : 2*n*q ≤ 2*1*q * size n ε b := by
    calc
      _ ≤ 2 * (size n ε b) * q := by gcongr
      _ = _ := by ring
  unfold Program.initial
  rw [add_mul,add_mul,add_mul]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ h₁) hc)
      (Nat.le_mul_of_pos_right _ h₁)) (Nat.le_mul_of_pos_right _ h₁)

theorem width_bound (n K b : ℕ) (hq : D < q) (hε : 0 < ε) :
    width D q K n (depth n D q hε) ε b ≤
      bitCoeff D q K * (size n ε b)^bitExp D q K := by
  let X := size n ε b
  have hn : n+1 ≤ X := by unfold X size; omega
  have hX : 0 < X := by omega
  unfold width bitCoeff bitExp
  apply max_le
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    simpa only [pow_one] using Nat.pow_le_pow_right hX
      (show 1 ≤ 2 * growth D q K + 2 by omega)
  apply (Nat.mul_le_mul hn (Nat.mul_le_mul (power_nat n (growth D q K) b hq hε)
    (initial_bound n q D ε b))).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ 1))
  unfold X
  rw [pow_add]
  exact le_of_eq (by ring)

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {K k : ℕ} {σ : Coloring n q}

theorem sphere_bound (hd : ∀ i, G.degree i ≤ D) (hD : 0 < D) (hk : k ≤ K) (i : Fin n) :
    (Balls.shell G (k+2) i).card ≤ sphereSize D K :=
  (Balls.size G hd _ _).trans (Nat.pow_le_pow_right hD (Nat.add_le_add_right hk 2))

theorem rational_width (hd : ∀ i, G.degree i ≤ D) (hD : 0 < D) (hq : D < q)
    (legal : σ ∈ solutions G (full n q)) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hk : first G hd hq legal hε hε' ≤ K) (b : ℕ) :
    FM.Bits (width D q K n (depth n D q hε) ε b)
      (rational_estimate G hd hq legal hε hε') := by
  apply FM.Bits.mono ((program G hd hq _).ratUpper_bits (sphere_bound hd hD hk) legal _)
  exact (Nat.mul_le_mul_right _ (Nat.le_succ n)).trans (le_max_right _ _)

/-- Each table index determines one child interval. -/
abbrev Index (S : Finset (Fin n)) (q : ℕ) :=
  Finset (S → Fin q) × Finset S × S × Fin q

def arity (D q K : ℕ) :=
  let m := sphereSize D K
  2^(q^m) * (2^m * (m*q))

theorem table_size {S : Finset (Fin n)} (hs : S.card ≤ sphereSize D K) (hp : 0 < q) :
    Fintype.card (Index S q) ≤ arity D q K := by
  simp only [Index,Fintype.card_prod,Fintype.card_finset,Fintype.card_coe,
    Fintype.card_fun,Fintype.card_fin,arity]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right hp hs))
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hs) (Nat.mul_le_mul_right q hs))

def child (Q : Query G (full n q)) (S : Finset (Fin n)) (u : Index S q) :=
  Q.next S u.1 u.2.1 u.2.2.1 u.2.2.2

/-- Nonrecursive costs. Setup includes finding a legal witness. The
per-radius costs include products and the comparison of rational bounds.
A local charge covers all work at that node except its child calls. -/
structure Charges (G : SimpleGraph (Fin n)) (q : ℕ) where
  setup : ℕ
  test : ℕ → ℕ
  node : ℕ → ℕ → Query G (full n q) → ℕ

def Charges.bounded (w : Charges G q) (K d W : ℕ) : Prop :=
  w.setup ≤ W ∧ (∀ k ≤ K, w.test k ≤ W) ∧
    ∀ k ≤ K, ∀ e ≤ d, ∀ Q, w.node k e Q ≤ W

/-- Cost of a complete call with tabulation of all possible arguments of
the two bound functions in Program.ratData. This also charges unused
entries, and allows inactive queries to stop immediately. -/
def tree (w : Charges G q) (k : ℕ) : ℕ → Query G (full n q) → ℕ
  | 0,Q => w.node k 0 Q
  | d+1,Q => w.node k (d+1) Q + if Q.Active then
      let S := Balls.shell G (k+2) Q.r
      ∑ u : Index S q, tree w k d (child Q S u)
    else 0

/-- One attempted radius per index up to and including the first
passing index j. All n marginals at every attempt are charged. -/
def work (w : Charges G q) (legal : σ ∈ solutions G (full n q)) (d j : ℕ) :=
  w.setup + ∑ k ∈ range (j+1),
    (w.test k + ∑ i : Fin n, tree w k d (Program.ordered legal i))

theorem tree_bound (hd : ∀ i, G.degree i ≤ D) (hD : 0 < D) (hq : D < q)
    {W d : ℕ} {w : Charges G q} (hw : w.bounded K d W) (hk : k ≤ K)
    (e : ℕ) (he : e ≤ d) (Q : Query G (full n q)) :
    tree w k e Q ≤ W * (arity D q K+1)^e := by
  induction e generalizing Q with
  | zero => simpa only [tree,pow_zero,mul_one] using hw.2.2 _ hk _ he Q
  | succ e ih =>
    let S := Balls.shell G (k+2) Q.r
    let m := arity D q K
    have hsum : (∑ u : Index S q, tree w k e (child Q S u)) ≤ m * (W * (m+1)^e) := by
      have h := sum_le_card_nsmul (univ : Finset (Index S q))
        (fun u => tree w k e (child Q S u)) (W*(m+1)^e)
          (fun _ _ => ih (by omega) _)
      rw [smul_eq_mul,card_univ] at h
      exact h.trans (Nat.mul_le_mul_right _ (table_size (sphere_bound hd hD hk _) (by omega)))
    have hn : W ≤ W * (m+1)^e := Nat.le_mul_of_pos_right _ (by positivity)
    rw [tree]
    apply (Nat.add_le_add ((hw.2.2 _ hk _ he Q).trans hn)
      (show (if Q.Active then (∑ u : Index S q, tree w k e (child Q S u)) else 0) ≤
        m * (W*(m+1)^e) from by split; exact hsum; omega)).trans
    change _ ≤ W*(m+1)^(e+1)
    exact le_of_eq (by ring)

theorem work_bound (hd : ∀ i, G.degree i ≤ D) (hD : 0 < D) (hq : D < q)
    {W d j : ℕ} {w : Charges G q} (hw : w.bounded K d W)
    (legal : σ ∈ solutions G (full n q)) (hj : j ≤ K) :
    work w legal d j ≤ (K+2)*(n+1)*(W*(arity D q K+1)^d) := by
  let Z := W*(arity D q K+1)^d
  have hz : W ≤ Z := Nat.le_mul_of_pos_right _ (by positivity)
  have hk (k) (hk : k ∈ range (j+1)) :
      w.test k + ∑ i : Fin n, tree w k d (Program.ordered legal i) ≤ (n+1)*Z := by
    have hk' : k ≤ K := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hj
    have hsum := sum_le_card_nsmul univ (fun i : Fin n => tree w k d (Program.ordered legal i))
      Z (fun _ _ => tree_bound hd hD hq hw hk' d le_rfl _)
    rw [card_fin, smul_eq_mul] at hsum
    rw [Nat.succ_mul, Nat.add_comm (w.test k)]
    exact Nat.add_le_add hsum ((hw.2.1 _ hk').trans hz)
  have hs := sum_le_card_nsmul _ _ _ hk
  rw [card_range, smul_eq_mul] at hs
  have hu : w.setup ≤ (n+1)*Z := (hw.1.trans hz).trans (Nat.le_mul_of_pos_left _ (by omega))
  apply (Nat.add_le_add hu (hs.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hj 1)))).trans
  change _ ≤ (K+2)*(n+1)*Z
  exact le_of_eq (by ring)

/-- Polynomial overhead in the combined parameter X = n + ⌈1/ε⌉ + b + 2.
The cost of each operation outside its child calls is bounded by a times
the pth power of the bit envelope. -/
def costCoeff (D q K a p : ℕ) :=
  (K+2)*(a*bitCoeff D q K ^ p)*(coeff D q)^(arity D q K+1)
def costExp (D q K p : ℕ) :=
  1 + bitExp D q K * p + 2 * (arity D q K+1)

theorem polynomial_work (hd : ∀ i, G.degree i ≤ D) (hD : 0 < D) (hq : D < q)
    (legal : σ ∈ solutions G (full n q)) (hε : 0 < ε)
    {j a p b : ℕ} {w : Charges G q} (hj : j ≤ K)
    (hw : w.bounded K (depth n D q hε)
      (a * width D q K n (depth n D q hε) ε b ^ p)) :
    work w legal (depth n D q hε) j ≤ costCoeff D q K a p * size n ε b ^ costExp D q K p := by
  have hn : n+1 ≤ size n ε b := by unfold size; omega
  apply (work_bound hd hD hq hw legal hj).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn)
    (Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (width_bound n K b hq hε) p))
      (power_nat n (arity D q K+1) b hq hε))).trans
  unfold costCoeff costExp
  rw [pow_add (size n ε b), pow_add (size n ε b) 1, pow_mul _ (bitExp D q K),mul_pow]
  exact le_of_eq (by ring)

/-- Binary lengths of the numerator magnitude and positive denominator,
with two additional symbols for sign and separation. -/
def inputBits (ε : ℚ) := ε.num.natAbs.size + ε.den.size + 2

/-- Assign one unit to every node, ignoring setup and final tests. -/
def unitCharges (G : SimpleGraph (Fin n)) (q : ℕ) : Charges G q where
  setup := 0
  test _ := 0
  node _ _ _ := 1

theorem calls_bound (hd : ∀ i, G.degree i ≤ D) (hD : 0 < D) (hq : D < q)
    (legal : σ ∈ solutions G (full n q)) (hε : 0 < ε)
    {j : ℕ} (hj : j ≤ K) (b : ℕ) :
    work (unitCharges G q) legal (depth n D q hε) j ≤
      costCoeff D q K 1 0 * size n ε b ^ costExp D q K 0 :=
  polynomial_work hd hD hq legal hε hj (by simp [Charges.bounded,unitCharges])

/-- The quantitative guarantee at a fixed pair of parameters D,q and
a single successful index bound K. The last clause is a composition
theorem for local bit-work estimates. The preceding clauses bound
output length and recursive call count without any local charge
hypothesis. -/
def Guarantee (D q K : ℕ) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q) {σ : Coloring n q}
    (legal : σ ∈ solutions G (full n q)) (ε : ℚ)
    (hp : 0 < (ε : ℝ)) (hu : (ε : ℝ) ≤ 1),
    let b := inputBits ε
    let X := size n ε b
    let d := depth n D q hp
    let j := first G hd hq legal hp hu
    let Z := rational_estimate G hd hq legal hp hu
    j ≤ K ∧
    ((solutions G (full n q)).card : ℝ) ≤ (Z : ℝ) ∧
    (Z : ℝ) ≤ (1+(ε:ℝ)) * (solutions G (full n q)).card ∧
    FM.Bits (bitCoeff D q K * X^bitExp D q K) Z ∧
    work (unitCharges G q) legal d j ≤ costCoeff D q K 1 0 * X^costExp D q K 0 ∧
    ∀ (a p : ℕ) (w : Charges G q),
      w.bounded K d (a * width D q K n d ε b ^ p) →
      work w legal d j ≤ costCoeff D q K a p * X^costExp D q K p

theorem guarantee_of_radius (hD : 0 < D) (hk : Radius D q K) : Guarantee D q K := by
  intro n G inst hd hq σ legal ε hp hu
  have hj := hk G hd hq legal hp hu
  have hz := rational_correct G hd hq legal hp hu
  exact ⟨hj,hz.1,hz.2,(rational_width hd hD hq legal hp hu hj (inputBits ε)).mono
    (width_bound _ _ _ hq hp),
    calls_bound hd hD hq legal hp hj (inputBits ε),
    fun _ _ _ hw => polynomial_work hd hD hq legal hp hj hw⟩

/-- The threshold reduction, with D₀ before D and q, and the polynomial
parameters fixed before the graph, the witness and the input tolerance. -/
theorem from_responses {D₀ : ℕ} (h : Responses D₀) :
    ∃ D₁ : ℕ, ∀ D ≥ D₁, ∀ q : ℕ, 36*D ≤ 25*q → D < q ∧ ∃ K, Guarantee D q K := by
  refine ⟨max D₀ 2, ?_⟩
  intro D hD q hq
  obtain ⟨K,hK⟩ := radius_of_responses h hD hq
  exact ⟨by omega,K,guarantee_of_radius (by omega) hK⟩

end CountingColoring.Complexity
