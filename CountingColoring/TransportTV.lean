module

public import CountingColoring.Transport

/-!
# From distant tests to conditional influence

For each remaining coordinate use the sign of its marginal discrepancy
divided by two. Their sum realizes the total variation sum and is an
ambient unit test. A prefix of the actual sphere program corresponds
exactly to adding pins to a world.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Transport
open Finset Balls Separation
variable {n q D : ℕ} {G : SimpleGraph (Fin n)}
  {P : Finset (Fin n)} {σ τ : Coloring n q} {r : Fin n}

theorem world_pin {a : Fin q} (ha : (pinned (world G P σ) r a).Nonempty) :
    pinned (world G P σ) r a = world G (insert r P) (Function.update σ r a) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨hx,hxr⟩ := mem_filter.mp hx
  have heq : world G (insert r P) (Function.update σ r a) = world G (insert r P) x := by
    apply world_congr
    intro i hi
    by_cases hir : i = r
    · subst i; rw [Function.update_self, hxr]
    exact (Function.update_of_ne hir _ _).trans ((mem_world.mp hx).1 i
      ((mem_insert.mp hi).resolve_left hir)).symm
  rw [heq, ← union_singleton, world_fiber _ hx]
  ext y
  rw [pinned, mem_filter, mem_filter, ← hxr]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h; funext i
    obtain ⟨i,hi⟩ := i
    obtain rfl := mem_singleton.mp hi
    exact h
  exact fun h => congrFun h ⟨_,mem_singleton_self _⟩

theorem pin_average (T : Finset (Coloring n q)) (r : Fin n) (f : Coloring n q → ℝ) :
    avg T (fun x => avg (pinned T r (x r)) f) = avg T f :=
  tower T (fun x => x r) f _ (fun _ _ => rfl)

theorem avg_le {Ω : Type*} {T : Finset Ω} (ht : T.Nonempty) {f : Ω → ℝ} {b : ℝ}
    (h : ∀ x ∈ T, f x ≤ b) : avg T f ≤ b := by
  rw [avg, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ht)), mul_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul T f b h

variable [DecidableRel G.Adj]

/-- Average the second root color under its actual law. -/
theorem pinned_decay {C : ℝ} (hc : 0 < C) (h : PairBound G q C)
    {l : ℕ} (hl : 2*C ≤ l) {R : ℕ} (hr : 1 ≤ R)
    {a : Fin q} (ha : (pinned (world G P σ) r a).Nonempty)
    (f : Coloring n q → ℝ) (ht : UnitTest f) (hf : Far G R r f) :
    avg (pinned (world G P σ) r a) f - avg (world G P σ) f ≤ C / 2 ^ ((R-1)/l) := by
  let T := world G P σ
  let b := avg (pinned T r a) f
  have hT : T.Nonempty := ha.mono (filter_subset _ _)
  have h' : avg T (fun x => b - avg (pinned T r (x r)) f) ≤ C / 2 ^ ((R-1)/l) := by
    apply avg_le hT
    intro x hx
    have hpin : (pinned (world G P σ) r (x r)).Nonempty := ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩
    unfold b T
    rw [world_pin ha, world_pin hpin]
    apply (le_abs_self _).trans
    exact decay hc h hl R hr _ r (mem_insert_self _ _) _ _
      (by intro j hj; rw [Function.update_of_ne hj,Function.update_of_ne hj]) f ht hf
  rw [avg, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr hT).ne')] at h'
  change b - avg T (fun x => avg (pinned T r (x r)) f) ≤ _ at h'
  rw [pin_average] at h'
  exact h'

def massAt (T : Finset (Coloring n q)) (i : Fin n) (c : Fin q) :=
  ((pinned T i c).card : ℝ) / T.card

def signedHalf (x : ℝ) : ℝ := if 0 ≤ x then 1/2 else -1/2

theorem signedHalf_mul (x : ℝ) : x * signedHalf x = |x| / 2 := by
  unfold signedHalf
  split
  · rename_i h
    rw [abs_of_nonneg h]; ring
  rename_i h
  rw [abs_of_neg (not_le.mp h)]; ring

theorem signedHalf_diff (x y : ℝ) : |signedHalf x - signedHalf y| ≤ 1 := by
  unfold signedHalf
  split_ifs <;> norm_num

variable {S : Finset (Fin n)} (J : Finset S)
    (A B : Finset (Coloring n q))

def witness (x : Coloring n q) :=
  ∑ i ∈ J, signedHalf (massAt A i (x i) - massAt B i (x i))

theorem witness_unit : UnitTest (witness J A B) := by
  intro i x y hi
  unfold witness
  rw [← sum_sub_distrib]
  by_cases h : ∃ j ∈ J, j.val = i
  · obtain ⟨j,hj,rfl⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · exact signedHalf_diff _ _
    intro k _ hk
    rw [hi k (fun he => hk (Subtype.ext he)), sub_self]
  rw [sum_eq_zero]
  · norm_num
  intro j hj
  rw [hi j (fun he => h ⟨j,hj,he⟩),sub_self]

theorem witness_far {R : ℕ} (J : Finset ↥(shell G R r)) :
    Far G R r (witness J A B) := by
  intro i hi x y hd
  refine sum_congr rfl fun j _ => ?_
  rw [hd j (by rintro rfl; exact fresh G _ _ _ j.property hi)]

theorem avg_observable (T : Finset (Coloring n q)) (i : Fin n) (g : Fin q → ℝ) :
    avg T (fun x => g (x i)) = ∑ c, massAt T i c * g c := by
  unfold avg
  rw [← sum_fiberwise T (fun x => x i) _,sum_div]
  refine sum_congr rfl fun c _ => ?_
  have h : ∀ x ∈ pinned T i c, g (x i) = g c := fun x hx => congrArg g (mem_filter.mp hx).2
  change (∑ x ∈ pinned T i c, g (x i)) / T.card = _
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, massAt, div_mul_eq_mul_div]

theorem avg_witness (T : Finset (Coloring n q)) :
    avg T (witness J A B) =
      ∑ i ∈ J, ∑ c, massAt T i c * signedHalf (massAt A i c - massAt B i c) := by
  unfold avg witness
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun i _ => avg_observable T i
    (fun c => signedHalf (massAt A i c - massAt B i c))

theorem witness_diff :
    avg A (witness J A B) - avg B (witness J A B) =
      ∑ i ∈ J, (∑ c, |massAt A i c - massAt B i c|) / 2 := by
  rw [avg_witness, avg_witness, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun c _ => by rw [← sub_mul, signedHalf_mul]

/-- All remaining coordinates on a sphere at once. -/
theorem shell_decay {C : ℝ} (hc : 0 < C) (h : PairBound G q C)
    {l : ℕ} (hl : 2*C ≤ l) {R : ℕ} (hr : 1 ≤ R)
    {a : Fin q} (ha : (pinned (world G P σ) r a).Nonempty) (J : Finset ↥(shell G R r)) :
    ∑ i ∈ J, (∑ c, |massAt (pinned (world G P σ) r a) i c - massAt (world G P σ) i c|) / 2
      ≤ C / 2 ^ ((R-1)/l) := by
  rw [← witness_diff]
  exact pinned_decay hc h hl hr ha _ (witness_unit _ _ _) (witness_far _ _ _)

theorem swap_pins (T : Finset (Coloring n q)) (r i : Fin n) (a c : Fin q) :
    pinned (pinned T i c) r a = pinned (pinned T r a) i c := by
  simp only [pinned,filter_filter,and_comm]

/-- The exact conditional influence hypothesis in the sphere program. -/
theorem tv_of_pair {C : ℝ} (hc : 0 < C) (h : PairBound G q C)
    {l : ℕ} (hl : 2*C ≤ l) {R : ℕ} (hr : 2 ≤ R)
    (hq : ∀ i, G.degree i < q)
    (Q : Query G (Adaptive.full n q)) (hQ : Q.Active) :
    TVBound G Q.lists (shell G R Q.r) Q.r Q.a (C / 2 ^ ((R-1)/l)) := by
  intro T J hp ht
  let S := shell G R Q.r
  let W := selected G Q.lists S T
  have ha : (pinned W Q.r Q.a).Nonempty := by
    obtain ⟨ξ,hξ⟩ := ht
    have hpos := rooted_pos_of_pins G (Adaptive.full n q) (core G R Q.r) S Q.lists
      Q.pins Q.σ (fun _ => rfl) (by simpa [Adaptive.full] using hq)
      hQ.2 (out G hr Q.r) (far G hr Q.r) ξ (prefix_subset G Q.lists S hp hξ)
    obtain ⟨_,hx⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    obtain ⟨x,hx,_⟩ := mem_image.mp hx
    obtain ⟨hf,he⟩ := mem_filter.mp hx
    obtain ⟨hs,he'⟩ := mem_filter.mp hf
    exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hs, he' ▸ hξ⟩, he⟩⟩
  obtain ⟨τ,hτ,htau⟩ := Pins.child G (Adaptive.full n q) Q.pins Q.σ S hp ht
  let P := Q.pins ∪ Pins.extra S J
  have eq : world G P τ = W := (world_restrict G P τ hτ).trans htau
  rw [← eq] at ha
  have hdec := shell_decay hc h hl (by omega : 1 ≤ R) ha J
  rw [eq] at hdec
  refine le_trans (le_of_eq ?_) hdec
  refine sum_congr rfl fun i _ => ?_
  congr 1
  exact sum_congr rfl fun c _ => by rw [swap_pins]; rfl

/-- A bounded single-pin comparison implies a uniform successful index. -/
theorem uniform_of_pair {C : ℝ} (hD : 0 < D) (hq : D < q) (hc : 0 < C) :
    ∃ k : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hd : ∀ i, G.degree i ≤ D) {σ : Coloring n q}
      (legal : σ ∈ solutions G (Adaptive.full n q)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1),
      PairBound G q C → Adaptive.first G hd hq legal hε hε' ≤ k := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2*C)
  obtain ⟨k,hk⟩ := Adaptive.uniform_index hD hq
    (show 0 < l by exact_mod_cast (show (0:ℝ) < l by linarith)) hc.le
  refine ⟨k,?_⟩
  intro n G inst hd σ legal ε hε hε' h
  apply hk G hd legal hε hε'
  intro Q hQ
  exact tv_of_pair hc h hl.le (R := k+2) (by omega)
    (fun i => (hd i).trans_lt hq) Q hQ

end CountingColoring.Transport
