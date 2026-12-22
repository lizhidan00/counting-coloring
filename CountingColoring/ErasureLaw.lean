module

public import CountingColoring.Erasure

/-!
# Exact finite change of variables for erasure

The product of inverse alternative counts is the hard-core weight,
including activities equal to zero. The resulting summation identity
allows arbitrary observables of both the original and erased coloring.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Erasure
open Finset Transport
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {T I : Sites n} {c : Fin q} {i j v : Fin n} {x τ : Coloring n q}

def occ (T : Sites n) (c : Fin q) (x : Coloring n q) := T.filter fun i => x i = c

def erased (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) (T : Sites n)
    (c : Fin q) (x : Coloring n q) : Finset (Coloring n q) :=
  Fintype.piFinset fun i => if i ∈ occ T c x then (fresh G L x i).erase c else {x i}

def observations (G : SimpleGraph (Fin n)) (L : Lists n q) (T : Sites n) (c : Fin q) :=
  (solutions G L).filter fun τ => occ T c τ = ∅

open Classical in
def admissible (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (T : Sites n) (c : Fin q) (τ : Coloring n q) : Finset (Sites n) :=
  univ.filter fun I => HC.indep G I ∧ ∀ i ∈ I, i ∈ T ∧ c ∈ fresh G L τ i

def restore (c : Fin q) (τ : Coloring n q) (I : Sites n) : Coloring n q :=
  fun i => if i ∈ I then c else τ i

theorem mem_admissible : I ∈ admissible G L T c τ ↔
    HC.indep G I ∧ ∀ i ∈ I, i ∈ T ∧ c ∈ fresh G L τ i := by
  classical
  simp [admissible]

theorem mem_fresh : c ∈ fresh G L x i ↔ c ∈ L i ∧ ∀ j, G.Adj i j → x j ≠ c := by
  simp [fresh,mem_image]

theorem own (hx : x ∈ solutions G L) (i : Fin n) : x i ∈ fresh G L x i := by
  obtain ⟨hl,hg⟩ := (mem_solutions _ _).mp hx
  exact mem_fresh.mpr ⟨hl i (mem_univ _),fun j hj => hg j (mem_univ _) i (mem_univ _) hj.symm⟩

theorem erased_alt (h : τ ∈ erased G L T c x) (hi : i ∈ occ T c x) :
    τ i ≠ c ∧ τ i ∈ fresh G L x i := by
  have ha := Fintype.mem_piFinset.mp h i
  rw [ite_eq_left hi] at ha
  exact mem_erase.mp ha

theorem erased_fixed (h : τ ∈ erased G L T c x) (hi : i ∉ occ T c x) : τ i = x i := by
  have ha := Fintype.mem_piFinset.mp h i
  rw [ite_eq_right hi] at ha
  exact mem_singleton.mp ha

theorem changed (h : τ ∈ erased G L T c x) (j : Fin n) (hj : τ j ≠ x j) :
    j ∈ T ∧ x j = c := mem_filter.mp (by_contra fun hn => hj (erased_fixed h hn))

omit [DecidableRel G.Adj] in
theorem independent (hx : x ∈ solutions G L) (T : Sites n) (c : Fin q) :
    HC.indep G (occ T c x) := by
  intro i hi j hj adj
  exact ((mem_solutions _ _).mp hx).2 _ (mem_univ _) _ (mem_univ _) adj
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem same_fresh (hx : x ∈ solutions G L) (h : τ ∈ erased G L T c x)
    (hi : i ∈ occ T c x) : fresh G L τ i = fresh G L x i := by
  unfold fresh
  rw [image_congr (s := G.neighborFinset i) (f := τ) (g := x) (fun j hj =>
    erased_fixed h (fun hh => independent hx T c _ hi _ hh ((G.mem_neighborFinset i j).mp hj)))]

theorem erase_forward (hx : x ∈ solutions G L) (h : τ ∈ erased G L T c x) :
    τ ∈ observations G L T c ∧ occ T c x ∈ admissible G L T c τ ∧
    restore c τ (occ T c x) = x := by
  have hn (i j : Fin n) (hij : G.Adj i j) (hi : i ∈ occ T c x) : τ i ≠ τ j :=
    ((mem_fresh.mp ((same_fresh hx h hi).symm ▸ (erased_alt h hi).2)).2 _ hij).symm
  refine ⟨mem_filter.mpr ⟨(mem_solutions _ _).mpr ⟨?_,?_⟩,?_⟩,
    mem_admissible.mpr ⟨independent hx _ _,?_⟩,?_⟩
  · intro i _
    by_cases hi : i ∈ occ T c x
    · exact (mem_fresh.mp (erased_alt h hi).2).1
    rw [erased_fixed h hi]
    exact (mem_fresh.mp (own hx _)).1
  · intro i _ j _ hij
    by_cases hi : i ∈ occ T c x
    · exact hn _ _ hij hi
    by_cases hj : j ∈ occ T c x
    · exact (hn _ _ hij.symm hj).symm
    rw [erased_fixed h hi,erased_fixed h hj]
    exact ((mem_solutions _ _).mp hx).2 i (mem_univ _) j (mem_univ _) hij
  · apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hit,hc⟩ := mem_filter.mp hi
    by_cases hix : i ∈ occ T c x
    · exact (erased_alt h hix).1 hc
    exact hix (mem_filter.mpr ⟨hit,(erased_fixed h hix).symm.trans hc⟩)
  · intro i hi
    obtain ⟨hit,hc⟩ := mem_filter.mp hi
    refine ⟨hit,?_⟩
    rw [same_fresh hx h hi,← hc]
    exact own hx _
  funext i
  unfold restore
  split
  · rename_i hi; exact (mem_filter.mp hi).2.symm
  exact erased_fixed h (by assumption)

theorem erase_reverse (ht : τ ∈ observations G L T c) (h : I ∈ admissible G L T c τ) :
    restore c τ I ∈ solutions G L ∧ τ ∈ erased G L T c (restore c τ I) ∧
    occ T c (restore c τ I) = I := by
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  obtain ⟨hind,hl⟩ := mem_admissible.mp h
  have htc (i : Fin n) (hi : i ∈ T) : τ i ≠ c :=
    fun he => (eq_empty_iff_forall_notMem.mp hc) i (mem_filter.mpr ⟨hi,he⟩)
  have he : occ T c (restore c τ I) = I := by
    ext i
    rw [occ,mem_filter]
    by_cases hi : i ∈ I
    · simp [restore,hi,(hl i hi).1]
    rw [restore,ite_eq_right hi]
    exact ⟨fun ha => (htc i ha.1 ha.2).elim,fun h => (hi h).elim⟩
  have hn (i j : Fin n) (hij : G.Adj i j) (hi : i ∈ I) : restore c τ I j = τ j :=
    ite_eq_right (fun hj => hind _ hi _ hj hij)
  have hh (i j : Fin n) (hij : G.Adj i j) (hi : i ∈ I) :
      restore c τ I i ≠ restore c τ I j := by
    rw [hn _ _ hij hi,restore,ite_eq_left hi]
    exact ((mem_fresh.mp (hl _ hi).2).2 _ hij).symm
  refine ⟨(mem_solutions _ _).mpr ⟨?_,?_⟩,?_,he⟩
  · intro i _
    unfold restore
    split
    · rename_i hi; exact (mem_fresh.mp (hl _ hi).2).1
    exact (mem_fresh.mp (own ht _)).1
  · intro i _ j _ hij
    by_cases hi : i ∈ I
    · exact hh _ _ hij hi
    by_cases hj : j ∈ I
    · exact (hh _ _ hij.symm hj).symm
    simp only [restore,hi,hj,↓reduceIte]
    exact ((mem_solutions _ _).mp ht).2 i (mem_univ _) j (mem_univ _) hij
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [he]
  split
  · rename_i hi
    have eq : fresh G L (restore c τ I) i = fresh G L τ i := by
      unfold fresh
      rw [image_congr (s := G.neighborFinset i) (f := restore c τ I) (g := τ)
        (fun j hj => hn _ _ ((G.mem_neighborFinset i j).mp hj) hi)]
    rw [eq]
    exact mem_erase.mpr ⟨htc _ (hl i hi).1,own ht i⟩
  rename_i hi
  simp [restore,hi]


theorem alternatives_card (hx : x ∈ solutions G L) (T : Sites n) (c : Fin q) :
    ((erased G L T c x).card : ℝ) = ∏ i ∈ occ T c x, (palette G L i x - 1) := by
  unfold erased
  rw [Fintype.card_piFinset,Nat.cast_prod]
  have he : occ T c x = univ.filter (fun i => i ∈ occ T c x) := by ext; simp
  conv_rhs => rw [he,prod_filter]
  apply prod_congr rfl
  intro i _
  split
  · rename_i hi
    have hm : c ∈ fresh G L x i := (mem_filter.mp hi).2 ▸ own hx i
    rw [card_erase_of_mem hm,Nat.cast_sub (card_pos.mpr ⟨_,hm⟩),Nat.cast_one]
    rfl
  simp

theorem alternatives_pos (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hx : x ∈ solutions G L) (T : Sites n) (c : Fin q) :
    0 < ((erased G L T c x).card : ℝ) := by
  rw [alternatives_card hx]
  exact prod_pos fun i _ => lt_of_lt_of_le (by positivity) (denom hD hq hs x i)

theorem weight (hx : x ∈ solutions G L) (h : τ ∈ erased G L T c x) :
    HC.wt G (activity G L T c τ) (occ T c x) = ((erased G L T c x).card : ℝ)⁻¹ := by
  obtain ⟨hind,hgood⟩ := mem_admissible.mp (erase_forward hx h).2.1
  rw [HC.wt,ite_eq_left hind,alternatives_card hx,← prod_inv_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [activity,ite_eq_left (hgood i hi),one_div,show palette G L i τ = palette G L i x from
    congrArg (fun s : Finset (Fin q) => (s.card : ℝ)) (same_fresh hx h hi)]

theorem zero_weight (h : I ∉ admissible G L T c τ) :
    HC.wt G (activity G L T c τ) I = 0 := by
  rw [mem_admissible] at h
  unfold HC.wt
  split
  · rename_i hi
    by_contra hn
    apply h
    refine ⟨hi,fun i hit => ?_⟩
    by_contra h'
    exact hn (prod_eq_zero hit (by rw [activity,ite_eq_right h']))
  rfl

/-- Exact disintegration of the counting measure. -/
theorem change_variables (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (T : Sites n) (c : Fin q) (F : Coloring n q → ℝ) :
    ∑ x ∈ solutions G L, F x =
      ∑ τ ∈ observations G L T c, ∑ I, HC.wt G (activity G L T c τ) I * F (restore c τ I) := by
  have he₁ (x) (hx : x ∈ solutions G L) : F x = ∑ _τ ∈ erased G L T c x,
      ((erased G L T c x).card : ℝ)⁻¹ * F x := by
    rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (alternatives_pos hD hq hs hx T c).ne',
      one_mul]
  have he₂ (τ : Coloring n q) : ∑ I, HC.wt G (activity G L T c τ) I * F (restore c τ I) =
      ∑ I ∈ admissible G L T c τ, HC.wt G (activity G L T c τ) I * F (restore c τ I) :=
    (sum_subset (subset_univ _) (fun I _ h => by rw [zero_weight h,zero_mul])).symm
  rw [sum_congr rfl he₁,sum_congr rfl (fun τ _ => he₂ τ),sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,occ T c z.1⟩) (fun z _ => ⟨restore c z.1 z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,τ⟩ h
    obtain ⟨hx,ht⟩ := mem_sigma.mp h
    obtain ⟨a,b,_⟩ := erase_forward hx ht
    exact mem_sigma.mpr ⟨a,b⟩
  · rintro ⟨τ,I⟩ h
    obtain ⟨ht,hi⟩ := mem_sigma.mp h
    obtain ⟨a,b,_⟩ := erase_reverse ht hi
    exact mem_sigma.mpr ⟨a,b⟩
  · rintro ⟨x,τ⟩ h
    obtain ⟨hx,ht⟩ := mem_sigma.mp h
    exact congrArg (fun y => Sigma.mk (β := fun _ => Coloring n q) y τ)
      (erase_forward hx ht).2.2
  · rintro ⟨τ,I⟩ h
    obtain ⟨ht,hi⟩ := mem_sigma.mp h
    exact congrArg (fun J => Sigma.mk (β := fun _ => Sites n) τ J)
      (erase_reverse ht hi).2.2
  rintro ⟨x,τ⟩ h
  obtain ⟨hx,ht⟩ := mem_sigma.mp h
  dsimp only
  rw [weight hx ht,(erase_forward hx ht).2.2]

end CountingColoring.Cavity.Erasure
