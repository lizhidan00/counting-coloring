module

public import CountingColoring.ErasureBound

/-! Two costs of changing colors during erasure: the number of original
occurrences and the consequent reduction of palettes. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Erasure
open Finset Transport Moments
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {T : Sites n} {i j : Fin n} {x τ : Coloring n q}

theorem palette_diff (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (h : ∀ j, τ j ≠ x j → j ∈ T ∧ x j = x i) (j : Fin n) :
    palette G L j x - palette G L j τ ≤ ((T.filter fun k => x k = x i).card : ℝ) := by
  have sub : fresh G L x j ⊆ fresh G L τ j ∪ (occ T (x i) x).image τ := by
    intro c hc
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hc
    by_cases hh : c ∈ (G.neighborFinset j).image τ
    · obtain ⟨k,hk,he⟩ := mem_image.mp hh
      have hne : τ k ≠ x k := fun h' => hn (mem_image.mpr ⟨k,hk,h'.symm.trans he⟩)
      exact mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr (h k hne),he⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hl,hh⟩)
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le (f := τ) (s := occ T (x i) x)) _))
  rw [sub_le_iff_le_add,add_comm]
  unfold palette
  exact_mod_cast hc

theorem pair_card (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hji : j ≠ i) :
    ((solutions G L).filter (fun x => x j = x i)).card * (q-D) ≤ (solutions G L).card := by
  let rows (s : Finset (Coloring n q)) (c : Fin q) := s.filter (fun x => x i = c)
  have he (s : Finset (Coloring n q)) : ∑ c, (rows s c).card = s.card := by
    unfold rows
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [← he,← he (solutions G L),sum_mul]
  apply sum_le_sum
  intro c _
  let E := Margins.family G L univ {i} (fun _ => c) ∅ c
  have hr : rows (solutions G L) c = E := by
    ext x; simp [rows,E]
  have hr' : rows ((solutions G L).filter (fun x => x j = x i)) c =
      E.filter (fun x => x j = c) := by
    ext x
    by_cases hx : x i = c <;> simp [rows,E,hx]
  rw [hr,hr']
  exact Margins.marginal_upper j c (by simp [hji]) (notMem_empty _)
    (by simpa using hs j)

theorem avg_sum {α β : Type} (s : Finset α) (P : Finset β) (f : β → α → ℝ) :
    avg s (fun x => ∑ i ∈ P, f i x) = ∑ i ∈ P, avg s (f i) := by
  simp only [avg]
  rw [sum_comm,sum_div]

theorem occ_avg (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hT : T.card ≤ D) (i : Fin n) :
    avg (solutions G L) (fun x => ((T.filter fun j => x j = x i).card : ℝ)) ≤ 4 := by
  let s := solutions G L
  let r := ((q-D:ℕ):ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr (by omega)
  have hn : s.Nonempty := solutions_nonempty G L (fun j => by have := hs j; omega)
  have hsn := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr hn)
  let F (j : Fin n) (x : Coloring n q) : ℝ := if x j = x i then 1 else 0
  have hb (j : Fin n) : avg s (F j) ≤ (if j = i then 1 else 0) + 1/r := by
    by_cases he : j = i
    · subst j
      simp [F,avg_const hn]
      positivity
    rw [ite_eq_right he,zero_add,avg]
    unfold F
    rw [sum_boole,div_le_div_iff₀ hsn hr,one_mul]
    unfold r
    exact_mod_cast pair_card hs he
  have he (x : Coloring n q) :
      ((T.filter fun j => x j = x i).card : ℝ) = ∑ j ∈ T, F j x := (sum_boole _ _).symm
  simp_rw [he]
  rw [avg_sum]
  apply (sum_le_sum (fun j (_ : j ∈ T) => hb j)).trans
  rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have hc : (T.card:ℝ) ≤ 3*r := by unfold r; exact_mod_cast (by omega : T.card ≤ 3*(q-D))
  have hh : (T.card:ℝ)/r ≤ 3 := (div_le_iff₀ hr).mpr hc
  split <;> linarith

end CountingColoring.Cavity.Erasure
