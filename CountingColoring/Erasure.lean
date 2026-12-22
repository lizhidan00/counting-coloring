module

public import CountingColoring.CavitySupport
public import CountingColoring.Flow

/-!
# Erasing one color on a subset

An erased coloring and an independent set of restorable positions
determine the original coloring. The hard-core activities are the
reciprocals of the numbers of alternative colors.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Erasure
open Finset

variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {T : Sites n} {c : Fin q} {i j v : Fin n} {x τ : Coloring n q}

def fresh (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (x : Coloring n q) (i : Fin n) := L i \ (G.neighborFinset i).image x

def activity (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q)
    (T : Sites n) (c : Fin q) (τ : Coloring n q) (i : Fin n) : ℝ :=
  if i ∈ T ∧ c ∈ fresh G L τ i then 1 / (palette G L i τ - 1) else 0

theorem activity_zero (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Lists n q) (c : Fin q) (τ : Coloring n q) (hi : i ∉ T) :
    activity G L T c τ i = 0 := by simp [activity,hi]

theorem lower (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (x : Coloring n q) (i : Fin n) :
    ((q-D:ℕ) : ℝ) ≤ palette G L i x := by
  unfold palette
  apply Nat.cast_le.mpr
  apply le_trans _ (le_card_sdiff _ _)
  have h := card_image_le (s := G.neighborFinset i) (f := x)
  rw [G.card_neighborFinset_eq_degree] at h
  have := hs i
  omega

theorem denom (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (x : Coloring n q) (i : Fin n) :
    ((D:ℝ)+1)/4 ≤ palette G L i x - 1 := by
  have : (D:ℝ) + 5 ≤ 4*((q-D:ℕ):ℝ) :=
    by exact_mod_cast (by omega : D+5 ≤ 4*(q-D))
  linarith [lower hs x i]

theorem activity_le (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (T : Sites n) (c : Fin q) (τ : Coloring n q) (i : Fin n) :
    activity G L T c τ i ≤ 1 / (palette G L i τ - 1) := by
  have h := denom hD hq hs τ i
  unfold activity
  split
  · exact le_rfl
  exact div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) D])

theorem activity_nonneg (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (T : Sites n) (c : Fin q) (τ : Coloring n q) (i : Fin n) :
    0 ≤ activity G L T c τ i := by
  have h := denom hD hq hs τ i
  unfold activity
  split
  · exact div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) D])
  exact le_rfl

theorem closed_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n → ℝ) (i : Fin n) :
    HC.S G l i = l i + ∑ j ∈ G.neighborFinset i, l j := by
  rw [HC.S,show G.neighborFinset i = univ.filter (G.Adj i) by ext; simp, sum_filter]
  rfl

theorem closed_le (hD : 400 ≤ D) (hq : 36*D ≤ 25*q)
    (hd : ∀ i, G.degree i ≤ D) (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (T : Sites n) (c : Fin q) (τ : Coloring n q) (i : Fin n) :
    HC.S G (activity G L T c τ) i ≤ 4 := by
  have h (j : Fin n) : activity G L T c τ j ≤ 4/(D+1:ℝ) := by
    apply (activity_le hD hq hs _ _ _ _).trans
    have h' := denom hD hq hs τ j
    rw [div_le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) D]) (by positivity)]
    linarith
  rw [closed_sum]
  apply (add_le_add (h i) (sum_le_sum (s := G.neighborFinset i) (fun j _ => h j))).trans
  rw [sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree,← mul_div_assoc,
    ← add_div,div_le_iff₀ (by positivity)]
  linarith [show (G.degree i : ℝ) ≤ D by exact_mod_cast hd i]

end CountingColoring.Cavity.Erasure
