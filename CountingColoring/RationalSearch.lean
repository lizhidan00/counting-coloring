module

public import CountingColoring.RationalProgram

/-!
# Searching for depth and radius with rational comparisons

The depth loop and the outer search consume no real-valued data.
The latter is parametrized by a function returning rational count
intervals at a specified index. Its equality with the mathematical
search is proved below for the graph query interface.
-/

@[expose] public section
namespace CountingColoring.Adaptive

def factorRat (D q : ℕ) : ℚ :=
  let s := ((q-D : ℕ) : ℚ)
  (1/s) / ((1/q) * (s/(s+1))^D)

theorem cast_factorRat (D q : ℕ) : (factorRat D q : ℝ) = factor D q := by
  simp [factorRat,factor]

variable {n q D : ℕ} {δ : ℚ}

theorem depth_iff (n D q : ℕ) (δ : ℚ) (d : ℕ) :
    4*n*factorRat D q ≤ 2^d*δ ↔ 4*n*factor D q ≤ 2^d*(δ:ℝ) := by
  rw [← Rat.cast_le (K := ℝ)]
  simp [cast_factorRat]

theorem depth_rat_exists (n D q : ℕ) (hδ : 0 < δ) :
    ∃ d : ℕ, 4*n*factorRat D q ≤ 2^d*δ := by
  obtain ⟨d,hd⟩ := depth_exists n D q (Rat.cast_pos.mpr hδ)
  exact ⟨d,(depth_iff _ _ _ _ _).mpr hd⟩

def depthRat (n D q : ℕ) (hδ : 0 < δ) : ℕ := Nat.find (depth_rat_exists n D q hδ)

theorem depthRat_eq (n D q : ℕ) (hδ : 0 < δ) :
    depthRat n D q hδ = depth n D q (Rat.cast_pos.mpr hδ) := by
  let H := depth_rat_exists n D q hδ
  let R := depth_exists n D q (Rat.cast_pos.mpr hδ)
  exact le_antisymm (Nat.find_min' H ((depth_iff n D q δ _).mpr (Nat.find_spec R)))
    (Nat.find_min' R ((depth_iff n D q δ _).mp (Nat.find_spec H)))

def search (δ : ℚ) (v : ℕ → ℚ × ℚ)
    (h : ∃ k, (v k).2 ≤ (1+δ)*(v k).1) : ℕ := Nat.find h

theorem cast_le_one (h : δ ≤ 1) : (δ : ℝ) ≤ 1 := by exact_mod_cast h

noncomputable section
open Classical
variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    {σ : Coloring n q} (legal : σ ∈ solutions G (full n q))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)

def countPair (k : ℕ) : ℚ × ℚ :=
  let A := program G hd hq k
  (A.ratLower legal (depthRat n D q hδ), A.ratUpper legal (depthRat n D q hδ))

theorem rat_passes (k : ℕ) :
    (countPair G hd hq legal hδ k).2 ≤ (1+δ)*(countPair G hd hq legal hδ k).1 ↔
      passes G hd hq legal (Rat.cast_pos.mpr hδ) k := by
  rw [← Rat.cast_le (K := ℝ)]
  simp only [countPair, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Program.ratLower_cast,
    Program.ratUpper_cast, depthRat_eq, passes]

include hδ' in
theorem search_exists :
    ∃ k, (countPair G hd hq legal hδ k).2 ≤ (1+δ)*(countPair G hd hq legal hδ k).1 := by
  obtain ⟨k,hk⟩ := terminates G hd hq legal
    (Rat.cast_pos.mpr hδ) (cast_le_one hδ')
  exact ⟨k,(rat_passes _ _ _ _ _ _).mpr hk⟩

def searchIndex : ℕ :=
  search δ (countPair G hd hq legal hδ) (search_exists G hd hq legal hδ hδ')

theorem searchIndex_eq :
    searchIndex G hd hq legal hδ hδ' =
      first G hd hq legal (Rat.cast_pos.mpr hδ) (cast_le_one hδ') := by
  let H := search_exists G hd hq legal hδ hδ'
  let R := terminates G hd hq legal (Rat.cast_pos.mpr hδ) (cast_le_one hδ')
  exact le_antisymm
    (Nat.find_min' H ((rat_passes G hd hq legal hδ _).mpr (Nat.find_spec R)))
    (Nat.find_min' R ((rat_passes G hd hq legal hδ _).mp (Nat.find_spec H)))

def answer : ℚ :=
  (countPair G hd hq legal hδ (searchIndex G hd hq legal hδ hδ')).2

theorem answer_eq : answer G hd hq legal hδ hδ' =
    rational_estimate G hd hq legal (Rat.cast_pos.mpr hδ) (cast_le_one hδ') := by
  simp only [answer,countPair,searchIndex_eq,depthRat_eq,rational_estimate]

theorem answer_correct :
    searchIndex G hd hq legal hδ hδ' ≤ n ∧
    ((solutions G (full n q)).card : ℚ) ≤ answer G hd hq legal hδ hδ' ∧
    answer G hd hq legal hδ hδ' ≤ (1+δ) * (solutions G (full n q)).card := by
  rw [searchIndex_eq,answer_eq]
  have h := correct G hd hq legal (Rat.cast_pos.mpr hδ) (cast_le_one hδ')
  refine ⟨h.1,?_⟩
  rw [← Rat.cast_le (K := ℝ), ← Rat.cast_le (K := ℝ) (p := rational_estimate _ _ _ _ _ _)]
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_add, Rat.cast_one,
    rational_estimate_cast] using h.2

end
end CountingColoring.Adaptive
