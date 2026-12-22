module

public import CountingColoring.BoxSound
public import CountingColoring.Grid

/-! The continuous four-variable inequality (6.2), with no external input. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Scalar
open Boxes Inverse

variable {u : Point} {a A y Y p P z Z : ℕ}

theorem valid (ha : Fits u.y y Y) (hb : Fits u.p p P) (hc : Fits u.z z Z) :
    y*z ≤ P*N ∧ p*N + y*(N-Z) ≤ N*N := by
  have hn := pN
  have first : v y * v z ≤ v P :=
    (mul_le_mul ha.lo hc.lo (vn z) ha.pos).trans (u.low.trans hb.hi)
  have he : v Z ≤ 1 := (vm hc.cap).trans_eq vN
  have h2 := mul_le_mul ha.lo (sub_le_sub_left hc.hi 1) (sub_nonneg.mpr he) ha.pos
  have sec : v p + v y*(1-v Z) ≤ 1 := by linarith only [u.high,h2,hb.lo]
  unfold v at first sec
  field_simp at first sec
  constructor
  · rw [Nat.mul_comm P N]
    exact_mod_cast first
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc.cap]
  linarith only [sec]

def Safe (u : Point) (a A y Y p P z Z : ℕ) : Prop :=
  Fits u.a a A → Fits u.y y Y → Fits u.p p P → Fits u.z z Z → Goal u

theorem cut_a (l : Safe u a ((a+A)/2) y Y p P z Z)
    (r : Safe u ((a+A)/2) A y Y p P z Z) : Safe u a A y Y p P z Z :=
  fun ha hy hp hz => ha.split.elim (fun h => l h hy hp hz) (fun h => r h hy hp hz)
theorem cut_y (l : Safe u a A y ((y+Y)/2) p P z Z)
    (r : Safe u a A ((y+Y)/2) Y p P z Z) : Safe u a A y Y p P z Z :=
  fun ha hy hp hz => hy.split.elim (fun h => l ha h hp hz) (fun h => r ha h hp hz)
theorem cut_p (l : Safe u a A y Y p ((p+P)/2) z Z)
    (r : Safe u a A y Y ((p+P)/2) P z Z) : Safe u a A y Y p P z Z :=
  fun ha hy hp hz => hp.split.elim (fun h => l ha hy h hz) (fun h => r ha hy h hz)
theorem cut_z (l : Safe u a A y Y p P z ((z+Z)/2))
    (r : Safe u a A y Y p P ((z+Z)/2) Z) : Safe u a A y Y p P z Z :=
  fun ha hy hp hz => hz.split.elim (fun h => l ha hy hp h) (fun h => r ha hy hp h)

theorem tree_sound {d : ℕ} (h : tree d a A y Y p P z Z = true) :
    Safe u a A y Y p P z Z := by
  induction d generalizing a A y Y p P z Z with
  | zero => simp [tree] at h
  | succ d ih =>
    rw [tree] at h
    split at h
    · rename_i hout
      intro ha hy hp hz
      obtain ⟨h₁,h₂⟩ := valid hy hp hz
      simp [not_lt.mpr h₁, not_lt.mpr h₂] at hout
    split at h
    · rename_i hacc
      exact fun ha hy hp hz => accept_sound ha hy hp hz hacc
    split at h <;> obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    · exact cut_a (ih l) (ih r)
    · exact cut_y (ih l) (ih r)
    · exact cut_p (ih l) (ih r)
    · exact cut_z (ih l) (ih r)

theorem cover_sound (h : Cover a A y Y p P z Z) : Safe u a A y Y p P z Z := by
  induction h with
  | leaf h => exact tree_sound h
  | sa _ _ l r => exact cut_a l r
  | sy _ _ l r => exact cut_y l r
  | sp _ _ l r => exact cut_p l r
  | sz _ _ l r => exact cut_z l r

/-- Cross-multiplied version of (6.2) on the full constrained cube. -/
theorem bound {a y p z : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hl : y*z ≤ p) (hu : p ≤ 1-y+y*z) :
    a * avoid a y p z * paletteAverage a y p z ≤
      999/1000 * ((1+a)/2)^2 * L a y z * paletteWeight (r/L a y z) := by
  have fit {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : Fits x 0 N :=
    ⟨v0.trans_le h.1, h.2.trans_eq vN.symm, le_rfl⟩
  have h : amplitude a * avoid a y p z * paletteAverage a y p z ≤
      999/1000 * den (L a y z) :=
    cover_sound (u := ⟨a,y,p,z,hl,hu⟩) cube (fit ha) (fit hy) (fit hp) (fit hz)
  unfold amplitude den at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by have := ha.1; positivity)] at h
  linarith only [h]

end CountingColoring.Scalar
