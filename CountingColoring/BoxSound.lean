module

public import CountingColoring.BoxBounds

/-! Each accepted natural-number box proves the desired real estimate
throughout its intersection with the domain. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Scalar
open Real Inverse EmptySet Boxes

def avoid (a y p z : ℝ) :=
  let t := a*p/r
  let x := a/r * √(max (p^2 - y*max (2*z-1) 0) 0)
  ψ t (t + mass x)

def L (a y z : ℝ) := palette a (y*z/r)

structure Point where
  a : ℝ
  y : ℝ
  p : ℝ
  z : ℝ
  low : y*z ≤ p
  high : p ≤ 1-y+y*z

def Goal (u : Point) : Prop :=
  amplitude u.a * avoid u.a u.y u.p u.z * paletteAverage u.a u.y u.p u.z ≤
    999/1000 * den (L u.a u.y u.z)

structure Fits (x : ℝ) (a A : ℕ) : Prop where
  lo : v a ≤ x
  hi : x ≤ v A
  cap : A ≤ N

variable {u : Point} {a A y Y p P z Z : ℕ}

theorem Fits.pos {x : ℝ} (h : Fits x a A) : 0 ≤ x := (vn a).trans h.lo
theorem Fits.le1 {x : ℝ} (h : Fits x a A) : x ≤ 1 := h.hi.trans ((vm h.cap).trans_eq vN)
theorem Fits.bot {x : ℝ} (h : Fits x a A) : a ≤ N :=
  Nat.cast_le (α := ℝ) |>.mp ((div_le_one pN).mp (h.lo.trans h.le1))
theorem Fits.split {x : ℝ} (h : Fits x a A) :
    Fits x a ((a+A)/2) ∨ Fits x ((a+A)/2) A := by
  rcases le_total x (v ((a+A)/2)) with h'|h'
  · exact Or.inl ⟨h.lo,h',by have := h.bot; have := h.cap; omega⟩
  exact Or.inr ⟨h',h.hi,h.cap⟩

theorem Fits.amp {x : ℝ} (h : Fits x a A) : amplitude x ≤ amplitude (v A) := by
  have hv := (vm h.cap).trans_eq vN
  have hh := (mul_le_of_le_one_left (vn A) h.le1).trans hv
  have hp := h.pos
  have ha := vn A
  unfold amplitude
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr h.hi) (sub_nonneg.mpr hh)]

theorem palette_bound (ha : Fits u.a a A) (hy : Fits u.y y Y) (hz : Fits u.z z Z)
    (hg : arg a Y Z ≤ 3*N) :
    v (lower a (arg a Y Z)) ≤ L u.a u.y u.z := by
  have h1 := vn Y
  have h2 := vn Z
  have h3 := rp
  have h4 := ha.pos
  have h5 : r * (v Y * v Z / r) ≤ 1 := by
    rw [mul_div_cancel₀ _ h3.ne']
    exact (mul_le_of_le_one_left h2 ((vm hy.cap).trans_eq vN)).trans ((vm hz.cap).trans_eq vN)
  refine ((lower_bound hg).trans (palette_mono (vn a) ha.lo (by positivity) h5)).trans ?_
  have hfy := hy.pos
  have hfz := hz.pos
  unfold L palette
  gcongr
  apply f_mono (by positivity)
  gcongr
  · exact hy.hi
  · exact hz.hi

theorem b_bound (ha : Fits u.a a A) (hy : Fits u.y y Y)
    (hp : Fits u.p p P) (hz : Fits u.z z Z) :
    paletteAverage u.a u.y u.p u.z ≤ (bnum a A y p z Z : ℝ) / (240000*N^4) := by
  have ha' := (vm ha.cap).trans_eq vN
  have hz' := (vm hz.cap).trans_eq vN
  have h1 := vn a
  have h2 := vn y
  have h3 := ha.pos
  have h4 := hy.pos
  have h5 : 0 ≤ 1-v A/2 := by linarith
  have h6 : 0 ≤ 1-v Z/3 := by linarith
  apply le_trans _ (b_cast ha.cap hp.bot hz.cap)
  unfold paletteAverage bcap
  have h7 : 0 ≤ 1-u.z/3 := by linarith [hz.le1]
  have h8 : 0 ≤ 1-u.a/2 := by linarith [ha.le1]
  gcongr <;> first | exact ha.lo | exact ha.hi | exact hy.lo | exact hp.lo | exact hz.hi | exact hz.lo

theorem avoid_bound (ha : Fits u.a a A) (hy : Fits u.y y Y)
    (hp : Fits u.p p P) (hz : Fits u.z z Z)
    (hx : exArg A (rad y P z) ≤ 3*N) (hr : rad y P z ≤ root (rad y P z)^2) :
    let t := v (total A P)
    0 ≤ avoid u.a u.y u.p u.z ∧
    avoid u.a u.y u.p u.z ≤ ψ t (t + v (tail (exArg A (rad y P z)))) := by
  have h1 := ha.pos
  have h2 := hp.pos
  have h3 := vn A
  have h4 := vn y
  have h5 := rp
  have ht : u.a * u.p / r ≤ v (total A P) := by
    apply le_trans _ (total_bound _ _)
    gcongr
    · exact ha.hi
    · exact hp.hi
  have hx' : u.a/r * √(max (u.p^2 - u.y*max (2*u.z-1) 0) 0) ≤ v (exArg A (rad y P z)) := by
    apply le_trans _ (root_bound hr)
    gcongr <;> first | exact hy.pos | exact ha.hi | exact hp.hi | exact hy.lo | exact hz.lo
  have he := (mass_mono (by positivity) hx').trans (tail_bound hx)
  have ht0 : 0 ≤ u.a * u.p / r := by positivity
  have ht' := vn (tail (exArg A (rad y P z)))
  unfold avoid
  dsimp only
  constructor
  · conv_lhs => rw [← ψ_zero (u.a*u.p/r + mass (u.a/r * √(max (u.p^2-u.y*max (2*u.z-1) 0) 0)))]
    exact ψ_mono_activity le_rfl ht0 (le_add_of_nonneg_right (mass_pos _))
  exact (ψ_mono_mass ht0 (le_add_of_nonneg_right (mass_pos _)) (add_le_add ht he)).trans
    (ψ_mono_activity ht0 ht (le_add_of_nonneg_right ht'))

theorem accept_sound (ha : Fits u.a a A) (hy : Fits u.y y Y)
    (hp : Fits u.p p P) (hz : Fits u.z z Z)
    (h : accept a A y Y p P z Z = true) : Goal u := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hg,hx,hr,hlo⟩,hc⟩ := h
  have he : 2/5 ≤ v (lower a (arg a Y Z)) := by
    rw [v, le_div_iff₀ pN]
    have h' := Nat.cast_le (α := ℝ) |>.mpr hlo
    push_cast at h'
    linarith
  have hd := den_mono (by linarith : 0 < v (lower a (arg a Y Z))) (palette_bound ha hy hz hg)
  obtain ⟨hn, hu⟩ := avoid_bound ha hy hp hz hx hr
  have hap := ha.pos
  have hv := vn A
  unfold Goal
  apply le_trans _ ((compare_sound he (Nat.succ_pos _) hc).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num)))
  have h₀ : 0 ≤ amplitude u.a := by unfold amplitude; positivity
  have h₁ : 0 ≤ amplitude (v A) := by unfold amplitude; positivity
  exact (mul_le_mul_of_nonneg_left (b_bound ha hy hp hz) (mul_nonneg h₀ hn)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul ha.amp hu hn h₁) (by positivity))

end CountingColoring.Scalar
