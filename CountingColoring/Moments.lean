module

public import CountingColoring.TransportTV

/-!
# Local moments from conditional responses

Reveal the coordinates of a projection one by one. At every step the
increment has conditional mean zero and is bounded by the response to
one extra pin. The resulting second and fourth moment bounds concern
the number of revealed coordinates, even for a test on the whole graph.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Moments
open Finset Transport
variable {Ω : Type} {n q : ℕ}

theorem avg_congr {s : Finset Ω} {f g : Ω → ℝ} (h : ∀ x ∈ s, f x = g x) :
    avg s f = avg s g := by rw [avg,avg,sum_congr rfl h]

theorem avg_mono {s : Finset Ω} {f g : Ω → ℝ} (h : ∀ x ∈ s, f x ≤ g x) :
    avg s f ≤ avg s g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_const {s : Finset Ω} (hs : s.Nonempty) (c : ℝ) :
    avg s (fun _ => c) = c := by
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')]

theorem avg_add (s : Finset Ω) (f g : Ω → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sub (s : Finset Ω) (f g : Ω → ℝ) :
    avg s (fun x => f x - g x) = avg s f - avg s g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_mul (s : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    avg s (fun x => c * f x) = c * avg s f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem abs_avg_le (s : Finset Ω) (f : Ω → ℝ) :
    |avg s f| ≤ avg s (fun x => |f x|) := by
  rw [avg,avg,abs_div,abs_of_nonneg (show 0 ≤ (s.card : ℝ) from Nat.cast_nonneg s.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

variable (s : Finset (Coloring n q)) (f : Coloring n q → ℝ) (P : Finset (Fin n))

def fiber (x : Coloring n q) := s.filter fun y => ∀ i ∈ P, y i = x i
def conditional (x : Coloring n q) := avg (fiber s P x) f
def centered (x : Coloring n q) := conditional s f P x - avg s f

def Bounded (b : ℝ) : Prop := ∀ (P : Finset (Fin n)) (i : Fin n) (x : Coloring n q),
  x ∈ s → |conditional s f (insert i P) x - conditional s f P x| ≤ b

def Local (g : Coloring n q → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ P, x i = y i) → g x = g y

@[simp] theorem mem_fiber {x y : Coloring n q} :
    y ∈ fiber s P x ↔ y ∈ s ∧ ∀ i ∈ P, y i = x i := mem_filter

theorem fiber_ne {x : Coloring n q} (hx : x ∈ s) : (fiber s P x).Nonempty :=
  ⟨x, (mem_fiber _ _).mpr ⟨hx,fun _ _ => rfl⟩⟩

theorem fiber_part (x : Coloring n q) :
    fiber s P x = s.filter fun y => Separation.part P y = Separation.part P x := by
  ext y
  rw [mem_fiber,mem_filter]
  exact and_congr_right fun _ => ⟨fun h => funext fun i => h _ i.property,
    fun h i hi => congrFun h ⟨i,hi⟩⟩

theorem conditional_local : Local s P (conditional s f P) := by
  intro x _ y _ h
  have he : Separation.part P x = Separation.part P y := funext fun i => h _ i.property
  rw [conditional,conditional,fiber_part,fiber_part,he]

theorem local_eq (h : Local s P f) {x} (hx : x ∈ s) : conditional s f P x = f x := by
  refine (avg_congr ?_).trans (avg_const (fiber_ne s P hx) (f x))
  intro y hy
  obtain ⟨hy,he⟩ := (mem_fiber _ _).mp hy
  exact h _ hy _ hx he

/-- Conditional expectations preserve all mixed moments with observables
on the revealed coordinates. -/
theorem project {g : Coloring n q → ℝ} (h : Local s P g) :
    avg s (fun x => g x * conditional s f P x) = avg s (fun x => g x * f x) := by
  apply tower _ (Separation.part P)
  intro x hx
  rw [← fiber_part,conditional,← avg_mul]
  apply avg_congr
  intro y hy
  obtain ⟨hy,he⟩ := (mem_fiber _ _).mp hy
  rw [h y hy x hx he]

theorem conditional_avg : avg s (conditional s f P) = avg s f := by
  simpa using project s f P (g := fun _ => 1) (fun _ _ _ _ _ => rfl)

theorem orthogonal (i : Fin n) {g : Coloring n q → ℝ} (h : Local s P g) :
    avg s (fun x => g x * (conditional s f (insert i P) x - conditional s f P x)) = 0 := by
  have h' : Local s (insert i P) g :=
    fun x hx y hy he => h _ hx _ hy (fun j hj => he j (mem_insert_of_mem hj))
  simp only [mul_sub,avg_sub,project s f _ h',project s f _ h,sub_self]

theorem fourth_step {a b c : ℝ} (h : |b| ≤ c) :
    (a+b)^4 ≤ a^4 + 4*a^3*b + (8*c^2)*a^2 + 3*c^4 := by
  have hb : b^2 ≤ c^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) h 2
  have h₄ : b^4 ≤ c^4 := by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg b) hb 2
  have he : 4*a*b^3 ≤ 2*a^2*b^2 + 2*b^4 := by nlinarith [sq_nonneg (a*b-b^2)]
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg a)]

variable {s f} {b : ℝ}

/-- Exact moment constants for a projection onto any P. -/
theorem projection_moments (hs : s.Nonempty) (h : Bounded s f b) (P : Finset (Fin n)) :
    avg s (fun x => centered s f P x ^ 2) ≤ P.card * b^2 ∧
    avg s (fun x => centered s f P x ^ 4) ≤ 4 * (P.card : ℝ)^2 * b^4 := by
  induction P using Finset.induction_on with
  | empty => simp [centered, conditional, fiber, avg]
  | @insert i P hi ih =>
    let M := centered s f P
    let B := fun x => conditional s f (insert i P) x - conditional s f P x
    have he (x) : centered s f (insert i P) x = M x + B x := by
      unfold M B centered
      ring
    have hl : Local s P M := fun x hx y hy hxy =>
      sub_left_inj.mpr (conditional_local s f P x hx y hy hxy)
    have zero (g : ℝ → ℝ) : avg s (fun x => g (M x) * B x) = 0 :=
      orthogonal s f P i (fun x hx y hy hxy => congrArg g (hl x hx y hy hxy))
    have h₂ : avg s (fun x => M x ^ 2) ≤ P.card * b^2 := ih.1
    have h₄ : avg s (fun x => M x ^ 4) ≤ 4 * (P.card : ℝ)^2 * b^4 := ih.2
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    constructor
    · have point (x) (hx : x ∈ s) :
          centered s f (insert i P) x ^ 2 ≤ M x ^ 2 + 2 * M x * B x + b^2 := by
        have hb : B x ^ 2 ≤ b^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (B x)) (h P i x hx) 2
        rw [he]; linarith
      apply (avg_mono point).trans
      rw [avg_add,avg_add,avg_const hs,zero (fun y => 2*y)]
      linarith
    have point (x) (hx : x ∈ s) :
        centered s f (insert i P) x ^ 4 ≤ M x ^ 4 + 4 * M x ^ 3 * B x + (8*b^2)*M x^2 + 3*b^4 := by
      rw [he]
      exact fourth_step (h P i x hx)
    apply (avg_mono point).trans
    rw [avg_add,avg_add,avg_add,avg_const hs,zero (fun y => 4*y^3),avg_mul]
    linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg b),show 0 ≤ b^4 by positivity]

theorem local_moments (hs : s.Nonempty) (h : Bounded s f b) {P : Finset (Fin n)}
    (hl : Local s P f) :
    avg s (fun x => (f x - avg s f) ^ 2) ≤ P.card * b^2 ∧
    avg s (fun x => (f x - avg s f) ^ 4) ≤ 4 * (P.card : ℝ)^2 * b^4 := by
  have he (k : ℕ) : avg s (fun x => (f x - avg s f)^k) = avg s (fun x => centered s f P x ^ k) :=
    avg_congr fun x hx => by rw [centered,local_eq s f P hl hx]
  rw [he,he]
  exact projection_moments hs h P

end CountingColoring.Moments
