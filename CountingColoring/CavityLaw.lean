module

public import CountingColoring.CavityResponse
public import CountingColoring.Margins

/-! Finite avoidance laws for the two recursions. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Sphere

variable {V Ω : Type*}

open Classical in
def hit (F : Finset Ω) (a : Ω → Prop) := F.filter a

open Classical in
def miss (F : Finset Ω) (a : Ω → Prop) := F.filter fun x => ¬a x

@[simp] theorem mem_hit {F : Finset Ω} {a : Ω → Prop} {x : Ω} :
    x ∈ hit F a ↔ x ∈ F ∧ a x := by classical simp [hit]

@[simp] theorem mem_miss {F : Finset Ω} {a : Ω → Prop} {x : Ω} :
    x ∈ miss F a ↔ x ∈ F ∧ ¬a x := by classical simp [miss]

def freq (F : Finset Ω) (w : Ω → ℝ) (a : Ω → Prop) :=
  mass (hit F a) w / mass F w

def resp (F : Finset Ω) (w g : Ω → ℝ) (a : Ω → Prop) :=
  mean (hit F a) w g - mean F w g

lemma split_mass (F : Finset Ω) (w : Ω → ℝ) (a : Ω → Prop) :
    mass (hit F a) w + mass (miss F a) w = mass F w := by
  classical
  exact sum_filter_add_sum_filter_not F a w

theorem one_ban {F : Finset Ω} {w : Ω → ℝ} (g : Ω → ℝ) (a : Ω → Prop)
    (hw : ∀ x, 0 < w x) (hf : F.Nonempty) (hm : (miss F a).Nonempty) :
    mass (miss F a) w = mass F w * (1 - freq F w a) ∧
    mean (miss F a) w g = mean F w g - freq F w a / (1 - freq F w a) * resp F w g a := by
  have h := mass_pos hf hw
  have h' := mass_pos hm hw
  have hs := split_mass F w a
  have hmul := split_mass F (w*g) a
  simp only [← mass_mul_mean _ (fun x => (hw x).le)] at hmul
  have hm' : 1 - freq F w a = mass (miss F a) w / mass F w := by
    rw [freq, ← div_self h.ne', ← sub_div, show mass F w - mass (hit F a) w = _ from
      sub_eq_of_eq_add' hs.symm]
  rw [hm', mul_div_cancel₀ _ h.ne', freq, resp, div_div_div_cancel_right₀ h.ne']
  refine ⟨rfl, ?_⟩
  apply (mul_left_cancel₀ h'.ne')
  rw [mul_sub, ← mul_assoc (mass (miss F a) w), mul_div_cancel₀ _ h'.ne']
  rw [← hs] at hmul
  linarith

variable [LinearOrder V]

def earlier (S : Finset V) (j : V) := S.filter (· < j)

/-- Product of avoidance probabilities and exact sum of signed mean
shifts, both for the same deterministic order of neighbors. -/
theorem bans (F : Finset V → Finset Ω) (S : Finset V) (w g : Ω → ℝ)
    (A : V → Ω → Prop) (hw : ∀ x, 0 < w x)
    (hf : ∀ P ⊆ S, (F P).Nonempty)
    (hb : ∀ P ⊆ S, ∀ j ∈ S, j ∉ P → F (insert j P) = miss (F P) (A j)) :
    let p := fun j => freq (F (earlier S j)) w (A j)
    let r := fun j => resp (F (earlier S j)) w g (A j)
    mass (F S) w = mass (F ∅) w * ∏ j ∈ S, (1 - p j) ∧
    mean (F S) w g = mean (F ∅) w g - ∑ j ∈ S, p j / (1 - p j) * r j := by
  induction S using induction_on_max with
  | empty => simp
  | insert i T hi ih =>
    have hsub : T ⊆ insert i T := subset_insert _ _
    have hn : i ∉ T := fun h => (hi i h).false
    have ef : earlier (insert i T) i = T := by
      ext j
      simp only [earlier,mem_filter,mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2.ne, fun h => ⟨Or.inr h, hi j h⟩⟩
    have em (j) (hj : j ∈ T) : earlier (insert i T) j = earlier T j := by
      ext v
      simp only [earlier,mem_filter,mem_insert]
      exact ⟨fun h => ⟨h.1.resolve_left ((h.2.trans (hi _ hj)).ne),h.2⟩,
        fun h => ⟨Or.inr h.1,h.2⟩⟩
    obtain ⟨hprod,hsum⟩ := ih (fun P hP => hf P (hP.trans hsub))
      (fun P hP j hj => hb P (hP.trans hsub) j (hsub hj))
    have hE := hb T hsub i (mem_insert_self _ _) hn
    have hh := one_ban g (A i) hw (hf T hsub) (by rw [← hE]; exact hf _ Subset.rfl)
    rw [← hE] at hh
    dsimp only
    rw [prod_insert hn, sum_insert hn, ef]
    constructor
    · rw [hh.1,hprod]
      rw [mul_assoc, mul_comm (1 - freq (F T) w (A i))]
      congr 2
      exact prod_congr rfl fun j hj => by rw [em j hj]
    · rw [hh.2,hsum, add_comm, ← sub_sub]
      congr 2
      exact sum_congr rfl fun j hj => by rw [em j hj]

end CountingColoring.Cavity
