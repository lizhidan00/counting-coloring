module

public import CountingColoring.RationalProgram

/-!
# Recovering LP input by local enumeration

Only the assignments on the sphere or on the union of the interior and
sphere are enumerated. The old pins are read directly. Greedy extension
identifies the local tests with projections of the global solution set.
-/

@[expose] public section
namespace CountingColoring.Local
open Finset Separation

variable {n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Lists n q) (P : Finset (Fin n)) (σ : Coloring n q)
    (U S : Finset (Fin n))

def patch (ξ : S → Fin q) : Coloring n q :=
  fun i => if hi : i ∈ S then ξ ⟨i,hi⟩ else σ i

def allowed (ξ : S → Fin q) : Prop :=
  LegalOn G L (P ∪ S) (patch σ S ξ) ∧ ∀ i ∈ P, patch σ S ξ i = σ i

instance (ξ : S → Fin q) : Decidable (allowed G L P σ S ξ) := by
  unfold allowed LegalOn
  infer_instance

def choices : Finset (S → Fin q) := univ.filter (allowed G L P σ S)

theorem count_candidates : (univ : Finset (S → Fin q)).card = q^S.card := by
  simp

theorem choices_eq (h : ∀ i, G.degree i < (L i).card) :
    choices G L P σ S = states G (Pins.restrict L P σ) S := by
  ext ξ
  rw [choices,mem_filter,states,mem_image]
  constructor
  · rintro ⟨_,hl,hp⟩
    obtain ⟨x,hx,hagree⟩ := extend_pins G L h _ _ hl
    refine ⟨x,(Pins.mem_restrict G L P σ).mpr
      ⟨(mem_solutions G L).mpr hx, fun i hi => (hagree i (mem_union_left _ hi)).trans (hp i hi)⟩,?_⟩
    funext i
    change x i = ξ i
    rw [hagree i (mem_union_right _ i.property)]
    simp [patch,i.property]
  rintro ⟨x,hx,rfl⟩
  obtain ⟨hx,hp⟩ := (Pins.mem_restrict G L P σ).mp hx
  obtain ⟨hL,hG⟩ := (mem_solutions G L).mp hx
  have eq (i) (hi : i ∈ P ∪ S) : patch σ S (part S x) i = x i := by
    unfold patch
    split
    · rfl
    rename_i hn
    exact (hp i ((mem_union.mp hi).resolve_right hn)).symm
  refine ⟨mem_univ _,⟨?_,?_⟩,fun i hi => (eq i (mem_union_left _ hi)).trans (hp i hi)⟩
  · intro i hi
    rw [eq i hi]
    exact hL i (mem_univ _)
  intro i hi j hj adj
  rw [eq i hi, eq j hj]
  exact hG i (mem_univ _) j (mem_univ _) adj

theorem slice (x : Coloring n q) (h : U ⊆ S) :
    part U (patch σ S (part S x)) = part U x := by
  funext i
  simp [part,patch,h i.property]

def completions (ξ : S → Fin q) : Finset (U → Fin q) :=
  ((choices G L P σ (U ∪ S)).filter
    (fun z => part S (patch σ (U ∪ S) z) = ξ)).image (fun z => part U (patch σ (U ∪ S) z))

theorem completions_eq (h : ∀ i, G.degree i < (L i).card) (ξ : S → Fin q) :
    completions G L P σ U S ξ =
      (fiber G (Pins.restrict L P σ) S ξ).image (part U) := by
  rw [completions, choices_eq G L P σ _ h, states, filter_image, image_image, fiber]
  simp only [slice σ S (U ∪ S) _ subset_union_right, Function.comp_def,
    slice σ U (U ∪ S) _ subset_union_left]

def score (r : Fin n) (hr : r ∈ U) (a : Fin q) (ξ : S → Fin q) : ℚ :=
  if ξ ∈ choices G L P σ S then
    let V := completions G L P σ U S ξ
    ((V.filter (fun x => x ⟨r,hr⟩ = a)).card : ℚ) / V.card
  else 1

def active (r : Fin n) (a : Fin q) : Prop :=
  r ∉ P ∧ allowed G L P σ {r} (fun _ => a)

instance (r : Fin n) (a : Fin q) : Decidable (active G L P σ r a) := by
  unfold active
  infer_instance

theorem active_iff (h : ∀ i, G.degree i < (L i).card) (r : Fin n) (a : Fin q) :
    active G L P σ r a ↔ r ∉ P ∧ ∃ x ∈ solutions G (Pins.restrict L P σ), x r = a := by
  apply and_congr_right
  intro _
  have eq : allowed G L P σ {r} (fun _ => a) ↔
      (fun _ => a) ∈ choices G L P σ {r} := by simp [choices]
  rw [eq,choices_eq _ _ _ _ _ h,states,mem_image]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  constructor
  · intro he
    exact congrFun he ⟨r,mem_singleton_self _⟩
  intro he
  funext i
  simp [part,mem_singleton.mp i.property,he]

end CountingColoring.Local

namespace CountingColoring.Program
open Local Separation Finset
variable {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q}
    (A : Program G L) (Q : Query G L)

include A in
theorem site_slack (i : Fin n) : G.degree i < (L i).card :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right A.hs) (A.slack i)

include A in
theorem active_local :
    Local.active G L Q.pins Q.σ Q.r Q.a ↔ Q.Active :=
  Local.active_iff G L Q.pins Q.σ A.site_slack Q.r Q.a

theorem states_local (p : Query G L → ℚ × ℚ) :
    choices G L Q.pins Q.σ (A.S Q.r) = (A.ratData Q p).states :=
  choices_eq G L Q.pins Q.σ _ A.site_slack

theorem score_local (p : Query G L → ℚ × ℚ) (ξ : A.S Q.r → Fin q) :
    score G L Q.pins Q.σ (A.U Q.r) (A.S Q.r) Q.r (A.inside _) Q.a ξ =
      (A.ratData Q p).f ξ := by
  rw [score,choices_eq G L Q.pins Q.σ _ A.site_slack,
    completions_eq G L Q.pins Q.σ _ _ A.site_slack]
  dsimp only
  rw [filter_image]
  rfl

end CountingColoring.Program
