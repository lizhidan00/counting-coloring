module

public import CountingColoring.Program
public import CountingColoring.Balls

/-!
# Adaptive counting for ordinary proper colorings

Radius k+2 is tried at index k, starting with k = 0. A finite graph
eventually has an empty sphere. This gives unconditional correctness of
the mathematical search. A size-independent bound on the first successful
index is a separate result, under uniform conditional influence decay.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Adaptive
open Finset Classical
variable {n q D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q)

def full (n q : ℕ) : Lists n q := fun _ => univ

def factor (D q : ℕ) : ℝ :=
  let s := ((q-D : ℕ) : ℝ)
  (1/s) / ((1/q) * (s/(s+1))^D)

theorem factor_pos {D q : ℕ} (h : D < q) : 0 < factor D q := by
  have hs : 0 < q-D := by omega
  have hp : 0 < q := by omega
  unfold factor
  dsimp
  positivity

include hd hq in
theorem feasible : (solutions G (full n q)).Nonempty := by
  apply solutions_nonempty
  intro i
  simpa [full] using (hd i).trans_lt hq

def program (k : ℕ) : Program G (full n q) where
  D := D
  s := q-D
  hs := by omega
  hq := Nat.sub_le _ _
  degree := hd
  slack := by
    intro i
    simp only [full, card_fin]
    have := hd i
    omega
  U := Balls.core G (k+2)
  S := Balls.shell G (k+2)
  sep := Balls.sep G (by omega)
  inside := Balls.inside G (by omega)
  out := Balls.out G (by omega)
  far := Balls.far G (by omega)

variable {σ : Coloring n q} (legal : σ ∈ solutions G (full n q))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)

/-- A suitable depth exists for every positive tolerance. -/
theorem depth_exists (n D q : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∃ d : ℕ, 4 * n * factor D q ≤ 2^d * ε := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (4 * n * factor D q / ε) (by norm_num : (1:ℝ) < 2)
  exact ⟨d, (div_le_iff₀ h).mp hd.le⟩

def depth (n D q : ℕ) {ε : ℝ} (h : 0 < ε) := Nat.find (depth_exists n D q h)

def passes (k : ℕ) : Prop :=
  (program G hd hq k).upper legal (depth n D q hε) ≤
    (1+ε) * (program G hd hq k).lower legal (depth n D q hε)

include hε' in
theorem passes_of_good (k : ℕ) (good : (program G hd hq k).Good) :
    passes G hd hq legal hε k :=
  ((program G hd hq k).count legal good hε hε'
    (d := depth n D q hε) (Nat.find_spec (depth_exists n D q hε))).1

theorem fallback : (program G hd hq n).Good := by
  intro Q _
  refine ⟨0,le_rfl,?_,by simp⟩
  have hem : (program G hd hq n).S Q.r = ∅ := Balls.empty G (by omega) Q.r
  rw [hem]
  intro T J _ _
  have hJ : J = ∅ := eq_empty_of_forall_notMem fun i _ => notMem_empty _ i.property
  simp [hJ]

include hε' in
theorem terminates : ∃ k, passes G hd hq legal hε k :=
  ⟨n, passes_of_good G hd hq legal hε hε' n (fallback G hd hq)⟩

def first := Nat.find (terminates G hd hq legal hε hε')

def estimate :=
  (program G hd hq (first G hd hq legal hε hε')).upper legal (depth n D q hε)

/-- Correctness and finite termination, with no hypothesis on influence.
The fallback radius n+2 can require enumerating the entire graph. -/
theorem correct :
    first G hd hq legal hε hε' ≤ n ∧
    ((solutions G (full n q)).card : ℝ) ≤ estimate G hd hq legal hε hε' ∧
    estimate G hd hq legal hε hε' ≤ (1+ε) * (solutions G (full n q)).card := by
  refine ⟨Nat.find_min' (terminates G hd hq legal hε hε')
    (passes_of_good G hd hq legal hε hε' n (fallback G hd hq)), ?_⟩
  exact (program G hd hq (first G hd hq legal hε hε')).stop legal hε.le (depth n D q hε)
    (Nat.find_spec (terminates G hd hq legal hε hε'))

/-- A uniform transport envelope gives a bound independent of n, the
graph, the witness and the tolerance. Only the envelope at the chosen
radius is required, but it must hold after all feasible pins. -/
theorem uniform_index {D q l : ℕ} {C : ℝ}
    (hD : 0 < D) (h : D < q) (hl : 0 < l) (hC : 0 ≤ C) :
    ∃ k : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hd : ∀ i, G.degree i ≤ D) {σ : Coloring n q}
      (legal : σ ∈ solutions G (full n q)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1),
      (∀ Q : Query G (full n q), Q.Active →
        Separation.TVBound G Q.lists (Balls.shell G (k+2) Q.r) Q.r Q.a
          (C / 2 ^ ((k+1)/l))) →
      first G hd h legal hε hε' ≤ k := by
  have hb := (factor_pos h).le
  obtain ⟨R, hr, crit⟩ := Sphere.exists_radius hD hl hC hb
  let k := R-2
  have he : R = k + 2 := by omega
  rw [he, show k+2-1 = k+1 by omega] at crit
  refine ⟨k, ?_⟩
  intro n G inst hd σ legal ε hε hε' tv
  apply Nat.find_min' (terminates G hd h legal hε hε')
  apply passes_of_good G hd h legal hε hε' k
  intro Q hQ
  have hδ : 0 ≤ C / 2^((k+1)/l) := by positivity
  refine ⟨_, hδ, tv Q hQ, ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (Sphere.H_mono (Balls.size G hd (k+2) Q.r))
    (mul_nonneg (mul_nonneg (by norm_num) hb) hδ)).trans crit

end CountingColoring.Adaptive
