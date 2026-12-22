module

public import CountingColoring.PartitionBound
public import CountingColoring.SiteEstimate
public import CountingColoring.Erasure

/-! The same unconditioned palettes and covariances serve at the root
of every color layer. -/
@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Moments Transport Inverse
variable {n q D : ℕ} {C δ : ℝ}

theorem rootK_bounds {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q}
    (hd : 400 ≤ D) (h₁ : 36*D ≤ 25*q) (h₂ : q ≤ 2*D)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (i : Fin n) :
    11/25 ≤ rootK G L D i ∧ rootK G L D i ≤ 2 := by
  have hD : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hn := solutions_nonempty G L (fun j => by have := hs j; omega)
  have hlow : 11*(D:ℝ) ≤ 25*((q-D:ℕ):ℝ) :=
    by exact_mod_cast (by omega : 11*D ≤ 25*(q-D))
  have hhigh : (q:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast h₂
  unfold rootK
  rw [le_div_iff₀ hD,div_le_iff₀ hD]
  constructor
  · refine le_trans (show 11/25 * (D:ℝ) ≤ ((q-D:ℕ):ℝ) by linarith)
      ((avg_const hn _).symm.le.trans ?_)
    exact avg_mono fun x _ => Erasure.lower hs x i
  refine le_trans ?_ hhigh
  refine le_trans ?_ (avg_const hn _).le
  apply avg_mono
  intro x _
  unfold palette
  apply Nat.cast_le.mpr
  simpa using card_le_univ ((L i) \ (G.neighborFinset i).image x)

theorem uniform_star (hC : 1 ≤ C) (hδ : 0 < δ) (hc : 3 ≤ δ*(10*C))
    (hp : ∃ D₀ : ℕ, ∀ {n q D : ℕ}, D₀ ≤ D → 36*D ≤ 25*q →
      ∀ {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {L : Lists n q},
      (∀ i, G.degree i ≤ D) → (∀ i, G.degree i + (q-D) ≤ (L i).card) →
      Below D q (10*C) (size G+1) → ∀ {v : Fin n} {T : Sites n},
      T ⊆ G.neighborFinset v → T.Nonempty → ∀ {y z : ℝ},
      y ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
      (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i) = T.card * y →
      (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i * (Scalar.r / rootK G L D i)) =
        T.card * (y*z) →
      Scalar.L (T.card/(D:ℝ)) y z ≤ rootK G L D v + Scalar.tol) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ q, 36*D ≤ 25*q → q ≤ 2*D → LocalStar D q C δ := by
  obtain ⟨D₁,h₁⟩ := shifts_threshold hC hδ hc
  obtain ⟨D₂,h₂⟩ := hp
  refine ⟨D₁+D₂+1000000000000,?_⟩
  intro D hd q hq hq' n G inst L hdeg hs hb g hg
  have hk := rootK_bounds (by omega) hq hq' hs
  have hk' : ∀ i, Scalar.r ≤ rootK G L D i := fun i => (hk i).1
  have hd' : (1000000000000:ℝ) ≤ D := by exact_mod_cast (by omega : 1000000000000 ≤ D)
  refine ⟨rootK G L D, rootH G L (scaled C g),hk,h₁ (by omega) hq hdeg hs hb hg,?_⟩
  apply star G L (by linarith) (fun i => Nat.cast_le.mpr (hdeg i)) hk' _
    (partition_bound G hd' hk')
  intro v T hT ht y p z hy _ hz dy _ dz
  exact h₂ (by omega) hq hdeg hs hb hT ht hy hz dy dz

end CountingColoring.Cavity
