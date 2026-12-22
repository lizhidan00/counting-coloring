module

public import CountingColoring.GeneratorStar
public import CountingColoring.GeneratorEmpty
public import CountingColoring.CavityPoisson

/-!
# The star inequality for summed Poisson rows

The mixed coefficient at each site uses the *full* star, even if
some sites have zero activity in a particular color or exterior.
The only remaining scalar input here bounds ψ in terms of the three
averages on the star.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset HC HC.Gen

variable {n q : ℕ} {D P : ℝ} {K : Fin n → ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {v : Fin n} {T : Sites n}

lemma center_rate (hd : 400 ≤ D) (hk : ∀ i, 11/25 ≤ K i) (i : Fin n) :
    0 ≤ 1/(D*K i-1) ∧ 1/(D*K i-1) ≤ 50/(21*D) := by
  have h : 0 < D*K i-1 := by nlinarith [hk i]
  have hp : 0 < 21*D := by linarith
  refine ⟨by positivity,(div_le_div_iff₀ h hp).mpr ?_⟩
  nlinarith [hk i]

lemma star_rate (hd : 400 ≤ D) (hk : ∀ i, 11/25 ≤ K i) (ht : (T.card : ℝ) ≤ D)
    (l : Fin n → ℝ) (hc : ∀ i, l i ≤ 1/(D*K i-1)) (hz : ∀ i ∉ T, l i = 0) (i : Fin n) :
    (∑ j ∈ others G i, l j) ≤ 5/2 ∧
    1/2 + 21*(∑ j ∈ others G i, l j)/100 ≤
      Inverse.weight (fun j => G.neighborFinset j) D T i := by
  have hp : 0 < D := by linarith
  have he : (∑ j ∈ others G i, l j) = ∑ j ∈ others G i ∩ T, l j :=
    (sum_subset inter_subset_left fun j hj hn => hz j (fun h => hn (mem_inter.mpr ⟨hj,h⟩))).symm
  have hcard : ((others G i ∩ T).card : ℝ) + ((G.neighborFinset i ∩ T).card : ℝ) ≤ D := by
    have hdis : Disjoint (others G i ∩ T) (G.neighborFinset i ∩ T) :=
      disjoint_left.mpr fun j hj hj' => ((mem_others G i j).mp (mem_inter.mp hj).1).2
        ((G.mem_neighborFinset i j).mp (mem_inter.mp hj').1)
    rw [← Nat.cast_add,← card_union_of_disjoint hdis]
    exact le_trans (Nat.cast_le.mpr (card_le_card (union_subset inter_subset_right inter_subset_right))) ht
  have hx : (∑ j ∈ others G i, l j) * (21*D) ≤ ((others G i ∩ T).card : ℝ) * 50 := by
    rw [he,sum_mul]
    exact (sum_le_sum fun j _ => (le_div_iff₀ (by positivity : 0 < 21*D)).mp
      ((hc j).trans (center_rate hd hk j).2)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith [Nat.cast_nonneg (α := ℝ) ((G.neighborFinset i ∩ T).card)]
  unfold Inverse.weight
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne']
  linarith

theorem star_energy (L : Lists n q) (u : Fin q → Sites n → ℝ)
    (hd : 400 ≤ D) (hdeg : ∀ i, (G.degree i:ℝ) ≤ D) (hk : ∀ i, 11/25 ≤ K i)
    (ht : T ⊆ G.neighborFinset v) (hp : 0 ≤ P)
    (hz : ∀ l : Fin n → ℝ, (∀ i, 0 ≤ l i) → (∀ i, l i ≤ 1/(D*K i-1)) →
      (∀ i ∉ T, l i = 0) → EmptySet.ψ (∑ i, l i) (HC.Z G l-1) ≤ P) :
    let Q := HC.Gen.Q G (activity D K L) u
    Inverse.loss Q v T ^ 2 ≤ Q v v * (1/(D*K v-1)*P) *
      Inverse.energy Q (fun i => G.neighborFinset i) D T := by
  have hD : 0 < D := by linarith
  have hN (i) : ((G.neighborFinset i).card : ℝ) ≤ D := by
    simpa using hdeg i
  have hT : (T.card:ℝ) ≤ D := (Nat.cast_le.mpr (card_le_card ht)).trans (hN v)
  have hc (c : Fin q) (i) : activity D K L c i ≤ 1/(D*K i-1) := by
    unfold activity
    split
    · exact le_rfl
    exact (center_rate hd hk i).1
  let γ := Inverse.weight (fun i => G.neighborFinset i) D T
  have hg (i) : 0 ≤ γ i :=
    le_trans (by norm_num : (0:ℝ) ≤ 1/2) (Inverse.weight_half_le hD hN i T)
  refine Gen.star G _ u ht (act_nonneg hd hk L) (fun c => hc c v) (center_rate hd hk v).1 hp hg ?_
  intro c
  have h0 := act_nonneg hd hk L c
  apply exterior_bound G _ _ γ h0
  intro E _
  let l := inside G (activity D K L c) T E
  have hl : ∀ i, 0 ≤ l i := inside_nonneg G _ h0 T E
  have hc' (i) : l i ≤ 1/(D*K i-1) := (inside_le G _ h0 T E i).trans (hc c i)
  have hz' (i) (hi : i ∉ T) : l i = 0 := inside_out G _ hi E
  have hrate := star_rate G hd hk hT l hc' hz'
  refine (Gen.empty G l (fun S => u c (E ∪ S)) γ hl
    (fun i => (hrate i).1) (fun i => (hrate i).2)).trans ?_
  apply mul_le_mul_of_nonneg_right (hz l hl hc' hz')
  exact sum_nonneg fun I _ => mul_nonneg (wt_nonneg G l hl I)
    (add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (hg i)
      (sum_nonneg fun j _ => mixed_nonneg (fun S => u c (E ∪ S)) i j I)))

open Inverse

private lemma normalized {x a : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) :
    ∃ y ∈ Set.Icc (0:ℝ) 1, x = a*y := by
  rcases (hx.trans ha).eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero]; linarith⟩
  exact ⟨x/a,⟨div_nonneg hx h.le,(div_le_one h).mpr ha⟩,(mul_div_cancel₀ _ h.ne').symm⟩

theorem star_parameters (hk : ∀ i, Scalar.r ≤ K i) (hT : T.Nonempty) :
    ∃ y p z : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ p ∈ Set.Icc (0:ℝ) 1 ∧ z ∈ Set.Icc (0:ℝ) 1 ∧
      (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i) = T.card * y ∧
      (∑ i ∈ T, Scalar.r / K i) = T.card * p ∧
      (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i * (Scalar.r / K i)) =
        T.card * (y*z) := by
  let d := localDegree (fun j => G.neighborFinset j) T
  let t (i) := Scalar.r / K i
  have hd (i) : 0 ≤ d i ∧ d i ≤ 1 := by
    unfold d localDegree
    exact ⟨by positivity,(div_le_one (by exact_mod_cast card_pos.mpr hT)).mpr
      (Nat.cast_le.mpr (card_le_card inter_subset_right))⟩
  have ht (i) : 0 ≤ t i ∧ t i ≤ 1 := Scalar.size_ratio (hk i)
  obtain ⟨y,hy,dy⟩ := normalized (sum_nonneg (s := T) fun i _ => (hd i).1)
    ((sum_le_sum fun i _ => (hd i).2).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one]))
  obtain ⟨p,hp,dp⟩ := normalized (sum_nonneg (s := T) fun i _ => (ht i).1)
    ((sum_le_sum fun i _ => (ht i).2).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one]))
  obtain ⟨z,hz,dz⟩ := normalized (sum_nonneg (s := T) fun i _ => mul_nonneg (hd i).1 (ht i).1)
    (sum_le_sum fun i _ => mul_le_of_le_one_right (hd i).1 (ht i).2)
  rw [dy,mul_assoc] at dz
  exact ⟨y,p,z,hy,hp,hz,dy,dp,dz⟩

/-- Combining the center palette estimate and fiber partition-function
estimate discharges every star for every choice of Poisson solutions.
Neither estimate depends on the right hand side H. -/
theorem star (L : Lists n q) {H : Fin n → ℝ}
    (hd : 400 ≤ D) (hdeg : ∀ i, (G.degree i:ℝ) ≤ D) (hk : ∀ i, Scalar.r ≤ K i)
    (he : ∀ v T, T ⊆ G.neighborFinset v → T.Nonempty →
      ∀ y p z : ℝ, y ∈ Set.Icc (0:ℝ) 1 → p ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
      (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i) = T.card * y →
      (∑ i ∈ T, Scalar.r / K i) = T.card * p →
      (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i * (Scalar.r / K i)) =
        T.card * (y*z) →
      Scalar.L (T.card/D) y z ≤ K v + Scalar.tol)
    (hz : ∀ T : Sites n, (T.card : ℝ) ≤ D → T.Nonempty →
      ∀ y p z : ℝ, y ∈ Set.Icc (0:ℝ) 1 → p ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
      (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i) = T.card * y →
      (∑ i ∈ T, Scalar.r / K i) = T.card * p →
      (∑ i ∈ T, localDegree (fun j => G.neighborFinset j) T i * (Scalar.r / K i)) =
        T.card * (y*z) →
      ∀ l : Fin n → ℝ, (∀ i, 0 ≤ l i) → (∀ i, l i ≤ 1/(D*K i-1)) →
      (∀ i ∉ T, l i = 0) → EmptySet.ψ (∑ i, l i) (HC.Z G l-1) ≤
        Scalar.avoid (T.card/D) y p z + Scalar.tol) :
    Star G L D K H := by
  intro u _ v T ht hn
  have hsub : T ⊆ G.neighborFinset v :=
    ht.trans (Gen.support G _ u (act_nonneg hd hk L) v)
  have hT : (T.card:ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (by simpa using hdeg v)
  obtain ⟨y,p,z,hy,hp,hz',dy,dp,dz⟩ := star_parameters G hk hn
  have hL := he v T hsub hn y p z hy hp hz' dy dp dz
  have hψ := hz T hT hn y p z hy hp hz' dy dp dz
  let P := Scalar.avoid (T.card/D) y p z + Scalar.tol
  have hP : 0 ≤ P := by
    simpa using hψ (fun _ => 0) (fun _ => le_rfl) (fun i => (center_rate hd hk i).1)
      (fun _ _ => rfl)
  have hv : 0 < D*K v-1 := by
    have h : 11/25 ≤ K v := hk v
    nlinarith
  refine ⟨1/(D*K v-1)*P,y,p,z,hy,hp,hz',dy,dp,dz,hL,by positivity,
    star_energy G L u hd hdeg hk hsub hP hψ,?_⟩
  exact le_of_eq (by rw [mul_right_comm,div_mul_cancel₀ _ hv.ne',one_mul])

end CountingColoring.Cavity
