module

public import CountingColoring.CavitySupport

/-! A common projection for two laws separated by a cavity step. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Moments
variable {n q D m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i j v : Fin n} {C : ℝ}
    {g : Coloring n q → ℝ} {P : Sites n} {x y : Coloring n q}

def projection (G : SimpleGraph (Fin n)) (L : Lists n q) (c : Fin q) (U B P : Sites n)
    (g : Coloring n q → ℝ) (x : Coloring n q) :=
  avg (listWorld (residual G Uᶜ) (restricted L c U B) (Uᶜ ∪ P) x) g

omit [DecidableRel G.Adj] in
theorem projection_eq (P : Sites n) (g : Coloring n q → ℝ)
    (hx : x ∈ Color.states G L c U B) :
    Cavity.projection G L c U B P g x = conditional (Color.states G L c U B) g P x := by
  rw [states_as_fiber] at hx ⊢
  obtain ⟨hx,he⟩ := (mem_fiber _ _).mp hx
  rw [Cavity.projection,conditional,listWorld_eq _ hx]
  apply congrArg (fun s => avg s g)
  ext y
  rw [mem_fiber,mem_fiber,mem_fiber]
  constructor
  · exact fun h => ⟨⟨h.1,fun i hi => (h.2 _ (mem_union_left _ hi)).trans (he _ hi)⟩,
      fun i hi => h.2 _ (mem_union_right _ hi)⟩
  rintro ⟨⟨hy,ha⟩,hb⟩
  refine ⟨hy,?_⟩
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · exact (ha _ hi).trans (he _ hi).symm
  exact hb _ hi

omit [DecidableRel G.Adj] in
theorem listWorld_congr {H : SimpleGraph (Fin n)} {L' : Lists n q}
    (hp : ∀ j ∉ P, ∀ i, G.Adj i j ↔ H.Adj i j) (hl : ∀ j ∉ P, L j = L' j)
    (x : Coloring n q) : listWorld G L P x = listWorld H L' P x := by
  have he (i j : Fin n) (h : i ∉ P ∨ j ∉ P) : G.Adj i j ↔ H.Adj i j := by
    rcases h with hi|hj
    · exact ⟨fun h => ((hp i hi j).mp h.symm).symm,fun h => ((hp i hi j).mpr h.symm).symm⟩
    exact hp j hj i
  ext y
  rw [listWorld,listWorld,mem_filter,mem_filter,mem_world,mem_world]
  constructor
  · exact fun h => ⟨⟨h.1.1,fun i j adj hh => h.1.2 _ _ ((he i j hh).mpr adj) hh⟩,
      fun j hj => by rw [← hl j hj]; exact h.2 j hj⟩
  exact fun h => ⟨⟨h.1.1,fun i j adj hh => h.1.2 _ _ ((he i j hh).mp adj) hh⟩,
    fun j hj => by rw [hl j hj]; exact h.2 j hj⟩

/-- The change affects only edges and lists internal to P. Thus both
projections coincide on the entire product, despite differing supports. -/
theorem shared (hi : i ∈ P) (hn : G.neighborFinset i ⊆ P)
    (L : Lists n q) (c : Fin q) (U B : Sites n) (j : Fin n) (g : Coloring n q → ℝ) :
    Cavity.projection G L c U B P g =
      Cavity.projection G L c (U.erase i) (next B (neighbors G B i) i j) P g := by
  have he : (U.erase i)ᶜ ∪ P = Uᶜ ∪ P := by
    ext a
    by_cases hai : a = i
    · subst a; simp [hi]
    simp [hai]
  have nn (v : Fin n) (hv : v ∉ Uᶜ ∪ P) : ¬G.Adj i v :=
    fun adj => hv (mem_union_right _ (hn ((G.mem_neighborFinset i v).mpr adj)))
  have neq (v : Fin n) (hv : v ∉ Uᶜ ∪ P) : v ≠ i :=
    fun h => hv (mem_union_right _ (h.symm ▸ hi))
  funext x
  rw [Cavity.projection,Cavity.projection,he]
  apply congrArg (fun s => avg s g)
  apply listWorld_congr
  · intro v hv a
    by_cases ha : a = i
    · subst a; simp [Transport.residual,nn v hv]
    simp [Transport.residual,ha,neq v hv]
  intro v hv
  have hmiss : v ∉ earlier (neighbors G B i) j :=
    fun hh => nn v hv (((mem_neighbors G).mp (mem_filter.mp hh).1).1)
  simp [restricted,next,hmiss,neq v hv]

theorem Reach.projection_lip (h : Reach G L c U B) (hd : ∀ i,G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hc : 0 ≤ C)
    (hb : Below D q C (size G+1)) (hg : UnitTest g) (P : Sites n)
    (hxy : DiffAt i x y) :
    |Cavity.projection G L c U B P g x - Cavity.projection G L c U B P g y| ≤ 2*C :=
  hb.project (Nat.lt_succ_of_le (size_residual G Uᶜ)) hc
    (fun i => (residual_deg G Uᶜ i).trans (hd i)) hq (h.slack hd hq hs) _ hg hxy

omit [DecidableRel G.Adj] in
theorem projection_avg (G : SimpleGraph (Fin n)) (L : Lists n q) (c : Fin q)
    (U B P : Sites n) (g : Coloring n q → ℝ) :
    avg (Color.states G L c U B) (Cavity.projection G L c U B P g) =
      avg (Color.states G L c U B) g :=
  (avg_congr (fun _ hx => projection_eq P g hx)).trans (conditional_avg _ _ _)

omit [DecidableRel G.Adj] in
theorem cov_projection {f : Coloring n q → ℝ} (hf : Moments.Local (Color.states G L c U B) P f)
    (g : Coloring n q → ℝ) :
    cov (Color.states G L c U B) (Cavity.projection G L c U B P g) f =
      cov (Color.states G L c U B) g f := by
  rw [cov,cov,projection_avg]
  congr 1
  have he := project _ g P hf
  simp_rw [mul_comm (f _)] at he
  exact (avg_congr fun _ hx => congrArg (· * _) (projection_eq P g hx)).trans he

def centeredMoment (s : Finset (Coloring n q)) (g : Coloring n q → ℝ) (k : ℕ) :=
  avg s (fun x => (g x - avg s g)^k)

theorem Reach.projected (h : Reach G L c U B)
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hc : 0 ≤ C)
    (hb : Below D q C (size G+1)) (hg : UnitTest g) (P : Sites n) :
    let s := Color.states G L c U B
    let F := Cavity.projection G L c U B P g
    centeredMoment s F 2 ≤ P.card * (2*C)^2 ∧
    centeredMoment s F 4 ≤ 4*(P.card:ℝ)^2 * (2*C)^4 := by
  intro s F
  have he (k : ℕ) :
      centeredMoment s F k = avg s (fun x => centered s g P x ^ k) := by
    unfold centeredMoment F s
    rw [projection_avg]
    exact avg_congr fun x hx => by rw [projection_eq P g hx,centered]
  rw [he,he]
  exact h.moments hd hq hs hc hb hg P

theorem Reach.ne (h : Reach G L c U B) (hd : ∀ i,G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) : (Color.states G L c U B).Nonempty := by
  have slack (i) : (residual G Uᶜ).degree i < (restricted L c U B i).card := by
    have := h.slack hd hq hs i; omega
  obtain ⟨z,hz⟩ := solutions_nonempty _ _ slack
  exact ⟨_,(anchor_iff z).mp hz⟩

theorem Reach.meanK_lower (h : Reach G L c U B) (hd : ∀ i,G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hv : v ∈ U) :
    ((q-D:ℕ):ℝ) ≤ meanK G L c U B v :=
  (avg_const (h.ne hd hq hs) _).symm.le.trans
    (avg_mono fun x _ => h.avail_lower hd hq hs hv x)

end CountingColoring.Cavity
