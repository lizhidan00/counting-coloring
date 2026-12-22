module

public import CountingColoring.CavityGraph
public import CountingColoring.TransportLists

/-! Absorb a reachable color cavity into a list instance of the same
ambient size. The deleted vertices are isolated. Their lists are full,
and a test is evaluated after restoring their common anchor. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Separation
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i : Fin n}

def restricted (L : Lists n q) (c : Fin q) (U B : Sites n) : Lists n q :=
  fun i => if i ∈ U then (if i ∈ B then L i else (L i).erase c) else univ

/-- A surviving vertex which has lost an allowed color has also lost
at least one neighbor. -/
theorem Reach.lost (h : Reach G L c U B) (hi : i ∈ U) (hb : i ∉ B) (hc : c ∈ L i) :
    (G.neighborFinset i ∩ Uᶜ).Nonempty := by
  induction h with
  | start => exact False.elim (hb (mem_filter.mpr ⟨mem_univ _,hc⟩))
  | @pin U B j k h hj hk ih =>
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    by_cases hprev : i ∈ B
    · have he : i ∈ earlier (neighbors G B j) k := by
        by_contra hn
        exact hb (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hprev⟩,hn⟩)
      have ha := ((mem_neighbors G).mp (mem_filter.mp he).1).1
      exact ⟨j,mem_inter.mpr ⟨(G.mem_neighborFinset i j).mpr ha.symm,
        mem_compl.mpr (notMem_erase _ _)⟩⟩
    obtain ⟨v,hv⟩ := ih hi' hprev
    obtain ⟨hg,hu⟩ := mem_inter.mp hv
    exact ⟨v,mem_inter.mpr ⟨hg,mem_compl.mpr (fun hv' =>
      mem_compl.mp hu (mem_of_mem_erase hv'))⟩⟩

theorem Reach.slack (h : Reach G L c U B) (hd : ∀ i,G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (i : Fin n) :
    (residual G Uᶜ).degree i + (q-D) ≤ (restricted L c U B i).card := by
  have hdeg := deg G Uᶜ i
  have hsl := hs i
  have hdi := hd i
  unfold restricted
  by_cases hi : i ∈ U
  · rw [ite_eq_left hi]
    split
    · omega
    rename_i hb
    by_cases hc : c ∈ L i
    · have hp := card_pos.mpr (h.lost hi hb hc)
      rw [card_erase_of_mem hc]
      omega
    rw [erase_eq_of_notMem hc]
    omega
  rw [ite_eq_right hi,card_fin]
  omega

theorem Reach.allowed (h : Reach G L c U B) (hi : i ∈ B) :
    c ∈ restricted L c U B i := by
  simp only [restricted,ite_eq_left (h.sub.1 hi),ite_eq_left hi]
  exact (mem_filter.mp (h.sub.2 hi)).2

omit [DecidableRel G.Adj] in
theorem anchor_eq (U : Sites n) (c : Fin q) (x : Coloring n q) {i : Fin n} (hi : i ∈ U) :
    splice Uᶜ (fun _ => c) x i = x i := ite_eq_right (by simpa using hi)

omit [DecidableRel G.Adj] in
theorem mem_residual (x : Coloring n q) :
    x ∈ solutions (residual G Uᶜ) (restricted L c U B) ↔
      LegalOn G L U x ∧ ∀ j ∈ U, x j = c → j ∈ B := by
  rw [mem_solutions]
  constructor
  · rintro ⟨hl,hp⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j hj
      have hm := hl j (mem_univ _)
      rw [restricted,ite_eq_left hj] at hm
      split at hm
      · exact hm
      exact mem_of_mem_erase hm
    · intro j hj k hk adj
      exact hp _ (mem_univ _) _ (mem_univ _) ⟨adj,by simpa using hj,by simpa using hk⟩
    intro j hj he
    have hm := hl j (mem_univ _)
    by_contra hn
    simp [restricted,hj,hn,he] at hm
  rintro ⟨⟨hl,hp⟩,hb⟩
  constructor
  · intro j _
    unfold restricted
    split
    · rename_i hj
      split
      · exact hl _ hj
      rename_i hn
      exact mem_erase.mpr ⟨fun he => hn (hb _ hj he),hl _ hj⟩
    exact mem_univ _
  intro j _ k _ adj
  exact hp _ (by simpa using adj.2.1) _ (by simpa using adj.2.2) adj.1

omit [DecidableRel G.Adj] in
theorem anchor_iff (x : Coloring n q) :
    x ∈ solutions (residual G Uᶜ) (restricted L c U B) ↔
      splice Uᶜ (fun _ => c) x ∈ Color.states G L c U B := by
  rw [mem_residual,Color.mem_states]
  constructor
  · rintro ⟨⟨hl,hp⟩,hb⟩
    refine ⟨⟨fun j hj => by rw [anchor_eq U c x hj]; exact hl _ hj,?_⟩,?_,?_⟩
    · intro j hj k hk adj
      rw [anchor_eq _ _ _ hj,anchor_eq _ _ _ hk]
      exact hp _ hj _ hk adj
    · intro j hj
      exact ite_eq_left (mem_compl.mpr hj)
    intro j hj
    rw [anchor_eq _ _ _ hj]
    exact hb j hj
  rintro ⟨⟨hl,hp⟩,_,hb⟩
  refine ⟨⟨fun j hj => by simpa only [anchor_eq U c x hj] using hl _ hj,?_⟩,?_⟩
  · intro j hj k hk adj
    simpa only [anchor_eq U c x hj,anchor_eq U c x hk] using hp _ hj _ hk adj
  intro j hj
  simpa only [anchor_eq U c x hj] using hb j hj

theorem Reach.live (h : Reach G L c U B) (hd : ∀ i,G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hi : i ∈ B) :
    (hit (Color.states G L c U B) (Color.uses c i)).Nonempty := by
  have step : LegalOn (residual G Uᶜ) (restricted L c U B) {i} (fun _ => c) := by
    refine ⟨fun j hj => by rw [mem_singleton.mp hj]; exact h.allowed hi, ?_⟩
    intro j hj k hk adj
    exact False.elim (adj.ne ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm))
  obtain ⟨x,hx,he⟩ := extend_pins _ _ (fun j => by have := h.slack hd hq hs j; omega)
    _ _ step
  refine ⟨_,mem_hit.mpr ⟨(anchor_iff x).mp ((mem_solutions _ _).mpr hx),?_⟩⟩
  unfold Color.uses
  rw [anchor_eq U c x (h.sub.1 hi)]
  exact he i (mem_singleton_self _)

theorem uniform_mean (s : Finset (Coloring n q)) (f : Coloring n q → ℝ) :
    Sphere.mean s Color.unitW f = avg s f := by
  simp [Sphere.mean,Sphere.mass,Color.unitW,avg]

omit [DecidableRel G.Adj] in
theorem avg_anchor (G : SimpleGraph (Fin n)) (L : Lists n q) (c : Fin q) (U B : Sites n)
    (g : Coloring n q → ℝ) :
    avg (solutions (residual G Uᶜ) (restricted L c U B)) (fun x => g (splice Uᶜ (fun _ => c) x)) =
      avg (Color.states G L c U B) g :=
  avg_restore Uᶜ (fun _ => c) _ _ g anchor_iff (fun _ hx i hi =>
    ((Color.mem_states G L c).mp hx).2.1 i (mem_compl.mp hi))

theorem Reach.resp (h : Reach G L c U B) (hi : i ∈ B) (g : Coloring n q → ℝ) :
    Color.s G L c g U B i =
      avg (pinned (solutions (residual G Uᶜ) (restricted L c U B)) i c)
        (fun x => g (splice Uᶜ (fun _ => c) x)) -
      avg (solutions (residual G Uᶜ) (restricted L c U B)) (fun x => g (splice Uᶜ (fun _ => c) x)) := by
  rw [Color.s,Cavity.resp,uniform_mean,uniform_mean,avg_anchor]
  congr 1
  symm
  apply avg_restore Uᶜ (fun _ => c)
  · intro x
    rw [pinned,mem_filter,mem_hit,anchor_iff,Color.uses,anchor_eq U c x (h.sub.1 hi)]
  exact fun x hx j hj =>
    ((Color.mem_states G L c).mp (mem_hit.mp hx).1).2.1 j (mem_compl.mp hj)

omit [DecidableRel G.Adj] in
theorem states_family (G : SimpleGraph (Fin n)) (L : Lists n q) (c : Fin q) (U B : Sites n) :
    Color.states G L c U B =
      Margins.family (residual G Uᶜ) (restricted L c U B) univ Uᶜ (fun _ => c) ∅ c := by
  ext x
  rw [Color.mem_states, Margins.mem_family, ← mem_solutions,mem_residual]
  simp only [mem_compl,notMem_empty,false_implies,implies_true,and_true]
  tauto

theorem Reach.prob (h : Reach G L c U B) (hd : ∀ i,G.degree i ≤ D) (hq : D < q)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card) (hi : i ∈ B) :
    Color.p G L c U B i ≤ 1 / ((q-D:ℕ):ℝ) := by
  obtain ⟨x,hx⟩ := h.live hd hq hs hi
  obtain ⟨hx,he⟩ := mem_hit.mp hx
  rw [states_family] at hx
  have hm := Margins.marginal_of_witness (by omega : 0 < q-D) i (mem_univ _)
    (by simpa using h.sub.1 hi : i ∉ Uᶜ) (h.slack hd hq hs) le_rfl ⟨x,hx,he⟩
  rw [Color.p,freq,states_family]
  have hhit (s : Finset (Coloring n q)) : hit s (Color.uses c i) = s.filter (fun x => x i = c) :=
    by ext; simp [Color.uses]
  simp only [hhit,Sphere.mass,Color.unitW,sum_const,nsmul_eq_mul,mul_one]
  exact hm.2

end CountingColoring.Cavity
