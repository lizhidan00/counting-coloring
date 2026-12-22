module

public import CountingColoring.CavityBootstrap

/-! A uniform bound for the mean change of any unit test after a
single cavity deletion and an arbitrary initial segment of its bans. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Sphere Transport
variable {n q D : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {L : Lists n q} {c : Fin q} {U B : Sites n} {i j : Fin n} {C : ℝ}
    {g : Coloring n q → ℝ}

theorem Reach.ban_shift (h : Reach G L c U B) (hi : i ∈ B)
    (hD : 400 ≤ D) (hq : 36*D ≤ 25*q) (hC : 1 ≤ C) (hd : ∀ i, G.degree i ≤ D)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hyp : Below D q (10*C) (size G+1)) (hg : UnitTest g)
    (T : Sites n) (hT : T ⊆ neighbors G B i)
    (he : ∀ j ∈ T, earlier T j = earlier (neighbors G B i) j) :
    |avg (Color.states G L c (U.erase i) (B.erase i \ T)) g -
      avg (Color.states G L c (U.erase i) (B.erase i)) g| ≤ 30*C := by
  have hq' : D < q := by omega
  let F (P : Sites n) := Color.states G L c (U.erase i) (B.erase i \ P)
  have hv := h.live hd hq' hs hi
  rw [Color.pin G L c (h.sub.1 hi) hi (mem_filter.mp (h.sub.2 hi)).2] at hv
  have hf (P : Sites n) (hp : P ⊆ T) : (F P).Nonempty := by
    obtain ⟨σ,hσ⟩ := hv
    obtain ⟨hl,ha,hm⟩ := (Color.mem_states G L c).mp hσ
    exact ⟨σ,(Color.mem_states G L c).mpr ⟨hl,ha,fun j hj e =>
      sdiff_subset_sdiff Subset.rfl (hp.trans hT) (hm _ hj e)⟩⟩
  have hw : ∀ σ : Coloring n q, 0 < Color.unitW σ := fun _ => zero_lt_one
  have ht := (bans F T Color.unitW g (Color.uses c) hw hf (by
    intro P _ v hv _
    obtain ⟨ha,hv⟩ := (mem_neighbors G).mp (hT hv)
    unfold F
    rw [sdiff_insert]
    exact Color.remove G L c _ _ (mem_erase.mpr ⟨ha.ne',h.sub.1 hv⟩))).2
  dsimp only at ht
  have h0 : F ∅ = Color.states G L c (U.erase i) (B.erase i) := by simp [F]
  rw [← h0,← mean_eq,← mean_eq]
  change |mean (F T) Color.unitW g - _| ≤ _
  rw [ht,sub_right_comm,sub_self,zero_sub,abs_neg]
  have hc : T.card ≤ D := by
    apply le_trans _ (hd i)
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card (hT.trans inter_subset_left)
  refine le_trans (sum_bound hD hq (C := 10*C) (by linarith) T hc
    (fun j => freq (F (earlier T j)) Color.unitW (Color.uses c j))
    (fun j => Cavity.resp (F (earlier T j)) Color.unitW g (Color.uses c j)) ?_ ?_) (by linarith)
  · intro v hv
    rw [he v hv]
    have hx := h.pin hi (hT hv)
    exact ⟨div_nonneg (mass_nonneg _ (fun j => (hw j).le)) (mass_nonneg _ (fun j => (hw j).le)),
      hx.prob hd hq' hs (next_mem G (hT hv))⟩
  intro v hv
  rw [he v hv]
  have hx := h.pin hi (hT hv)
  have hl : Lost G (U.erase i) := ⟨i,notMem_erase _ _,v,((mem_neighbors G).mp (hT hv)).1⟩
  exact hx.response (next_mem G (hT hv)) hyp (Nat.lt_succ_of_lt hl.lt) hd hq' hs hg

theorem Reach.mean_shift (h : Reach G L c U B) (hi : i ∈ B) (_hj : j ∈ neighbors G B i)
    (hD : 400 ≤ D) (hq : 36*D ≤ 25*q) (hC : 1 ≤ C) (hd : ∀ i, G.degree i ≤ D)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hyp : Below D q (10*C) (size G+1)) (hg : UnitTest g) :
    |avg (Color.states G L c (U.erase i) (next B (neighbors G B i) i j)) g -
      avg (Color.states G L c U B) g| ≤ 70*C := by
  have hb := h.ban_shift hi hD hq hC hd hs hyp hg
  have h₁ := hb (neighbors G B i) Subset.rfl (fun _ _ => rfl)
  have h₂ := hb (earlier (neighbors G B i) j) (filter_subset _ _) (by
    intro v hv
    ext u
    simp only [earlier,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (mem_filter.mp hv).2⟩,h.2⟩⟩)
  have hm : size (residual G Uᶜ) ≤ size G :=
    sum_le_sum fun v _ => (Nat.le_add_right _ _).trans (deg G Uᶜ v)
  have hr := h.response hi hyp (Nat.lt_succ_of_le hm) hd (by omega) hs hg
  rw [Color.s,Cavity.resp,Color.pin G L c (h.sub.1 hi) hi (mem_filter.mp (h.sub.2 hi)).2,
    mean_eq,mean_eq] at hr
  unfold next
  rw [abs_le] at hr h₁ h₂ ⊢
  constructor <;> linarith

theorem Reach.pin_shift (h : Reach G L c U B) (hi : i ∈ B) (hj : j ∈ neighbors G B i)
    (hD : 400 ≤ D) (hq : 36*D ≤ 25*q) (hC : 1 ≤ C) (hd : ∀ i, G.degree i ≤ D)
    (hs : ∀ i, G.degree i + (q-D) ≤ (L i).card)
    (hyp : Below D q (10*C) (size G+1)) (hg : UnitTest g) :
    |avg (Color.states G L c U B) g -
      avg (Color.states G L c (U.erase i) (next B (neighbors G B i) i j)) g| ≤ 100*C := by
  rw [abs_sub_comm]
  exact (h.mean_shift hi hj hD hq hC hd hs hyp hg).trans (by linarith)

end CountingColoring.Cavity
