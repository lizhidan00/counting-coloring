module

public import CountingColoring.CavityHard

/-!
# Coloring-side realization of a cavity step

We use the queried color c as the anchor at each deleted vertex. The
remaining sites form U, and only vertices in B may use c. This keeps one
test function on the ambient tuples throughout. Its normalized shift u
includes the cost of anchoring. No approximation is made in the equations.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity.Color
open Finset Sphere
variable {n q : ℕ} (G : SimpleGraph (Fin n)) (L : Lists n q) (c : Fin q)

def states (U B : Sites n) : Finset (Coloring n q) := by
  classical
  exact univ.filter fun σ => LegalOn G L U σ ∧ (∀ j ∉ U, σ j = c) ∧ ∀ j ∈ U, σ j = c → j ∈ B

@[simp] theorem mem_states {U B : Sites n} {σ : Coloring n q} :
    σ ∈ states G L c U B ↔ LegalOn G L U σ ∧ (∀ j ∉ U, σ j = c) ∧ ∀ j ∈ U, σ j = c → j ∈ B := by
  classical
  simp [states]

def allows (L : Lists n q) (c : Fin q) := univ.filter fun i => c ∈ L i

theorem start : states G L c univ (allows L c) = solutions G L := by
  ext σ
  rw [mem_states,mem_solutions]
  refine ⟨And.left,fun h => ⟨h,by simp,?_⟩⟩
  intro j hj he
  exact mem_filter.mpr ⟨hj,he ▸ h.1 j hj⟩

def uses (c : Fin q) (i : Fin n) (σ : Coloring n q) := σ i = c

theorem remove (U B : Sites n) {i : Fin n} (hi : i ∈ U) :
    states G L c U (B.erase i) = miss (states G L c U B) (uses c i) := by
  ext σ
  rw [mem_miss,mem_states,mem_states]
  constructor
  · rintro ⟨h,a,b⟩
    exact ⟨⟨h,a,fun j hj he => mem_of_mem_erase (b _ hj he)⟩,
      fun he => notMem_erase _ _ (b _ hi he)⟩
  rintro ⟨⟨h,a,b⟩,hn⟩
  exact ⟨h,a,fun j hj he => mem_erase.mpr ⟨by rintro rfl; exact hn he,b _ hj he⟩⟩

def unitW (_ : Coloring n q) : ℝ := 1
def p (U B : Sites n) (i : Fin n) := freq (states G L c U B) unitW (uses c i)
def s (g : Coloring n q → ℝ) (U B : Sites n) (i : Fin n) :=
  resp (states G L c U B) unitW g (uses c i)
def x (D : ℝ) (U B : Sites n) (i : Fin n) := √(D * p G L c U B i)

def k (D : ℝ) (U B : Sites n) (i : Fin n) :=
  mass (states G L c U B) unitW / (D * mass (states G L c (U.erase i) (B.erase i)) unitW)

def u (g : Coloring n q → ℝ) (U B : Sites n) (i : Fin n) :=
  mean (states G L c U B) unitW g - mean (states G L c (U.erase i) (B.erase i)) unitW g

theorem x_prob {D : ℝ} (hd : 400 ≤ D) (U B : Sites n) (i : Fin n) :
    prob D (x G L c D U B i) = p G L c U B i := by
  have hD : 0 < D := by linarith
  have hn : ∀ σ : Coloring n q, 0 ≤ unitW σ := fun _ => zero_le_one
  have hp : 0 ≤ p G L c U B i := div_nonneg (mass_nonneg _ hn) (mass_nonneg _ hn)
  unfold prob x
  rw [Real.sq_sqrt (by positivity),mul_div_cancel_left₀ _ hD.ne']

variable [DecidableRel G.Adj] {U B : Sites n} {i : Fin n}

theorem pin (hi : i ∈ U) (hb : i ∈ B) (hc : c ∈ L i) :
    hit (states G L c U B) (uses c i) =
      states G L c (U.erase i) (B.erase i \ neighbors G B i) := by
  ext σ
  rw [mem_hit,mem_states,mem_states]
  constructor
  · rintro ⟨⟨⟨h,m⟩,a,b⟩,he⟩
    refine ⟨⟨fun j hj => h _ (mem_of_mem_erase hj),
      fun j hj l hl => m _ (mem_of_mem_erase hj) _ (mem_of_mem_erase hl)⟩,?_,?_⟩
    · intro j hj
      by_cases eq : j = i
      · subst j; exact he
      exact a _ (fun h => hj (mem_erase.mpr ⟨eq,h⟩))
    intro j hj e
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,b _ hj e⟩,fun hn => ?_⟩
    exact m _ hi _ hj ((mem_neighbors G).mp hn).1 (Eq.trans he e.symm)
  rintro ⟨⟨h,m⟩,a,b⟩
  have he := a i (notMem_erase _ _)
  have neq (j) (hj : j ∈ U) (adj : G.Adj i j) : σ i ≠ σ j := by
    intro eq
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (b _ (mem_erase.mpr ⟨adj.ne',hj⟩) (eq.symm.trans he))
    exact hn ((mem_neighbors G).mpr ⟨adj,mem_of_mem_erase hm⟩)
  refine ⟨⟨⟨?_,?_⟩,fun j hj => a j (fun h => hj (mem_of_mem_erase h)),?_⟩,he⟩
  · intro j hj
    by_cases hji : j = i
    · subst j; exact he.symm ▸ hc
    exact h _ (mem_erase.mpr ⟨hji,hj⟩)
  · intro j hj l hl ha
    by_cases hji : j = i
    · subst j; exact neq _ hl ha
    by_cases hli : l = i
    · subst l; exact (neq _ hj ha.symm).symm
    exact m _ (mem_erase.mpr ⟨hji,hj⟩) _ (mem_erase.mpr ⟨hli,hl⟩) ha
  · intro j hj e
    by_cases hji : j = i
    · subst j; exact hb
    exact mem_of_mem_erase (mem_sdiff.mp (b _ (mem_erase.mpr ⟨hji,hj⟩) e)).1

theorem step {D : ℝ} (hd : 400 ≤ D) (g : Coloring n q → ℝ)
    (hB : B ⊆ U) (hb : i ∈ B) (hc : c ∈ L i)
    (hne : (hit (states G L c U B) (uses c i)).Nonempty) :
    let S := neighbors G B i
    let X := fun j => x G L c D (U.erase i) (next B S i j) j
    let r := fun j => s G L c g (U.erase i) (next B S i j) j
    x G L c D U B i = update D (k G L c D U B i) S X ∧
    s G L c g U B i = -u G L c g U B i - ∑ j ∈ S, odds D (X j)*r j := by
  intro S X r
  let F (P : Sites n) := states G L c (U.erase i) (B.erase i \ P)
  have he : F S = hit (states G L c U B) (uses c i) := (pin G L c (hB hb) hb hc).symm
  have hz : F ∅ = states G L c (U.erase i) (B.erase i) := by simp [F]
  have hf : ∀ P ⊆ S, (F P).Nonempty := by
    intro P hp
    rw [← he] at hne
    obtain ⟨σ,hσ⟩ := hne
    obtain ⟨hs,ha,hm⟩ := (mem_states G L c).mp hσ
    exact ⟨σ,(mem_states G L c).mpr ⟨hs,ha,fun j hj e =>
      sdiff_subset_sdiff Subset.rfl hp (hm _ hj e)⟩⟩
  have hw : ∀ σ : Coloring n q, 0 < unitW σ := fun _ => zero_lt_one
  have h := bans F S unitW g (uses c) hw hf (by
    intro P _ j hj _
    obtain ⟨ha,hj⟩ := (mem_neighbors G).mp hj
    unfold F
    rw [sdiff_insert]
    exact remove G L c _ _ (mem_erase.mpr ⟨ha.ne',hB hj⟩))
  have hp : mass (F S) unitW = mass (F ∅) unitW * avoid D S X := by
    unfold avoid X
    simp_rw [x_prob G L c hd]
    exact h.1
  have ht : mean (F S) unitW g = mean (F ∅) unitW g - ∑ j ∈ S, odds D (X j)*r j := by
    unfold odds X
    simp_rw [x_prob G L c hd]
    exact h.2
  constructor
  · have hD : 0 < D := by linarith
    have hF := mass_pos (hf ∅ (empty_subset _)) hw
    unfold x p freq update k
    rw [← he,← hz,hp,div_div_eq_mul_div]
    congr 1
    ring
  · unfold s resp u
    rw [← he,← hz,ht]
    ring

end CountingColoring.Cavity.Color
