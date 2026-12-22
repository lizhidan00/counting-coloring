module

public import CountingColoring.CavityLaw

/-! The ideal recursion on actual independent sets. Each parent update
is derived by inserting the vertex after conditioning its neighbors away.
The logarithmic derivative is computed by conditioning a linear statistic.
-/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Sphere
variable {n : ℕ}
abbrev Sites (n : ℕ) := Finset (Fin n)

def next (B S : Sites n) (i j : Fin n) := B.erase i \ earlier S j

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
def neighbors (B : Sites n) (i : Fin n) := G.neighborFinset i ∩ B
@[simp] theorem mem_neighbors {i j : Fin n} {B : Sites n} :
    j ∈ neighbors G B i ↔ G.Adj i j ∧ j ∈ B := by simp [neighbors]

theorem next_mem {i j : Fin n} {B : Sites n} (hj : j ∈ neighbors G B i) :
    j ∈ next B (neighbors G B i) i j := by
  obtain ⟨ha,hb⟩ := (mem_neighbors G).mp hj
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ha.ne',hb⟩, fun h => (mem_filter.mp h).2.false⟩

namespace Ideal
def sets (B : Sites n) : Finset (Sites n) := by
  classical
  exact univ.filter fun I => I ⊆ B ∧ ∀ j ∈ I, ∀ k ∈ I, ¬G.Adj j k

def occurs (i : Fin n) (I : Sites n) := i ∈ I

@[simp] theorem mem_sets {B I : Sites n} :
    I ∈ sets G B ↔ I ⊆ B ∧ ∀ j ∈ I, ∀ k ∈ I, ¬G.Adj j k := by
  classical
  simp [sets]

theorem ne (B : Sites n) : (sets G B).Nonempty := ⟨∅,by simp⟩

theorem remove (B : Sites n) (i : Fin n) :
    sets G (B.erase i) = miss (sets G B) (occurs i) := by
  ext I
  rw [mem_sets,mem_miss,mem_sets]
  constructor
  · exact fun h => ⟨⟨h.1.trans (erase_subset _ _), h.2⟩,fun hi => notMem_erase i B (h.1 hi)⟩
  exact fun h => ⟨fun j hj => mem_erase.mpr ⟨by rintro rfl; exact h.2 hj,h.1.1 hj⟩,h.1.2⟩

theorem occupy {B : Sites n} {i : Fin n} (hi : i ∈ B) :
    hit (sets G B) (occurs i) =
      (sets G (B.erase i \ neighbors G B i)).image (insert i) := by
  ext I
  rw [mem_hit,mem_sets,mem_image]
  constructor
  · rintro ⟨⟨hs,hg⟩,hm⟩
    refine ⟨I.erase i,(mem_sets G).mpr ⟨?_,?_⟩,insert_erase hm⟩
    · intro j hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hji,hs hj⟩,fun h =>
        hg i hm j hj ((mem_neighbors G).mp h).1⟩
    · exact fun j hj k hk => hg j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
  rintro ⟨J,hJ,rfl⟩
  obtain ⟨hs,hg⟩ := (mem_sets G).mp hJ
  have sub : J ⊆ B := fun j hj => mem_of_mem_erase (mem_sdiff.mp (hs hj)).1
  have no (j) (hj : j ∈ J) : ¬G.Adj i j :=
    fun ha => (mem_sdiff.mp (hs hj)).2 ((mem_neighbors G).mpr ⟨ha,sub hj⟩)
  refine ⟨⟨insert_subset hi sub,?_⟩,mem_insert_self _ _⟩
  intro j hj k hk a
  rcases mem_insert.mp hj with rfl | hj₁
  · rcases mem_insert.mp hk with rfl | hk
    · exact a.ne rfl
    exact no _ hk a
  rcases mem_insert.mp hk with rfl | hk
  · exact no _ hj₁ a.symm
  exact hg j hj₁ k hk a

def weight (D : ℝ) (K : Fin n → ℝ) (I : Sites n) := ∏ j ∈ I, 1 / (D*K j-1)
def test (H : Fin n → ℝ) (I : Sites n) := ∑ j ∈ I, -H j

variable {D : ℝ} {K H : Fin n → ℝ}
theorem weight_pos (hd : 400 ≤ D) (hk : ∀ j, 11/25 ≤ K j) (I : Sites n) :
    0 < weight D K I := prod_pos fun j _ => one_div_pos.mpr (by nlinarith [hk j])

theorem insert_mass (hd : 400 ≤ D) (hk : ∀ j, 11/25 ≤ K j)
    (H : Fin n → ℝ) {B : Sites n} {i : Fin n} (hi : i ∈ B) :
    let F := sets G (B.erase i \ neighbors G B i)
    let J := hit (sets G B) (occurs i)
    mass J (weight D K) = (1/(D*K i-1)) * mass F (weight D K) ∧
    mean J (weight D K) (test H) = -H i + mean F (weight D K) (test H) := by
  intro F J
  have hn (I) (hI : I ∈ F) : i ∉ I := fun hi' =>
    notMem_erase i B (mem_sdiff.mp (((mem_sets G).mp hI).1 hi')).1
  have inj : Set.InjOn (insert i) (F : Set (Sites n)) := by
    intro A ha B hb h
    simpa [erase_insert (hn A ha),erase_insert (hn B hb)] using
      congrArg (fun I : Sites n => I.erase i) h
  have he : mass J (weight D K) = (1/(D*K i-1)) * mass F (weight D K) := by
    unfold J mass
    rw [occupy G hi, sum_image inj,mul_sum]
    exact sum_congr rfl fun I hI => prod_insert (hn I hI)
  refine ⟨he,?_⟩
  have ha : 0 < D*K i-1 := by nlinarith [hk i]
  have hp : 0 < mass F (weight D K) := mass_pos (ne G _) (weight_pos hd hk)
  have hm : mass J (weight D K * test H) =
      (1/(D*K i-1)) * (-H i * mass F (weight D K) + mass F (weight D K * test H)) := by
    unfold J mass
    rw [occupy G hi,sum_image inj,mul_sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro I hI
    simp only [Pi.mul_apply,weight,test,prod_insert (hn I hI),sum_insert (hn I hI)]
    ring
  rw [mean,mean,he,hm]
  field_simp

def π (D : ℝ) (K : Fin n → ℝ) (B : Sites n) (i : Fin n) :=
  freq (sets G B) (weight D K) (occurs i)

def t (D : ℝ) (K H : Fin n → ℝ) (B : Sites n) (i : Fin n) :=
  resp (sets G B) (weight D K) (test H) (occurs i)

def y (D : ℝ) (K : Fin n → ℝ) (B : Sites n) (i : Fin n) := √(D * π G D K B i)

lemma y_prob (hd : 400 ≤ D) (hk : ∀ j, 11/25 ≤ K j) (B : Sites n) (i : Fin n) :
    prob D (y G D K B i) = π G D K B i := by
  have hD : 0 < D := by linarith
  have hn := fun j => (weight_pos hd hk j).le
  have hp : 0 ≤ π G D K B i := div_nonneg (mass_nonneg _ hn) (mass_nonneg _ hn)
  unfold prob y
  rw [Real.sq_sqrt (by positivity),mul_div_cancel_left₀ _ hD.ne']

theorem step (hd : 400 ≤ D) (hk : ∀ j, 11/25 ≤ K j)
    (H : Fin n → ℝ) {B : Sites n} {i : Fin n} (hi : i ∈ B) :
    let S := neighbors G B i
    let Y := fun j => y G D K (next B S i j) j
    let b := fun j => t G D K H (next B S i j) j
    y G D K B i = update D (hard D (K i) S Y) S Y ∧
    t G D K H B i = (1 - prob D (y G D K B i)) * (-H i - ∑ j ∈ S, odds D (Y j)*b j) := by
  intro S Y b
  let F (P : Sites n) := sets G (B.erase i \ P)
  let W := weight D K
  have hw : ∀ I, 0 < W I := weight_pos hd hk
  have he : F ∅ = miss (sets G B) (occurs i) := by simp [F,remove]
  have hb := bans F S W (test H) occurs hw (fun P _ => ne G _) (by
    intro P _ j _ _
    rw [show F (insert j P) = sets G ((B.erase i \ P).erase j) by simp [F,sdiff_insert]]
    exact remove G _ _)
  have hp : mass (F S) W = mass (F ∅) W * avoid D S Y := by
    unfold avoid Y
    simp_rw [y_prob G hd hk]
    exact hb.1
  have ht : mean (F S) W (test H) =
      mean (F ∅) W (test H) - ∑ j ∈ S, odds D (Y j)*b j := by
    unfold odds Y
    simp_rw [y_prob G hd hk]
    exact hb.2
  let M := sets G B
  let A := hit M (occurs i)
  have hM := mass_pos (show M.Nonempty from ne G _) hw
  have hF := mass_pos (show (F ∅).Nonempty from ne G _) hw
  have hm : mass A W + mass (F ∅) W = mass M W := by rw [he]; exact split_mass _ _ _
  have hA : mass A W = (1 / (D*K i - 1)) * mass (F S) W := (insert_mass G hd hk H hi).1
  have hAt : mean A W (test H) = -H i + mean (F S) W (test H) := (insert_mass G hd hk H hi).2
  have hD : 0 < D := by linarith
  have hK : 0 < D*K i-1 := by nlinarith [hk i]
  constructor
  · have hP : 0 < avoid D S Y := by
      have hl : 0 < mass (F S) W := mass_pos (ne G _) hw
      rw [hp] at hl
      exact pos_of_mul_pos_right hl hF.le
    change √(D * (mass A W / mass M W)) = √(avoid D S Y / (K i - (1 - avoid D S Y)/D))
    congr 1
    rw [← hm,hA,hp]
    have hkp : 0 < K i - (1 - avoid D S Y)/D := sub_pos.mpr ((div_lt_iff₀ hD).mpr (by linarith))
    have hden : 0 < 1 / (D*K i-1) * (mass (F ∅) W * avoid D S Y) + mass (F ∅) W := by positivity
    rw [eq_div_iff hkp.ne', mul_comm D, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hden.ne']
    field_simp
    ring
  · rw [y_prob G hd hk]
    have hsum : mass A W * mean A W (test H) + mass (F ∅) W * mean (F ∅) W (test H)
        = mass M W * mean M W (test H) := by
      simp_rw [mass_mul_mean _ (fun j => (hw j).le)]
      rw [he]
      exact split_mass _ _ _
    change mean A W (test H) - mean M W (test H) =
      (1 - mass A W / mass M W) * (-H i - _)
    have heq : -H i - ∑ j ∈ S, odds D (Y j)*b j =
        mean A W (test H) - mean (F ∅) W (test H) := by rw [hAt,ht]; ring
    rw [heq]
    field_simp
    rw [← hm] at hsum ⊢
    linarith

end Ideal
end CountingColoring.Cavity
