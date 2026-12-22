module

public import CountingColoring.MemoBound

/-!
# Adaptive search with a cost counter

An attempt computes each marginal once. The final product reuses those
values, and the radius search returns the upper endpoint of its first
successful attempt. The natural number b is the accounting precision.
Neither decisions nor answer depend on this counter parameter.
-/

@[expose] public section
namespace CountingColoring.Memo
open Finset Complexity Adaptive

def pass (δ : ℚ) (z : Result) : Prop := z.1.2 ≤ (1+δ)*z.1.1
instance (δ : ℚ) (z : Result) : Decidable (pass δ z) := by unfold pass; infer_instance

/-- A triple stores the result, the successful index, and measured work. -/
abbrev Output := ℚ × ℕ × ℕ

def scan (δ : ℚ) (f : ℕ → Result) : ℕ → ℕ → Output
  | 0, i => let z := f i; (z.1.2,i,z.2)
  | t+1, i =>
    let z := f i
    if pass δ z then (z.1.2,i,z.2) else
      let a := scan δ f t (i+1)
      (a.1,a.2.1,z.2+a.2.2)

theorem scan_eq {δ : ℚ} (f : ℕ → Result) (j : ℕ) (hj : pass δ (f j))
    (hmin : ∀ i < j, ¬pass δ (f i)) (t i : ℕ) (hi : i ≤ j) (ht : j ≤ i+t) :
    let a := scan δ f t i
    a.1 = (f j).1.2 ∧ a.2.1 = j ∧
      a.2.2 + (∑ k ∈ range i, (f k).2) = ∑ k ∈ range (j+1), (f k).2 := by
  induction t generalizing i with
  | zero =>
    have : i = j := by omega
    subst i
    simp only [scan,sum_range_succ,add_comm,and_self]
  | succ t ih =>
    rcases hi.eq_or_lt with he|he
    · subst i
      rw [scan,ite_eq_left hj]
      simp only [sum_range_succ,add_comm,and_self]
    obtain ⟨h₁,h₂,h₃⟩ := ih (i+1) he (by omega)
    rw [scan,ite_eq_right (hmin i he)]
    refine ⟨h₁,h₂,?_⟩
    rw [sum_range_succ] at h₃
    dsimp only
    omega

variable {n q D K k : ℕ} {δ : ℚ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ i, G.degree i ≤ D) (hq : D < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)

def ordered (σ : Coloring n q) (i : Fin n) : Exec.Raw n q :=
  ⟨univ.filter fun j => j.val < i.val,σ,i,σ i⟩

def marginal (b k : ℕ) (i : Fin n) : Result :=
  run (program G hd hq k) k b (depthRat n D q hδ)
    (ordered (Greedy.witness G ((Nat.zero_le D).trans_lt hq)) i)

def attempt (b k : ℕ) : Result :=
  let t := (List.finRange n).map (marginal G hd hq hδ b k)
  ((1 / (t.map (fun x => x.1.2)).prod, 1 / (t.map (fun x => x.1.1)).prod),
    16*block n b + (t.map (fun x => x.2)).sum)

theorem trial_eq (b k : ℕ) :
    (attempt G hd hq hδ b k).1 = Exec.interval G hd hq hδ k ∧
    (attempt G hd hq hδ b k).2 =
      16*block n b + ∑ i, (marginal G hd hq hδ b k i).2 := by
  have hu : (List.finRange n).toFinset = univ := by ext; simp
  let v := Exec.seq (program G hd hq k)
    (Greedy.witness G ((Nat.zero_le D).trans_lt hq)) (depthRat n D q hδ)
  have he (i : Fin n) : (marginal G hd hq hδ b k i).1 = v i.val := by
    rw [marginal,run_eq]
    simp only [v,Exec.seq,dite_eq_left i.isLt,ordered]
  simp only [attempt,List.map_map,Function.comp_def,he]
  constructor
  · rw [← List.prod_toFinset _ (List.nodup_finRange _),
      ← List.prod_toFinset _ (List.nodup_finRange _),hu,
      Fin.prod_univ_eq_prod_range (fun i => (v i).2),
      Fin.prod_univ_eq_prod_range (fun i => (v i).1)]
    rfl
  rw [← List.sum_toFinset _ (List.nodup_finRange _),hu]

/-- Setup includes the greedy witness and a linear number of comparisons
and doublings in the depth. -/
def setup (n q d b : ℕ) := 16*(q+1)*(n+1)^4*(d+1)*(b+1)^3

def execute (b : ℕ) : Output :=
  let a := scan δ (attempt G hd hq hδ b) n 0
  (a.1,a.2.1,setup n q (depthRat n D q hδ) b + a.2.2)

include hδ' in
theorem execute_eq (b : ℕ) :
    let a := execute G hd hq hδ b
    let j := Exec.index G hd hq hδ hδ'
    a.1 = Exec.estimate G hd hq hδ hδ' ∧ a.2.1 = j ∧
      a.2.2 = setup n q (depthRat n D q hδ) b +
        ∑ k ∈ range (j+1), (attempt G hd hq hδ b k).2 := by
  let j := Exec.index G hd hq hδ hδ'
  let f := attempt G hd hq hδ b
  have hj : pass δ (f j) := by
    rw [pass,show (f j).1 = _ from (trial_eq G hd hq hδ b j).1]
    exact Nat.find_spec (Exec.exists_test G hd hq hδ hδ')
  have hmin : ∀ i < j, ¬pass δ (f i) := by
    intro i hi
    rw [pass,show (f i).1 = _ from (trial_eq G hd hq hδ b i).1]
    exact Nat.find_min (Exec.exists_test G hd hq hδ hδ') hi
  have hn : j ≤ 0+n := by simpa using (Exec.correct G hd hq hδ hδ').1
  obtain ⟨h₁,h₂,h₃⟩ := scan_eq f j hj hmin n 0 (Nat.zero_le _) hn
  rw [sum_range_zero,add_zero] at h₃
  exact ⟨h₁.trans (congrArg Prod.snd (trial_eq G hd hq hδ b j).1),h₂,
    congrArg (fun x => setup n q (depthRat n D q hδ) b + x) h₃⟩

include hδ' in
theorem execute_correct (b : ℕ) :
    ((solutions G (full n q)).card : ℚ) ≤ (execute G hd hq hδ b).1 ∧
      (execute G hd hq hδ b).1 ≤ (1+δ) * (solutions G (full n q)).card := by
  rw [(execute_eq G hd hq hδ hδ' b).1]
  exact (Exec.correct G hd hq hδ hδ').2

end CountingColoring.Memo
