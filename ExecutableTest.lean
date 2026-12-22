import CountingColoring.CountingTheorem

/-! Exercise the executable, including branching, the depth and radius
searches, the rational linear program and the empty product. -/

open CountingColoring

private theorem two (i : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree i ≤ 1 := by
  have h := (⊤ : SimpleGraph (Fin 2)).degree_lt_card_verts i
  simp only [Fintype.card_fin] at h
  exact Nat.le_of_lt_succ h

/-- info: 6 -/
#guard_msgs in
#eval Exec.estimate (⊤ : SimpleGraph (Fin 2)) two (q := 3)
  (by decide) (δ := 1/10) (by norm_num) (by norm_num)

/-- info: 1 -/
#guard_msgs in
#eval Exec.estimate (⊥ : SimpleGraph (Fin 0)) (D := 1) (fun i => Fin.elim0 i)
  (q := 3) (by decide) (δ := 1/10) (by norm_num) (by norm_num)

/-- info: (6, 0) -/
#guard_msgs in
#eval
  let a := Memo.execute (⊤ : SimpleGraph (Fin 2)) two (q := 3)
    (by decide) (δ := 1/10) (by norm_num) 0
  (a.1,a.2.1)

private theorem three (i : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree i ≤ 2 := by
  have h := (⊤ : SimpleGraph (Fin 3)).degree_lt_card_verts i
  simp only [Fintype.card_fin] at h
  exact Nat.le_of_lt_succ h

/-- info: 6 -/
#guard_msgs in
#eval countColorings (⊤ : SimpleGraph (Fin 3)) three (q := 3)
  (by decide) (1/10) (by norm_num)

/-- info: 24 -/
#guard_msgs in
#eval countColorings (⊤ : SimpleGraph (Fin 3)) three (q := 4)
  (by decide) (1/10) (by norm_num)

-- The end of a three-vertex path sees a nonempty sphere at radius two.
-- Its conditional probability is 1/2 for a matching far color and 1/4
-- otherwise. At depth one the far color has mass in [1/12, 5/6].
private abbrev pathThree := SimpleGraph.fromRel (fun i j : Fin 3 => i.val + 1 = j.val)

private theorem pathDegree (i : Fin 3) : pathThree.degree i ≤ 2 := by
  have h := pathThree.degree_lt_card_verts i
  simp only [Fintype.card_fin] at h
  exact Nat.le_of_lt_succ h

/-- info: true -/
#guard_msgs in
#eval
  let A := Adaptive.program pathThree pathDegree (q := 3) (by decide) 0
  let R : Exec.Raw 3 3 := ⟨∅, fun _ => 0, 0, 0⟩
  decide ((Memo.run A 0 0 1 R).1 = (13/48, 11/24))
