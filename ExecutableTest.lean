import CountingColoring.MeasuredTime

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
