import OMAReductions.R_mse_2410720_R2

-- Credit: @bigdegenenergy

private def good (n a : ℕ) : Prop :=
  0 < a ∧ a < n ∧ 2 ∣ a ^ 2 + (n - a) ^ 2 ∧
    ((a ^ 2 + (n - a) ^ 2) / 2).Prime

private theorem block (q : ℕ) (w : Fin 10 → ℕ)
    (hw : ∀ r : Fin 10, good (2 * (10 * q + r.val + 2)) (w r)) :
    ∀ r : Fin 10, ∃ a : ℕ, good (2 * (10 * q + r.val + 2)) a :=
  fun r => ⟨w r, hw r⟩

-- Row q gives the witnesses for n = 2 * (10 * q + r + 2), in order of r.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem certificates (q : Fin 50) :
    ∀ r : Fin 10, ∃ a : ℕ, good (2 * (10 * q.val + r.val + 2)) a := by
  fin_cases q <;> first
  | refine block  0 ![1, 1, 3, 1, 1, 5, 1, 5, 1, 5] ?_
  | refine block  1 ![5, 1, 3, 1, 7, 5, 1, 3, 1, 11] ?_
  | refine block  2 ![5, 1, 5, 1, 1, 5, 3, 13, 1, 1] ?_
  | refine block  3 ![5, 1, 5, 1, 1, 5, 13, 5, 1, 7] ?_
  | refine block  4 ![17, 1, 3, 7, 5, 17, 1, 3, 7, 1] ?_
  | refine block  5 ![7, 3, 13, 13, 5, 5, 3, 5, 17, 1] ?_
  | refine block  6 ![7, 5, 3, 3, 1, 7, 3, 29, 1, 1] ?_
  | refine block  7 ![17, 1, 19, 11, 15, 5, 23, 5, 1, 7] ?_
  | refine block  8 ![5, 1, 5, 1, 1, 5, 1, 9, 11, 1] ?_
  | refine block  9 ![5, 11, 3, 3, 5, 7, 1, 5, 1, 1] ?_
  | refine block 10 ![5, 1, 3, 1, 11, 15, 5, 3, 1, 1] ?_
  | refine block 11 ![5, 11, 5, 7, 1, 17, 5, 3, 13, 5] ?_
  | refine block 12 ![5, 1, 5, 3, 5, 5, 3, 13, 3, 1] ?_
  | refine block 13 ![7, 3, 3, 11, 1, 9, 1, 5, 1, 5] ?_
  | refine block 14 ![5, 15, 13, 1, 7, 19, 3, 3, 1, 25] ?_
  | refine block 15 ![7, 11, 9, 1, 5, 7, 1, 23, 7, 1] ?_
  | refine block 16 ![5, 1, 3, 1, 7, 5, 1, 5, 7, 17] ?_
  | refine block 17 ![7, 1, 13, 1, 5, 5, 5, 15, 11, 5] ?_
  | refine block 18 ![5, 5, 3, 3, 1, 7, 1, 13, 1, 11] ?_
  | refine block 19 ![7, 11, 9, 7, 1, 15, 23, 3, 1, 17] ?_
  | refine block 20 ![5, 1, 23, 1, 5, 5, 1, 3, 11, 7] ?_
  | refine block 21 ![5, 1, 5, 9, 11, 5, 1, 13, 9, 1] ?_
  | refine block 22 ![17, 1, 3, 1, 1, 7, 23, 25, 1, 1] ?_
  | refine block 23 ![9, 5, 5, 3, 1, 25, 3, 29, 19, 5] ?_
  | refine block 24 ![19, 5, 3, 3, 11, 15, 11, 19, 13, 5] ?_
  | refine block 25 ![5, 13, 5, 11, 25, 5, 23, 9, 1, 1] ?_
  | refine block 26 ![7, 3, 5, 1, 11, 7, 1, 5, 11, 7] ?_
  | refine block 27 ![19, 1, 3, 7, 7, 7, 3, 19, 1, 5] ?_
  | refine block 28 ![5, 3, 3, 1, 1, 15, 1, 3, 1, 1] ?_
  | refine block 29 ![5, 13, 5, 17, 5, 5, 1, 5, 37, 41] ?_
  | refine block 30 ![15, 13, 9, 1, 7, 17, 13, 5, 7, 5] ?_
  | refine block 31 ![7, 3, 9, 17, 1, 9, 13, 5, 1, 1] ?_
  | refine block 32 ![5, 5, 25, 1, 5, 29, 3, 3, 7, 1] ?_
  | refine block 33 ![15, 13, 5, 1, 11, 15, 5, 13, 9, 15] ?_
  | refine block 34 ![7, 1, 9, 1, 5, 5, 1, 3, 1, 7] ?_
  | refine block 35 ![5, 13, 13, 9, 1, 5, 1, 3, 7, 7] ?_
  | refine block 36 ![7, 5, 9, 3, 17, 7, 5, 13, 1, 5] ?_
  | refine block 37 ![5, 1, 5, 7, 1, 5, 23, 9, 11, 17] ?_
  | refine block 38 ![5, 3, 19, 3, 5, 5, 5, 3, 1, 1] ?_
  | refine block 39 ![17, 23, 3, 9, 1, 9, 15, 43, 1, 5] ?_
  | refine block 40 ![19, 3, 5, 7, 11, 9, 1, 3, 1, 1] ?_
  | refine block 41 ![7, 3, 19, 23, 7, 25, 23, 3, 13, 1] ?_
  | refine block 42 ![25, 5, 15, 9, 17, 15, 1, 25, 3, 1] ?_
  | refine block 43 ![25, 5, 3, 1, 5, 5, 1, 5, 29, 1] ?_
  | refine block 44 ![5, 1, 19, 11, 21, 5, 3, 9, 17, 1] ?_
  | refine block 45 ![5, 23, 3, 1, 5, 15, 11, 5, 11, 1] ?_
  | refine block 46 ![17, 1, 5, 1, 5, 5, 1, 5, 3, 7] ?_
  | refine block 47 ![7, 5, 5, 1, 1, 19, 1, 13, 1, 7] ?_
  | refine block 48 ![15, 43, 19, 3, 5, 17, 21, 5, 1, 1] ?_
  | refine block 49 ![17, 1, 15, 1, 1, 17, 13, 3, 7, 1] ?_
  all_goals
    intro r
    fin_cases r <;> norm_num [good, Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem OMA.solution : OMA.R_mse_2410720_R2.H1 := by
  intro n hlo hhi he
  obtain ⟨k, hk⟩ := he
  let q : Fin 50 := ⟨(k - 2) / 10, by omega⟩
  let r : Fin 10 := ⟨(k - 2) % 10, by omega⟩
  have hn : n = 2 * (10 * q.val + r.val + 2) := by
    dsimp [q, r]
    omega
  change ∃ a, good n a
  rw [hn]
  exact certificates q r
