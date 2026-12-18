import OMAStatements.S_mo_338173

open OMA.S_mo_338173

theorem OMA.solution : type_of% @OMA.S_mo_338173.main := by
  intro x y z n hn
  have powerSum (k : ℕ) :
      P (x + y + z) (x * y + x * z + y * z) (x * y * z) k =
        x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | _ | k
      · simp [P]
      · simp only [P]
        ring
      · simp only [P]
        ring
      · rw [P, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
        simp only [pow_succ]
        ring
  cases n with
  | zero => omega
  | succ k => simpa using powerSum k
