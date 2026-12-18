import OMAStatements.S_mse_2084716

open OMA.S_mse_2084716

namespace OMA.P_mse_2084716

theorem factTwo (m : ℕ) :
    ((m+2).factorial : ℚ) = ((m : ℚ)+2) * ((m : ℚ)+1) * (m.factorial : ℚ) := by
  rw [show m+2 = (m+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ m]
  push_cast
  ring

theorem factThree (m : ℕ) :
    ((m+3).factorial : ℚ) =
      ((m : ℚ)+3) * ((m : ℚ)+2) * ((m : ℚ)+1) * (m.factorial : ℚ) := by
  rw [show m+3 = (m+2)+1 by omega, Nat.factorial_succ, Nat.cast_mul, factTwo m]
  push_cast
  ring

theorem terms (n : ℕ) :
    aTerm n = 2 * (n.factorial : ℚ) * ((2*n).factorial : ℚ) /
      ((3*n+2).factorial : ℚ) ∧
    bTerm n = 3 * (n.factorial : ℚ) * ((2*n+2).factorial : ℚ) /
      ((3*n+3).factorial : ℚ) := by
  induction n with
  | zero => constructor <;> norm_num [aTerm, bTerm, Nat.factorial]
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    constructor
    · rw [aTerm, ha, Nat.factorial_succ n,
        show 2*(n+1) = 2*n+2 by omega,
        show 3*(n+1)+2 = (3*n+2)+3 by omega, factTwo (2*n), factThree (3*n+2)]
      push_cast
      field_simp (disch := positivity) <;> ring
    · rw [bTerm, hb, Nat.factorial_succ n,
        show 2*(n+1)+2 = (2*n+2)+2 by omega,
        show 3*(n+1)+3 = (3*n+3)+3 by omega, factTwo (2*n+2), factThree (3*n+3)]
      push_cast
      field_simp (disch := positivity) <;> ring

end OMA.P_mse_2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  obtain ⟨ha, hb⟩ := OMA.P_mse_2084716.terms n
  refine ⟨ha, ?_⟩
  have h := Nat.choose_mul_factorial_mul_factorial
    (n := 3*(n+1)) (k := n+1) (by omega)
  rw [show 3*(n+1)-(n+1) = 2*n+2 by omega,
    show 3*(n+1) = 3*n+3 by omega] at h
  have hc := congrArg (fun k : ℕ => (k : ℚ)) h
  push_cast at hc
  rw [Nat.factorial_succ n] at hc
  push_cast at hc
  have hchoose : 0 < Nat.choose (3*(n+1)) (n+1) := Nat.choose_pos (by omega)
  rw [hb]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [← hc, show ((n+1 : ℕ) : ℚ) = (n : ℚ)+1 by push_cast; rfl]
  rw [show 3*(n+1) = 3*n+3 by omega]
  ring
