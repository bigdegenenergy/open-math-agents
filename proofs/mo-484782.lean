import OMAStatements.S_mo_484782

open OMA.S_mo_484782

theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have hs := mul_right_cancel (show
      Equiv.swap i.castSucc (Fin.last n) * g =
        Equiv.swap j.castSucc (Fin.last n) * g from h)
    apply Fin.castSucc_injective n
    simpa only [Equiv.swap_apply_right] using
      congrArg (fun p : Perm n => p (Fin.last n)) hs
  · intro i
    constructor
    · intro h
      have hs := mul_right_cancel (show
        Equiv.swap i.castSucc (Fin.last n) * g = 1 * g from
          h.trans (one_mul g).symm)
      apply Fin.castSucc_ne_last i
      simpa using congrArg (fun p : Perm n => p (Fin.last n)) hs
    · exact Equiv.swap_mul_self_mul _ _ _
  · have hp (i : Fin n) : parity n (neighbor n i g) = -parity n g := by
      simp [parity, neighbor, Equiv.Perm.sign_swap (Fin.castSucc_ne_last i)]
    simp [lap, hp, nsmul_eq_mul]
    ring
