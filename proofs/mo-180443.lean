import OMAStatements.S_mo_180443

open OMA.S_mo_180443

theorem OMA.solution : type_of% @OMA.S_mo_180443.main := by
  intro V U Y _ _ _ _ _ _ N A B C x u w z y hx hy t
  constructor
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [window, transition, injectHead, Nat.add_right_comm]
      exact hx (t + N)
    · simp [window, transition, injectHead]
      congr 1
      omega
  · simpa [observation, window] using hy t
