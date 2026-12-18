import OMAStatements.S_mse_3145465

open OMA.S_mse_3145465

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have sound : ∀ C, Marked D C → ∀ x, satisfiesClause C x →
      ∃ A ∈ D, satisfiesClause A x := by
    intro C h
    induction h with
    | input hC =>
      exact fun x hx => ⟨_, hC, hx⟩
    | child i b _ _ ih =>
      exact fun x hx => ih x (fun l hl => hx l (List.mem_cons_of_mem _ hl))
    | @merge C i _ _ ihTrue ihFalse =>
      intro x hx
      have extend (b : Bool) (hb : x i = b) :
          satisfiesClause ((i, b) :: C) x := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hb
        · exact hx l hl
      cases hb : x i with
      | false => exact ihFalse x (extend false hb)
      | true => exact ihTrue x (extend true hb)
  refine ⟨sound, ?_⟩
  intro allMarked x
  let i : Fin (n + 3) := ⟨0, by omega⟩
  let j : Fin (n + 3) := ⟨1, by omega⟩
  let k : Fin (n + 3) := ⟨2, by omega⟩
  let C : Clause n := [(i, x i), (j, x j), (k, x k)]
  have nodup : (C.map Prod.fst).Nodup := by
    simp [C, i, j, k, Fin.mk.injEq]
  apply sound C (allMarked C rfl nodup) x
  intro l hl
  simp [C] at hl
  rcases hl with rfl | rfl | rfl <;> rfl
