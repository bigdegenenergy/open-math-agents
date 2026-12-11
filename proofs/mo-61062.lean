import OMAStatements.S_mo_61062

open OMA.S_mo_61062
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_61062.main := by
  intro R S _ _ _ _ _ _ _ G _ _ _ _ p _ P _ _ _
  have he : p.ramificationIdxIn S = 1 :=
    (Ideal.ramificationIdxIn_eq_ramificationIdx p P G).trans
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hf : p.inertiaDegIn S = P.inertiaDeg R :=
    Ideal.inertiaDegIn_eq_inertiaDeg p P G
  have hcount : (p.primesOver S).ncard * P.inertiaDeg R = Nat.card G := by
    simpa only [he, hf, one_mul] using
      Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
  have hn : (p.primesOver S).ncard ≠ 0 := by
    intro hz
    exact (Nat.card_pos (α := G)).ne' (by simpa only [hz, zero_mul] using hcount.symm)
  refine ⟨hcount, ?_, ?_⟩
  · rw [eq_comm, ← hcount]
    simpa only [mul_one] using (mul_right_inj' hn :
      (p.primesOver S).ncard * P.inertiaDeg R = (p.primesOver S).ncard * 1 ↔
        P.inertiaDeg R = 1)
  · intro _
    have hi : Nat.card (P.inertia G) = 1 :=
      (Ideal.card_inertia_eq_ramificationIdxIn (G := G) p P).trans he
    refine ⟨Subgroup.card_eq_one.mp hi, ?_⟩
    simpa only [hi, one_mul] using
      Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := G) p P
