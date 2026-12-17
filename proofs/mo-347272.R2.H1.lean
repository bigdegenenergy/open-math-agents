import OMAReductions.R_mo_347272_R2

/-! Credit: @bigdegenenergy. -/

open OMA.S_mo_347272

private theorem rank_eq_of_similar {n : ℕ} {A B : ZeroOneMat n}
    (h : Similar n A B) : A.1.rank = B.1.rank := by
  obtain ⟨X, hX⟩ := h
  rw [hX, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ X⁻¹.det_ne_zero,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ X.det_ne_zero]

private theorem entry_iff_supports {n : ℕ} (B : ZeroOneMat n) (hB : B.1.rank ≤ 1)
    (i j : Fin n) : B.1 i j = 1 ↔ (∃ l, B.1 i l = 1) ∧ (∃ k, B.1 k j = 1) := by
  constructor
  · intro h
    exact ⟨⟨j, h⟩, ⟨i, h⟩⟩
  · rintro ⟨⟨l, hl⟩, ⟨k, hk⟩⟩
    let M : Matrix (Fin 2) (Fin 2) ℂ := B.1.submatrix ![i, k] ![j, l]
    have hr : M.rank ≤ 1 := (B.1.rank_submatrix_le ![i, k] ![j, l]).trans hB
    have hd : M.det = 0 := by
      by_contra h
      rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hr
      omega
    rw [Matrix.det_fin_two] at hd
    change B.1 i j * B.1 k l - B.1 i l * B.1 k j = 0 at hd
    rcases B.2 i j with hz | ho
    · simp [hz, hl, hk] at hd
    · exact ho

theorem OMA.solution : OMA.R_mo_347272_R2.H1 := by
  classical
  intro n A hA
  let C := {B : ZeroOneMat n // Similar n A B}
  let S := (Fin n → Bool) × (Fin n → Bool)
  let encode : C → S := fun B =>
    (fun i => decide (∃ j, B.1.1 i j = 1), fun j => decide (∃ i, B.1.1 i j = 1))
  let decode : S → Matrix (Fin n) (Fin n) ℂ := fun p i j =>
    if p.1 i = true ∧ p.2 j = true then 1 else 0
  have hdecode (B : C) : decode (encode B) = B.1.1 := by
    ext i j
    have hB : B.1.1.rank ≤ 1 := (rank_eq_of_similar B.2).symm.le.trans hA
    simp only [decode, encode, Bool.decide_iff, ← entry_iff_supports B.1 hB i j]
    rcases B.1.2 i j with h | h <;> simp [h]
  have hinj : Function.Injective encode := by
    intro B D h
    apply Subtype.ext
    apply Subtype.ext
    rw [← hdecode B, ← hdecode D, h]
  calc
    Nat.card C ≤ Nat.card S := Nat.card_le_card_of_injective encode hinj
    _ = 4 ^ n := by
      simp only [S, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, ← mul_pow]
      rfl
