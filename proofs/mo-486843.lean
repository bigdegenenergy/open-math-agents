import OMAStatements.S_mo_486843

open OMA.S_mo_486843

namespace OMA.P_mo_486843

variable {K : Type*} [Field K]

lemma sum5 (f : Fin 5 → K) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    show (0 : Fin 4).succ = 1 by decide,
    show (0 : Fin 3).succ.succ = 2 by decide,
    show (0 : Fin 2).succ.succ.succ = 3 by decide,
    show (0 : Fin 1).succ.succ.succ.succ = 4 by decide]

lemma member_maximal [CharZero K] : MaximalInSl (@Member K _) := by
  intro A
  constructor
  · rintro ⟨a, b, c, d, rfl⟩
    refine ⟨by simp [Matrix.trace, Matrix.diag, sum5, first], ?_⟩
    rintro B ⟨e, f, g, h, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, sum5, first] <;> ring
  · rintro ⟨ht, hc⟩
    have hs (i j : Fin 5) :=
      congrArg (fun M : Mat K => M i j) (hc (first 1 0 0 0) ⟨1, 0, 0, 0, rfl⟩)
    have hd (i j : Fin 5) :=
      congrArg (fun M : Mat K => M i j) (hc (first 0 0 0 1) ⟨0, 0, 0, 1, rfl⟩)
    have h10 : A 1 0 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 0 0).symm
    have h20 : A 2 0 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 1 0).symm
    have h30 : A 3 0 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 2 0).symm
    have h40 : A 4 0 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using hs 4 1
    have h41 : A 4 1 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hd 0 1).symm
    have h42 : A 4 2 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hd 0 2).symm
    have h43 : A 4 3 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hd 0 3).symm
    have h11 : A 1 1 = A 0 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 0 1).symm
    have h22 : A 2 2 = A 1 1 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 1 2).symm
    have h33 : A 3 3 = A 2 2 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 2 3).symm
    have h44 : A 4 4 = A 0 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hd 0 4).symm
    have h12 : A 1 2 = A 0 1 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 0 2).symm
    have h23 : A 2 3 = A 1 2 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 1 3).symm
    have h13 : A 1 3 = A 0 2 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 0 3).symm
    have h14 : A 1 4 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 0 4).symm
    have h24 : A 2 4 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 1 4).symm
    have h34 : A 3 4 = 0 := by
      simpa [Matrix.mul_apply, sum5, first] using (hs 2 4).symm
    have h21 : A 2 1 = 0 := by
      simpa [Matrix.mul_apply, sum5, first, h10] using (hs 1 1).symm
    have h31 : A 3 1 = 0 := by
      simpa [Matrix.mul_apply, sum5, first, h20] using (hs 2 1).symm
    have h32 : A 3 2 = 0 := by
      simpa [Matrix.mul_apply, sum5, first, h21] using (hs 2 2).symm
    have h5 : (5 : K) * A 0 0 = 0 := by
      simp only [Matrix.trace, Matrix.diag, sum5, h11, h22, h33, h44] at ht
      linear_combination ht
    have h00 : A 0 0 = 0 :=
      (mul_eq_zero.mp h5).resolve_left (by norm_num)
    refine ⟨A 0 1, A 0 2, A 0 3, A 0 4, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [first, h00, h10, h20, h30, h40, h41, h42, h43, h11, h22, h33, h44,
        h12, h23, h13, h14, h24, h34, h21, h31, h32]

lemma dual_maximal [CharZero K] : MaximalInSl (@DualMember K _) := by
  intro A
  change Member A.transpose ↔ _
  rw [member_maximal A.transpose, Matrix.trace_transpose]
  apply and_congr_right
  intro _
  constructor
  · intro h B hB
    have he := congrArg Matrix.transpose (h B.transpose hB)
    simpa using he.symm
  · intro h B hB
    have he := congrArg Matrix.transpose
      (h B.transpose (by simpa [DualMember] using hB))
    simpa using he.symm

lemma no_conjugacy :
    ¬ ∃ P Q : Mat K, Q * P = 1 ∧
        ∀ A, Member A → ∃ B, Member B ∧ P * B.transpose = A * P := by
  rintro ⟨P, Q, hQP, h⟩
  obtain ⟨_, ⟨a, b, c, d, rfl⟩, hs⟩ := h (first 1 0 0 0) ⟨1, 0, 0, 0, rfl⟩
  obtain ⟨_, ⟨e, f, g, t, rfl⟩, hd⟩ := h (first 0 0 0 1) ⟨0, 0, 0, 1, rfl⟩
  have hcol (j : Fin 5) (hj : j = 3 ∨ j = 4) :
      P 1 j = 0 ∧ P 2 j = 0 ∧ P 3 j = 0 ∧ P 4 j = 0 := by
    have hshift (i : Fin 5) := congrArg (fun M : Mat K => M i j) hs.symm
    have hlast := congrArg (fun M : Mat K => M 0 j) hd.symm
    rcases hj with rfl | rfl <;>
      exact ⟨by simpa [Matrix.mul_apply, sum5, first] using hshift 0,
        by simpa [Matrix.mul_apply, sum5, first] using hshift 1,
        by simpa [Matrix.mul_apply, sum5, first] using hshift 2,
        by simpa [Matrix.mul_apply, sum5, first] using hlast⟩
  have hp (i j : Fin 5) (hj : j = 3 ∨ j = 4) :
      Q i 0 * P 0 j = (1 : Mat K) i j := by
    obtain ⟨h1, h2, h3, h4⟩ := hcol j hj
    simpa [Matrix.mul_apply, sum5, h1, h2, h3, h4] using
      congrArg (fun M : Mat K => M i j) hQP
  have h33 : Q 3 0 * P 0 3 = 1 := by
    simpa using hp 3 3 (Or.inl rfl)
  have h44 : Q 4 0 * P 0 4 = 1 := by
    simpa using hp 4 4 (Or.inr rfl)
  have h34 : Q 3 0 * P 0 4 = 0 := by
    simpa [Matrix.one_apply] using hp 3 4 (Or.inr rfl)
  rcases mul_eq_zero.mp h34 with hQ | hP
  · simpa [hQ] using h33
  · simpa [hP] using h44

end OMA.P_mo_486843

open OMA.P_mo_486843

theorem OMA.solution : type_of% @OMA.S_mo_486843.main := by
  intro K _ _
  refine ⟨⟨?_, ?_⟩, ?_, member_maximal, dual_maximal, no_conjugacy⟩
  · change ∀ i j : Fin 5, order5 i = order5 j → i = j
    decide
  · change ∀ j : Fin 5, ∃ i : Fin 5, order5 i = j
    decide
  · intro a b c d
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
