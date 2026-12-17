import OMAStatements.S_mo_470949

open OMA.S_mo_470949

namespace OMA.P_mo_470949

noncomputable def sp (α : ℝ) {n : ℕ} (bits : Fin n → Bool) (i : Fin n) : ℝ :=
  ((i.val : ℝ) + 1 + (if bits i then (1 / 2 : ℝ) else 0)) ^ (-α)

lemma off_nonneg {n : ℕ} (bits : Fin n → Bool) (i : Fin n) :
    0 ≤ (if bits i then (1 / 2 : ℝ) else 0) := by
  split_ifs <;> norm_num

lemma off_lt {n : ℕ} (bits : Fin n → Bool) (i : Fin n) :
    (if bits i then (1 / 2 : ℝ) else 0) < 1 := by
  split_ifs <;> norm_num

end OMA.P_mo_470949

open OMA.P_mo_470949 in
theorem OMA.solution : type_of% @OMA.S_mo_470949.main := by
  intro α hα n
  refine ⟨fun bits => Matrix.diagonal (sp α bits), fun bits => sp α bits, ?_, ?_⟩
  · intro a b h
    funext i
    have hi := congrArg (fun M => M i i) h
    simp only [Matrix.diagonal_apply_eq] at hi
    by_contra hne
    have key : ∀ (x y : Bool), x ≠ y →
        ((i.val : ℝ) + 1 + (if x then (1 / 2 : ℝ) else 0)) ^ (-α) ≠
          ((i.val : ℝ) + 1 + (if y then (1 / 2 : ℝ) else 0)) ^ (-α) := by
      have h0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      intro x y hxy
      cases x <;> cases y <;> simp at hxy ⊢
      · exact ne_of_gt (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith))
      · exact ne_of_lt (Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith))
    exact key (a i) (b i) hne hi
  · intro bits
    have hpos : ∀ i : Fin n, 0 < (i.val : ℝ) + 1 + (if bits i then (1 / 2 : ℝ) else 0) := by
      intro i
      have := off_nonneg bits i
      have h0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Matrix.PosSemidef.diagonal
      intro i
      exact (Real.rpow_pos_of_pos (hpos i) _).le
    · intro i j hij
      have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        have : i.val + 1 ≤ j.val := hij
        exact_mod_cast this
      have h1 := off_lt bits i
      have h2 := off_nonneg bits j
      exact Real.rpow_lt_rpow_of_neg (hpos i) (by linarith) (by linarith)
    · exact Matrix.charpoly_diagonal _
    · intro i
      have h0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have h1 := off_lt bits i
      have h2 := off_nonneg bits i
      constructor
      · rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (hpos i) (by linarith) (by linarith)
      · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
