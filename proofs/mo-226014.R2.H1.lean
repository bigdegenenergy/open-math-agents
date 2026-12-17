import OMAReductions.R_mo_226014_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_226014

theorem OMA.solution : OMA.R_mo_226014_R2.H1 := by
  intro z him hz n
  have hzreal : (z.re : ℂ) = z := by
    simpa [him] using Complex.re_add_im z
  let q : ℝ := (2 * z.re + 1) / (2 * z.re - 1)
  have hq : 0 < q := by
    dsimp [q]
    by_cases h : 0 ≤ z.re
    · rw [abs_of_nonneg h] at hz
      exact div_pos (by linarith) (by linarith)
    · rw [abs_of_neg (lt_of_not_ge h)] at hz
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hqcast : (q : ℂ) = (2 * z + 1) / (2 * z - 1) := by
    push_cast [q]
    rw [hzreal]
  have harc : arcCoth (2 * z) = ((Real.log q / 2 : ℝ) : ℂ) := by
    rw [arcCoth, ← hqcast, ← Complex.ofReal_log hq.le]
    push_cast
    rfl
  unfold coshSum
  rw [Complex.re_sum]
  calc
    (n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) := by
      simp [Nat.card_Icc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hjle : (j : ℝ) ≤ n := by exact_mod_cast hj₂
      have hs : 1 ≤ Real.sqrt ((n : ℝ) / j) :=
        Real.one_le_sqrt.mpr ((le_div_iff₀ hjpos).mpr (by simpa using hjle))
      let x : ℝ := z.re * Real.log ((n : ℝ) / j) - Real.log q / 2
      have hx : (x : ℂ) = z * (Real.log ((n : ℝ) / j) : ℂ) - arcCoth (2 * z) := by
        rw [harc, ← hzreal]
        push_cast [x]
        rfl
      rw [← hx, Complex.re_ofReal_mul, Complex.cosh_ofReal_re]
      exact one_le_mul_of_one_le_of_one_le hs (Real.one_le_cosh x)
