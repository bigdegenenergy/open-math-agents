import OMAReductions.R_Green41_green_41_variants_polynomial_bound_R2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A finite angular grid covers the disk using rotations of the central strip. -/

open Complex Set Pointwise

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_Green41_green_41_variants_polynomial_bound_R2.H1 := by
  classical
  intro ε hε hε₁
  let d : ℝ := ε ^ (2 : ℕ)
  have hd : 0 < d := pow_pos hε _
  have hd₁ : d ≤ 1 := by
    dsimp [d]
    exact pow_le_one₀ hε.le hε₁
  let M : ℕ := ⌊(2 * Real.pi) / d⌋₊
  let θ : ℕ → ℝ := fun n => (n : ℝ) * d - Real.pi + Real.pi / 2
  refine ⟨(Finset.range (M + 1)).image θ, ?_, ?_⟩
  · calc
      _ ≤ ((M + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range (M + 1)))
      _ = (M : ℝ) + 1 := by push_cast; rfl
      _ ≤ 2 * Real.pi / d + 1 := by
        have hM : (M : ℝ) ≤ 2 * Real.pi / d :=
          Nat.floor_le (show 0 ≤ 2 * Real.pi / d by positivity)
        linarith only [hM]
      _ ≤ 9 / d := by
        apply (le_div_iff₀ hd).2
        rw [add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
        linarith [Real.pi_lt_four]
  · intro z hz
    change ‖z‖ ≤ ε⁻¹ at hz
    let a := (arg z + Real.pi) / d
    have ha : 0 ≤ a := div_nonneg (by linarith [neg_pi_lt_arg z]) hd.le
    let n : ℕ := ⌊a⌋₊
    have hn : n ≤ M := by
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (by linarith [arg_le_pi z]) hd.le
    refine mem_iUnion.2 ⟨θ n, mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hn), rfl⟩
    · let t := arg z + Real.pi - (n : ℝ) * d
      have ht₀ : 0 ≤ t := by
        have h := (le_div_iff₀ hd).1 (Nat.floor_le ha)
        exact sub_nonneg.2 h
      have ht₁ : t < d := by
        have h := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one a)
        change arg z + Real.pi < ((n : ℝ) + 1) * d at h
        dsimp [t]
        linarith only [h]
      have harg : θ n + (t - Real.pi / 2) = arg z := by
        dsimp [θ, t]
        ring
      refine Set.mem_smul_set.2 ⟨(‖z‖ : ℂ) * exp (((t - Real.pi / 2 : ℝ) : ℂ) * I), ?_, ?_⟩
      · change |((‖z‖ : ℂ) * exp (((t - Real.pi / 2 : ℝ) : ℂ) * I)).re| ≤ ε
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi_div_two,
          abs_mul, abs_of_nonneg (norm_nonneg z)]
        calc
          ‖z‖ * |Real.sin t| ≤ ‖z‖ * d := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
            exact Real.abs_sin_le_abs.trans (by simpa only [abs_of_nonneg ht₀] using ht₁.le)
          _ ≤ ε⁻¹ * d := mul_le_mul_of_nonneg_right hz hd.le
          _ = ε := by
            dsimp [d]
            field_simp
      · change exp ((θ n : ℂ) * I) *
          ((‖z‖ : ℂ) * exp (((t - Real.pi / 2 : ℝ) : ℂ) * I)) = z
        rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, harg]
        exact Complex.norm_mul_exp_arg_mul_I z
