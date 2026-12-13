import OMAStatements.S_mo_289796

open OMA.S_mo_289796 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_289796.main := by
  intro M _ μ _ f e K hμ hK hf hf₂ hmean
  dsimp only
  let A := (μ Set.univ).toReal
  let b := 2 * Real.pi * (e : ℝ)
  let c := b / A
  change (b ^ 2 / A ≤ ∫ x, (f x) ^ 2 ∂μ) ∧
    ((∫ x, (f x) ^ 2 ∂μ = b ^ 2 / A) ↔ f =ᵐ[μ] fun _ => c) ∧
    (K * A = 4 * Real.pi → (|c| = K ↔ e = 2 ∨ e = -2))
  have hA : 0 < A := ENNReal.toReal_pos hμ (measure_ne_top μ _)
  have hc : c * A = b := div_mul_cancel₀ b hA.ne'
  have hlin : Integrable (fun x => (2 * c) * f x) μ := hf.const_mul _
  have hdiff : Integrable (fun x => (f x) ^ 2 - (2 * c) * f x) μ :=
    hf₂.sub hlin
  have hconst : Integrable (fun _ : M => c ^ 2) μ := integrable_const _
  have hexpand : (fun x => (f x - c) ^ 2) =
      (fun x => ((f x) ^ 2 - (2 * c) * f x) + c ^ 2) := by
    funext x
    ring
  have hsq : Integrable (fun x => (f x - c) ^ 2) μ := by
    rw [hexpand]
    exact (hf₂.sub hlin).add hconst
  have hint : (∫ x, (f x - c) ^ 2 ∂μ) = (∫ x, (f x) ^ 2 ∂μ) - b ^ 2 / A := by
    rw [hexpand, integral_add hdiff hconst, integral_sub hf₂ hlin,
      integral_const_mul, hmean, integral_const]
    change (∫ x, (f x) ^ 2 ∂μ) - (2 * c) * b + A * c ^ 2 =
      (∫ x, (f x) ^ 2 ∂μ) - b ^ 2 / A
    dsimp only [c]
    field_simp [hA.ne'] <;> ring
  have hnonneg : 0 ≤ (fun x => (f x - c) ^ 2) := fun x => sq_nonneg _
  have henergy : 0 ≤ (∫ x, (f x - c) ^ 2 ∂μ) :=
    integral_nonneg hnonneg
  have hzero := integral_eq_zero_iff_of_nonneg hnonneg hsq
  refine ⟨sub_nonneg.mp (hint ▸ henergy), ?_, ?_⟩
  · constructor
    · intro heq
      have ha := hzero.mp (by rw [hint, heq, sub_self])
      filter_upwards [ha] with x hx
      change (f x - c) ^ 2 = 0 at hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    · intro ha
      have hs : (fun x => (f x - c) ^ 2) =ᵐ[μ] 0 := by
        filter_upwards [ha] with x hx
        change (f x - c) ^ 2 = 0
        rw [hx, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sub_eq_zero.mp (hint ▸ hzero.mpr hs)
  · intro hGB
    have habs : |c| * A = (2 * Real.pi) * |(e : ℝ)| := by
      calc
        |c| * A = |c * A| := by rw [abs_mul, abs_of_pos hA]
        _ = (2 * Real.pi) * |(e : ℝ)| := by
          rw [hc]
          dsimp only [b]
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have habsiff : |c| = K ↔ |(e : ℝ)| = 2 := by
      constructor
      · intro heq
        rw [heq, hGB] at habs
        have hfactor : (2 * Real.pi) * (|(e : ℝ)| - 2) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (by positivity))
      · intro heq
        rw [heq] at habs
        have hfactor : (|c| - K) * A = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hA.ne')
    rw [habsiff]
    constructor
    · intro heq
      by_cases hn : 0 ≤ (e : ℝ)
      · left
        rw [abs_of_nonneg hn] at heq
        exact_mod_cast heq
      · right
        rw [abs_of_neg (lt_of_not_ge hn)] at heq
        have hneg : (e : ℝ) = -2 := by linarith
        exact_mod_cast hneg
    · rintro (rfl | rfl) <;> norm_num
