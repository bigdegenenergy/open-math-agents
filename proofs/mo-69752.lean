import OMAStatements.S_mo_69752

open OMA.S_mo_69752
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_69752.main := by
  classical
  constructor
  · intro n c ω K θ hc hd
    have hsin (t : ℝ) : (∑ i, ∑ j, Real.sin (θ t j - θ t i)) = 0 := by
      have h : (∑ i, ∑ j, Real.sin (θ t j - θ t i)) =
          -(∑ i, ∑ j, Real.sin (θ t j - θ t i)) := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Real.sin_neg]
        congr 1
        ring
      linarith
    have hsum (t : ℝ) : HasDerivAt (fun s => ∑ i, θ s i / c i) (n * ω) t := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hd t i).div_const (c i))
      simp only [mul_div_cancel_left₀ _ (hc _), Finset.sum_add_distrib, ← Finset.mul_sum,
        hsin, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      exact h
    have hzero (t : ℝ) : HasDerivAt (fun s => (∑ i, θ s i / c i) - n * ω * s) 0 t := by
      change HasDerivAt ((fun s : ℝ => ∑ i, θ s i / c i) - (fun s : ℝ => n * ω * s)) 0 t
      simpa only [mul_one, sub_self] using (hsum t).sub ((hasDerivAt_id' t).const_mul ((n : ℝ) * ω))
    have hcons (t : ℝ) : ∑ i, θ t i / c i = ∑ i, θ 0 i / c i + n * ω * t := by
      have h := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
        (fun s => (hzero s).deriv) t 0
      linarith
    refine ⟨hcons, ?_⟩
    intro Ω hΩ
    have hlim : Tendsto (fun t => ∑ i, (θ t i / t) / c i) atTop (nhds (∑ i, Ω / c i)) :=
      tendsto_finsetSum _ (fun i _ => (hΩ i).div_const (c i))
    have hlim' : Tendsto (fun t : ℝ => (∑ i, θ 0 i / c i) * t⁻¹ + n * ω) atTop
        (nhds ((0 : ℝ) + n * ω)) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (∑ i, θ 0 i / c i)).add_const (n * ω)
    have heq : (fun t : ℝ => (∑ i, θ 0 i / c i) * t⁻¹ + n * ω) =ᶠ[atTop]
        (fun t => ∑ i, (θ t i / t) / c i) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      calc
        _ = (∑ i, θ t i / c i) / t := by rw [hcons t]; field_simp <;> ring
        _ = _ := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    have he := tendsto_nhds_unique hlim (hlim'.congr' heq)
    simpa [div_eq_mul_inv, Finset.mul_sum] using he
  · let d : Fin 2 → ℝ := ![0, Real.pi / 6]
    let θ : ℝ → Fin 2 → ℝ := fun t i => 3 / 2 * t + d i
    refine ⟨θ, ?_, ?_⟩
    · intro t i
      have h : HasDerivAt (fun s => θ s i) (3 / 2) t := by
        simpa [θ] using ((hasDerivAt_id' t).const_mul (3 / 2 : ℝ)).add_const (d i)
      convert h using 1
      fin_cases i <;> simp [θ, d, Fin.sum_univ_two] <;>
        ring_nf <;> simp [Real.sin_neg, Real.sin_pi_div_six] <;> norm_num
    · intro t i
      simp [θ]
