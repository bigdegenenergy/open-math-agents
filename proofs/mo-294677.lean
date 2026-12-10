import OMAStatements.S_mo_294677

open OMA.S_mo_294677
open scoped Matrix.Norms.Elementwise
open Matrix Set

namespace OMA.P_mo_294677

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def energy (A : M) : ℝ := 1 + ∑ j, (A 0 j)^2

theorem energy_pos (A : M) : 0 < energy A := by
  unfold energy
  positivity

theorem pair_bound (A : M) (i j : Fin 3) : |A 0 i| * |A 0 j| ≤ energy A := by
  have hi : (A 0 i)^2 ≤ ∑ k, (A 0 k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (A 0 k)) (Finset.mem_univ i)
  have hj : (A 0 j)^2 ≤ ∑ k, (A 0 k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (A 0 k)) (Finset.mem_univ j)
  unfold energy
  nlinarith [sq_nonneg (|A 0 i| - |A 0 j|), sq_abs (A 0 i), sq_abs (A 0 j)]

theorem length_bound (T : M →ₗ[ℝ] EuclideanSpace ℝ (Fin 9)) (K : NNReal)
    (hK : AntilipschitzWith K T) (γ : ℝ → M)
    (hc : ∀ i j, ContDiff ℝ 1 (fun t => γ t i j)) (hd : ∀ t, (γ t).det = 1) :
    Real.log (energy (γ 0)) - Real.log (energy (γ 1)) ≤ 18 * K * curveLength T γ := by
  let D : ℝ → M := fun t => Matrix.of fun i j => deriv (fun s => γ s i j) t
  let B : ℝ → M := fun t => (γ t)⁻¹ * D t
  let L : ℝ → ℝ := fun t => (K : ℝ) * ‖T (B t)‖
  let F : ℝ → ℝ := fun t => -Real.log (energy (γ t))
  let N : ℝ → ℝ := fun t => ∑ j, 2 * γ t 0 j * D t 0 j
  let G : ℝ → ℝ := fun t => - (N t / energy (γ t))
  have hγ : Continuous γ := continuous_matrix fun i j => (hc i j).continuous
  have hD : Continuous D := continuous_matrix fun i j => (hc i j).continuous_deriv_one
  have hB : Continuous B := by
    have he : (fun t => (γ t)⁻¹) = fun t => (γ t).adjugate := by
      funext t
      rw [Matrix.inv_def, hd]
      simp
    exact (he ▸ hγ.matrix_adjugate).matrix_mul hD
  have hL : Continuous L := continuous_const.mul (T.continuous_of_finiteDimensional.comp hB).norm
  have hE : Continuous (fun t => energy (γ t)) := by
    unfold energy
    fun_prop
  have hN : Continuous N := by
    unfold N
    apply continuous_finsetSum
    intro j hj
    exact (continuous_const.mul (hγ.matrix_elem 0 j)).mul (hD.matrix_elem 0 j)
  have hG : Continuous G := (hN.div hE fun t => (energy_pos _).ne').neg
  have hFG : ∀ t, HasDerivAt F (G t) t := by
    intro t
    have hs : HasDerivAt (fun s => energy (γ s)) (N t) t := by
      unfold energy N
      apply HasDerivAt.const_add
      apply HasDerivAt.fun_sum
      intro j hj
      have hh := ((hc 0 j).differentiable (by norm_num) t).hasDerivAt.fun_pow 2
      simpa [D, pow_one] using hh
    exact (hs.log (energy_pos _).ne').neg
  have hentry (t : ℝ) (i j : Fin 3) : |B t i j| ≤ L t := by
    exact (Matrix.norm_entry_le_entrywise_sup_norm (B t)).trans
      (ZeroHomClass.bound_of_antilipschitz T hK (B t))
  have hbound (t : ℝ) : G t ≤ 18 * L t := by
    have heq : γ t * B t = D t :=
      Matrix.mul_nonsing_inv_cancel_left _ _ (by rw [hd]; exact isUnit_one)
    have hN' : N t = ∑ j : Fin 3, ∑ i : Fin 3, (2 * γ t 0 j * γ t 0 i * B t i j) := by
      unfold N
      rw [← heq]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hneg : -N t ≤ 18 * energy (γ t) * L t := by
      rw [hN', ← Finset.sum_neg_distrib]
      calc
        _ ≤ ∑ j : Fin 3, ∑ i : Fin 3, (2 * energy (γ t) * L t) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_le_sum
          intro i hi
          calc
            _ ≤ |2 * γ t 0 j * γ t 0 i * B t i j| := neg_le_abs _
            _ = 2 * (|γ t 0 j| * |γ t 0 i|) * |B t i j| := by
              simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              ring
            _ ≤ _ := by
              gcongr
              · exact mul_nonneg (by norm_num) (energy_pos _).le
              · exact pair_bound _ _ _
              · exact hentry _ _ _
        _ = _ := by simp [Fin.sum_univ_three]; ring
    change -(N t / energy (γ t)) ≤ _
    rw [← neg_div]
    apply (div_le_iff₀ (energy_pos _)).2
    calc
      -N t ≤ 18 * energy (γ t) * L t := hneg
      _ = _ := by ring
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hG.intervalIntegrable 0 1) ((continuous_const.mul hL).intervalIntegrable 0 1)
    (fun t _ => hbound t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFG t)
    (hG.intervalIntegrable 0 1)] at hi
  change F 1 - F 0 ≤ ∫ t in (0 : ℝ)..1, 18 * ((K : ℝ) * ‖T (B t)‖) at hi
  simp only [intervalIntegral.integral_const_mul] at hi
  change -Real.log (energy (γ 1)) - -Real.log (energy (γ 0)) ≤
    18 * ((K : ℝ) * curveLength T γ) at hi
  rw [mul_assoc]
  linarith

end OMA.P_mo_294677

open OMA.P_mo_294677

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  intro T hT ε hε C
  obtain ⟨K, hK, hKL⟩ := T.injective_iff_antilipschitz.mp hT
  let E : M := !![0,1,0;0,0,0;0,0,0]
  let a : ℝ := ε / (2 * (‖T E‖ + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  let γ : ℝ → M := fun t => !![1,(1-t)*a,0;0,1,0;0,0,1]
  have hd (t : ℝ) : (γ t).det = 1 := by norm_num [γ, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  let x : Matrix.SpecialLinearGroup (Fin 3) ℝ := ⟨γ 0, hd 0⟩
  let q := Real.exp (18 * (K : ℝ) * (C * ε) + Real.log 2)
  let r : ℝ := (1 + q) / a
  have hq : 0 < q := Real.exp_pos _
  have hr : 0 < r := by dsimp [r]; positivity
  let y : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
    ⟨!![1,0,0;0,r,0;0,0,r⁻¹], by norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, hr.ne']⟩
  refine ⟨x,y,?_,?_⟩
  · have hg : (∀ i j, ContDiff ℝ 1 (fun t => γ t i j)) ∧ γ 0 = (x : M) ∧
        γ 1 = ((1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) : M) ∧ ∀ t, (γ t).det = 1 := by
      refine ⟨?_, rfl, ?_, hd⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [γ] <;> fun_prop
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [γ, Matrix.one_apply]
    have hD (t : ℝ) : (Matrix.of fun i j => deriv (fun s => γ s i j) t) = (-a) • E := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ, E, deriv_mul_const_field, deriv_const_sub, Matrix.smul_apply]
    have hM (t : ℝ) : γ t * ((-a) • E) = (-a) • E := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ, E, Matrix.mul_apply, Fin.sum_univ_three]
    have hbody (t : ℝ) : (γ t)⁻¹ * (Matrix.of fun i j => deriv (fun s => γ s i j) t) =
        (-a) • E := by
      rw [hD]
      calc
        _ = (γ t)⁻¹ * (γ t * ((-a) • E)) := by rw [hM]
        _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ (by rw [hd]; exact isUnit_one)
    have hlen : curveLength T γ = a * ‖T E‖ := by
      simp [curveLength, hbody, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    apply lt_of_le_of_lt (iInf_le_of_le γ (iInf_le _ hg))
    rw [hlen]
    apply (ENNReal.ofReal_lt_ofReal_iff hε).2
    dsimp [a]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [norm_nonneg (T E)]
  · unfold riemEDist
    refine le_iInf fun δ => le_iInf fun ⟨hc,h0,h1,hdδ⟩ => ?_
    apply ENNReal.ofReal_le_ofReal
    have H := length_bound T K hKL δ hc hdδ
    rw [h0,h1] at H
    have e0 : energy ((x*y : Matrix.SpecialLinearGroup (Fin 3) ℝ) : M) = 2 + (a*r)^2 := by
      change energy (γ 0 * (!![1,0,0;0,r,0;0,0,r⁻¹] : M)) = _
      simp [energy, γ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      ring
    have e1 : energy (y : M) = 2 := by norm_num [energy, y, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    rw [e0,e1] at H
    have har : a*r = 1+q := by dsimp [r]; field_simp
    have hlog : 18 * (K : ℝ) * (C * ε) + Real.log 2 ≤ Real.log (2 + (a*r)^2) := by
      rw [← Real.log_exp (18 * (K : ℝ) * (C * ε) + Real.log 2)]
      change Real.log q ≤ _
      apply Real.log_le_log hq
      rw [har]
      nlinarith [sq_nonneg q]
    have hpos : 0 < 18 * (K : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hpos
    linarith
