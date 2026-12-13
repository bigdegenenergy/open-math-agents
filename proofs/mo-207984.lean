import OMAStatements.S_mo_207984

open OMA.S_mo_207984

namespace OMA.P_mo_207984

theorem integrand_nonneg {n : ℕ} (x w : Fin n → ℝ) (t : ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      w i * w j * ((1 / Real.pi) * Real.cos (2 * t * (x i - x j))) := by
  let a : Fin n → ℝ := fun i => w i * Real.cos (2 * t * x i)
  let b : Fin n → ℝ := fun i => w i * Real.sin (2 * t * x i)
  have hfactor : ∀ i j : Fin n,
      w i * w j * ((1 / Real.pi) * Real.cos (2 * t * (x i - x j))) =
      (1 / Real.pi) * (a i * a j + b i * b j) := by
    intro i j
    rw [mul_sub, Real.cos_sub]
    dsimp [a, b]
    ring
  simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_add_distrib, ← Fintype.sum_mul_sum]
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

end OMA.P_mo_207984

theorem OMA.solution : type_of% @OMA.S_mo_207984.main := by
  intro c hc
  have hinterval : -c ≤ c := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · subst y
      simp [sincKernel, intervalIntegral.integral_const, smul_eq_mul]
      ring
    · rw [if_neg h, sincKernel]
      have hd : x - y ≠ 0 := sub_ne_zero.mpr h
      have hk : 2 * (x - y) ≠ 0 := mul_ne_zero (by norm_num) hd
      have hcos : (∫ t in (-c)..c, Real.cos (2 * t * (x - y))) =
          ∫ t in (-c)..c, Real.cos (t * (2 * (x - y))) := by
        apply intervalIntegral.integral_congr
        intro t _
        change Real.cos (2 * t * (x - y)) = Real.cos (t * (2 * (x - y)))
        rw [show 2 * t * (x - y) = t * (2 * (x - y)) by ring]
      rw [hcos, intervalIntegral.integral_comp_mul_right Real.cos hk, integral_cos,
        smul_eq_mul, neg_mul, Real.sin_neg]
      rw [show c * (2 * (x - y)) = 2 * c * (x - y) by ring]
      field_simp [hd, Real.pi_ne_zero]
      <;> ring
  · intro x y
    unfold sincKernel
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    change Real.cos (2 * t * (x - y)) = Real.cos (2 * t * (y - x))
    rw [show 2 * t * (x - y) = -(2 * t * (y - x)) by ring, Real.cos_neg]
  · intro x y
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -c) (b := c) (C := 1) (f := fun t => Real.cos (2 * t * (x - y)))
      (fun t _ => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * t * (x - y)))
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hinterval),
      show c - -c = 2 * c by ring] at hbound
    rw [sincKernel, abs_mul, abs_of_nonneg (show 0 ≤ 1 / Real.pi by positivity)]
    calc
      _ ≤ (1 / Real.pi) * (2 * c) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring
  · intro n x w
    let f : Fin n → Fin n → ℝ → ℝ := fun i j t =>
      w i * w j * ((1 / Real.pi) * Real.cos (2 * t * (x i - x j)))
    have hcont (i j : Fin n) : Continuous (f i j) := by
      dsimp [f]
      fun_prop
    have hinner (i : Fin n) :
        (∫ t in (-c)..c, ∑ j : Fin n, f i j t) =
          ∑ j : Fin n, ∫ t in (-c)..c, f i j t :=
      intervalIntegral.integral_finsetSum fun j _ => (hcont i j).intervalIntegrable _ _
    have houter :
        (∫ t in (-c)..c, ∑ i : Fin n, ∑ j : Fin n, f i j t) =
          ∑ i : Fin n, ∫ t in (-c)..c, ∑ j : Fin n, f i j t :=
      intervalIntegral.integral_finsetSum fun i _ =>
        (continuous_finsetSum _ fun j _ => hcont i j).intervalIntegrable _ _
    have hnonneg : 0 ≤ ∫ t in (-c)..c, ∑ i : Fin n, ∑ j : Fin n, f i j t :=
      intervalIntegral.integral_nonneg_of_forall hinterval (OMA.P_mo_207984.integrand_nonneg x w)
    rw [houter] at hnonneg
    simp_rw [hinner, f, intervalIntegral.integral_const_mul] at hnonneg
    exact hnonneg
