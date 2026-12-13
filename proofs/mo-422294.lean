import OMAStatements.S_mo_422294
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open OMA.S_mo_422294

namespace OMA.P_mo_422294

theorem wave_deriv (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (a * (y : ℂ)))
      (a * Complex.exp (a * (x : ℂ))) x := by
  have h : HasDerivAt (fun z : ℂ => a * z) a (x : ℂ) :=
    hasDerivAt_const_mul a
  simpa only [mul_comm (Complex.exp (a * (x : ℂ))) a] using h.comp_ofReal.cexp

theorem wave_square (k : ℝ) :
    (Complex.I * (k : ℂ)) ^ 2 = -((k ^ 2 : ℝ) : ℂ) := by
  rw [mul_pow, Complex.I_sq, Complex.ofReal_pow, neg_one_mul]

theorem wave_deriv_again (a c : ℂ) (h : a ^ 2 = c) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a * Complex.exp (a * (y : ℂ)))
      (c * Complex.exp (a * (x : ℂ))) x := by
  simpa only [← mul_assoc, ← pow_two, h] using (wave_deriv a x).const_mul a

end OMA.P_mo_422294

open OMA.P_mo_422294

theorem OMA.solution : type_of% @OMA.S_mo_422294.main := by
  constructor
  · intro V E u v hu hv hu' hv'
    have hW (x : ℝ) : HasDerivAt (wronskian u v) 0 x := by
      have h := (((hu x).hasDerivAt.mul (hv' x)).sub
        ((hu' x).mul (hv x).hasDerivAt))
      have hz : deriv u x * deriv v x + u x * ((V x - E) * v x) -
          (((V x - E) * u x) * v x + deriv u x * deriv v x) = 0 := by ring
      rw [hz] at h
      exact h
    exact is_const_of_deriv_eq_zero (fun x => (hW x).differentiableAt)
      (fun x => (hW x).deriv)
  · intro V₀ E hE hVE k₁ k₂ R T ψ₁ ψ₂
    have hk₁ : 0 < k₁ := Real.sqrt_pos.2 hE
    have hk₂ : 0 < k₂ := Real.sqrt_pos.2 (sub_pos.2 hVE)
    have hs : k₁ + k₂ ≠ 0 := (add_pos hk₁ hk₂).ne'
    let a : ℂ := Complex.I * (k₁ : ℂ)
    let b : ℂ := Complex.I * (k₂ : ℂ)
    have ha : a ^ 2 = -(E : ℂ) := by
      rw [show a = Complex.I * (k₁ : ℂ) from rfl, wave_square, Real.sq_sqrt hE.le]
    have hb : b ^ 2 = (V₀ : ℂ) - (E : ℂ) := by
      rw [show b = Complex.I * (k₂ : ℂ) from rfl, wave_square,
        Real.sq_sqrt (sub_nonneg.2 hVE.le), Complex.ofReal_sub, neg_sub]
    have hm : (-a) ^ 2 = -(E : ℂ) := by
      rw [neg_sq, ha]
    have hd₁ : deriv ψ₁ = fun x : ℝ =>
        a * Complex.exp (a * (x : ℂ)) + (R : ℂ) * (-a * Complex.exp (-a * (x : ℂ))) := by
      funext x
      simpa only [ψ₁, a, neg_mul] using
        ((wave_deriv a x).fun_add ((wave_deriv (-a) x).const_mul (R : ℂ))).deriv
    have hd₂ : deriv ψ₂ = fun x : ℝ => (T : ℂ) * (b * Complex.exp (b * (x : ℂ))) := by
      funext x
      exact ((wave_deriv b x).const_mul (T : ℂ)).deriv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have h := (wave_deriv_again a (-(E : ℂ)) ha x).fun_add
        ((wave_deriv_again (-a) (-(E : ℂ)) hm x).const_mul (R : ℂ))
      have hc : -(E : ℂ) * Complex.exp (a * (x : ℂ)) +
          (R : ℂ) * (-(E : ℂ) * Complex.exp (-a * (x : ℂ))) = -(E : ℂ) * ψ₁ x := by
        simp only [ψ₁, a, neg_mul]
        ring
      rw [hc] at h
      rw [hd₁]
      exact h
    · intro x
      have h := (wave_deriv_again b ((V₀ : ℂ) - (E : ℂ)) hb x).const_mul (T : ℂ)
      have hc : (T : ℂ) * (((V₀ : ℂ) - (E : ℂ)) * Complex.exp (b * (x : ℂ))) =
          ((V₀ : ℂ) - (E : ℂ)) * ψ₂ x := by
        change _ = ((V₀ : ℂ) - (E : ℂ)) * ((T : ℂ) * Complex.exp (b * (x : ℂ)))
        ring
      rw [hc] at h
      rw [hd₂]
      exact h
    · have h : 1 + R = T := by
        change 1 + (k₁ - k₂) / (k₁ + k₂) = (2 * k₁) / (k₁ + k₂)
        field_simp [hs] <;> ring
      have hc := congrArg Complex.ofReal h
      simpa only [Complex.ofReal_add, Complex.ofReal_one, ψ₁, ψ₂, Complex.ofReal_zero,
        mul_zero, neg_zero, Complex.exp_zero, mul_one] using hc
    · have h : k₁ + R * (-k₁) = T * k₂ := by
        change k₁ + (k₁ - k₂) / (k₁ + k₂) * (-k₁) = (2 * k₁) / (k₁ + k₂) * k₂
        field_simp [hs] <;> ring
      have hc : (k₁ : ℂ) + (R : ℂ) * (-(k₁ : ℂ)) = (T : ℂ) * (k₂ : ℂ) := by
        simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg] using
          congrArg Complex.ofReal h
      rw [hd₁, hd₂]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      calc
        a + (R : ℂ) * -a = Complex.I * ((k₁ : ℂ) + (R : ℂ) * (-(k₁ : ℂ))) := by
          dsimp only [a]
          ring
        _ = (T : ℂ) * b := by rw [hc]; dsimp only [b]; ring
    · change ((k₁ - k₂) / (k₁ + k₂)) ^ 2 +
        (k₂ / k₁) * ((2 * k₁) / (k₁ + k₂)) ^ 2 = 1
      field_simp [hs, hk₁.ne'] <;> ring
