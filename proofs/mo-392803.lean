import OMAStatements.S_mo_392803
import Mathlib.Analysis.Calculus.ContDiff.Operations

open OMA.S_mo_392803

namespace OMA.P_mo_392803

theorem parts {a b : ℝ} {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hdu : Continuous (deriv u)) (hdv : Continuous (deriv v))
    (ha : u a * v a = 0) (hb : u b * v b = 0) :
    (∫ x in a..b, u x * deriv v x) = -(∫ x in a..b, v x * deriv u x) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hu x).hasDerivAt) (fun x _ => (hv x).hasDerivAt)
    (hdu.intervalIntegrable a b) (hdv.intervalIntegrable a b)
  simpa [ha, hb, mul_comm] using h

end OMA.P_mo_392803

open OMA.P_mo_392803

theorem OMA.solution : type_of% @OMA.S_mo_392803.main := by
  intro a b μ D p φ hμ hD hp hφ hφa hφb hdφa hdφb
  let m : ℝ → ℝ := fun x => μ x * p x
  let d : ℝ → ℝ := fun x => D x * p x
  have hm : ContDiff ℝ 2 m := hμ.mul hp
  have hd : ContDiff ℝ 2 d := hD.mul hp
  have hdφ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hdd : ContDiff ℝ 1 (deriv d) := hd.deriv'
  have cm := hm.continuous_deriv (by decide)
  have cp := hφ.continuous_deriv (by decide)
  have drift : (∫ x in a..b, m x * deriv φ x) =
      -(∫ x in a..b, φ x * deriv m x) :=
    parts (hm.differentiable (by decide)) (hφ.differentiable (by decide))
      cm cp (by simp [hφa]) (by simp [hφb])
  have diffusion₁ : (∫ x in a..b, d x * deriv (deriv φ) x) =
      -(∫ x in a..b, deriv φ x * deriv d x) :=
    parts (hd.differentiable (by decide)) hdφ.differentiable_one
      hdd.continuous hdφ.continuous_deriv_one (by simp [hdφa]) (by simp [hdφb])
  have diffusion₂ : (∫ x in a..b, deriv d x * deriv φ x) =
      -(∫ x in a..b, φ x * deriv (deriv d) x) :=
    parts hdd.differentiable_one (hφ.differentiable (by decide))
      hdd.continuous_deriv_one cp (by simp [hφa]) (by simp [hφb])
  have diffusion : (∫ x in a..b, d x * deriv (deriv φ) x) =
      ∫ x in a..b, φ x * deriv (deriv d) x := by
    rw [diffusion₁]
    simpa only [mul_comm (deriv φ _) (deriv d _), neg_neg] using
      congrArg Neg.neg diffusion₂
  have adj : (∫ x in a..b, (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
      ∫ x in a..b, φ x * (-deriv m x + deriv (deriv d) x) := by
    calc
      _ = ∫ x in a..b, m x * deriv φ x + d x * deriv (deriv φ) x := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [m, d]
        ring
      _ = -(∫ x in a..b, φ x * deriv m x) +
          (∫ x in a..b, φ x * deriv (deriv d) x) := by
        rw [intervalIntegral.integral_add (f := fun x => m x * deriv φ x)
          (g := fun x => d x * deriv (deriv φ) x)
          ((hm.continuous.mul cp).intervalIntegrable a b)
          ((hd.continuous.mul hdφ.continuous_deriv_one).intervalIntegrable a b),
          drift, diffusion]
      _ = _ := by
        rw [← intervalIntegral.integral_neg]
        rw [← intervalIntegral.integral_add (f := fun x => -(φ x * deriv m x))
          (g := fun x => φ x * deriv (deriv d) x)
          ((hφ.continuous.mul cm).neg.intervalIntegrable a b)
          ((hφ.continuous.mul hdd.continuous_deriv_one).intervalIntegrable a b)]
        apply intervalIntegral.integral_congr
        intro x _
        ring
  refine ⟨adj, ?_⟩
  intro p_t hpt eq
  change (∫ x in a..b, φ x * (p_t x + deriv m x - deriv (deriv d) x)) = 0
  calc
    _ = ∫ x in a..b, φ x * p_t x - φ x * (-deriv m x + deriv (deriv d) x) := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = 0 := by
      rw [intervalIntegral.integral_sub (f := fun x => φ x * p_t x)
        (g := fun x => φ x * (-deriv m x + deriv (deriv d) x))
        ((hφ.continuous.mul hpt).intervalIntegrable a b)
        ((hφ.continuous.mul (cm.neg.add hdd.continuous_deriv_one)).intervalIntegrable a b),
        eq, adj, sub_self]
