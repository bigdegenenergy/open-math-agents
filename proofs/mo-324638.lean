import OMAStatements.S_mo_324638

open OMA.S_mo_324638
open scoped Matrix.Norms.L2Operator

namespace OMA.P_mo_324638

variable {n : ℕ}

lemma star_fiberLie (a : FiberLie n) :
    star (a : FiberMatrix n) = -(a : FiberMatrix n) :=
  a.property

lemma orbit_derivative (a s : FiberLie n) (g : GaugeCurve a) :
    HasDerivAt (orbitValue g s) (fiberBracket a s) 0 := by
  change HasDerivAt (fun t => g.matrix t * (s : FiberMatrix n) * star (g.matrix t))
    (fiberBracket a s) 0
  have h := (g.velocity.mul_const (s : FiberMatrix n)).fun_mul g.velocity.star
  simpa only [fiberBracket, g.atZero, star_one, mul_one, one_mul,
    star_fiberLie, mul_neg, sub_eq_add_neg] using h

lemma quotient_derivative (a s : FiberLie n) (g : GaugeCurve a) :
    HasDerivAt (quotientValue g s) 0 0 := by
  have hconstant : quotientValue g s = fun _ => (s : FiberMatrix n) := by
    funext t
    simp only [quotientValue, orbitValue, mul_assoc,
      Unitary.star_mul_self_of_mem (g.isUnitary t), mul_one]
    rw [← mul_assoc, Unitary.star_mul_self_of_mem (g.isUnitary t), one_mul]
  rw [hconstant]
  exact hasDerivAt_const 0 (s : FiberMatrix n)

noncomputable def expCurve (a : FiberLie n) : GaugeCurve a where
  matrix t := NormedSpace.exp (t • (a : FiberMatrix n))
  isUnitary t := by
    let +nondep : NormedAlgebra ℚ (FiberMatrix n) := .restrictScalars ℚ ℂ _
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ((t • a).property)
  atZero := by rw [zero_smul, NormedSpace.exp_zero]
  velocity := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using
      hasDerivAt_exp_smul_const (a : FiberMatrix n) (0 : ℝ)

section

variable {T L : Type} [AddCommGroup T] [Module ℝ T] [AddCommGroup L] [Module ℝ L]
variable {C : Submodule ℝ L} (evaluate : L →ₗ[ℝ] FiberLie n)
variable (θ : T →ₗ[ℝ] L ⧸ C) (fundamental : L ⧸ C →ₗ[ℝ] T)
variable (B : T →ₗ[ℝ] Module.End ℝ (FiberLie n))

lemma vertical_bracket
    (hVert : ∀ (ξ : L) (s : FiberLie n) (g : GaugeCurve (evaluate ξ)),
      (B (fundamental (C.mkQ ξ)) s : FiberMatrix n) =
        deriv (orbitValue g s) 0 - deriv (quotientValue g s) 0)
    (ξ : L) (s : FiberLie n) :
    (B (fundamental (C.mkQ ξ)) s : FiberMatrix n) = fiberBracket (evaluate ξ) s := by
  let g := expCurve (evaluate ξ)
  calc
    _ = deriv (orbitValue g s) 0 - deriv (quotientValue g s) 0 := hVert ξ s g
    _ = _ := by
      rw [(orbit_derivative (evaluate ξ) s g).deriv,
        (quotient_derivative (evaluate ξ) s g).deriv, sub_zero]

lemma factor_difference (normalize : ∀ η, θ (fundamental η) = η)
    (hH : ∀ v, θ v = 0 → B v = 0)
    (hVert : ∀ (ξ : L) (s : FiberLie n),
      (B (fundamental (C.mkQ ξ)) s : FiberMatrix n) = fiberBracket (evaluate ξ) s) :
    ∃! Φ : L ⧸ C →ₗ[ℝ] Module.End ℝ (FiberLie n),
      B = Φ.comp θ ∧
        ∀ (ξ : L) (s : FiberLie n),
          (Φ (C.mkQ ξ) s : FiberMatrix n) = fiberBracket (evaluate ξ) s := by
  let Φ := B.comp fundamental
  have hcomp : B = Φ.comp θ := by
    apply LinearMap.ext
    intro v
    have hv := hH (v - fundamental (θ v)) (by rw [map_sub, normalize, sub_self])
    rw [map_sub, sub_eq_zero] at hv
    exact hv
  refine ⟨Φ, ⟨hcomp, hVert⟩, ?_⟩
  intro Ψ hΨ
  apply LinearMap.ext
  intro η
  have h := LinearMap.congr_fun (hΨ.1.symm.trans hcomp) (fundamental η)
  simpa only [LinearMap.comp_apply, normalize] using h

end

end OMA.P_mo_324638

open OMA.P_mo_324638

theorem OMA.solution : type_of% @OMA.S_mo_324638.main := by
  intro n _
  refine ⟨fun a s g => ⟨orbit_derivative a s g, quotient_derivative a s g⟩, ?_⟩
  intro T L _ _ _ _ C evaluate _ θ fundamental normalize B hH hVert
  exact factor_difference evaluate θ fundamental B normalize hH
    (vertical_bracket evaluate fundamental B hVert)
