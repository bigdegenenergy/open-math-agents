import OMAStatements.S_mo_333528
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.Basic

-- Credit: @bigdegenenergy

open OMA.S_mo_333528

/-- Evaluate a real polynomial as the coefficient function of a smooth one-form. -/
private noncomputable def polynomialForm : Polynomial ℝ →ₗ[ℝ] C1 where
  toFun p := ⟨fun x => p.eval x, by
    show ContDiff ℝ (⊤ : ℕ∞) (fun x => p.eval x)
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (p.contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞))⟩
  map_add' p q := by
    apply Subtype.ext
    funext x
    exact Polynomial.eval_add
  map_smul' c p := by
    apply Subtype.ext
    funext x
    exact Polynomial.eval_smul c p x

/-- A polynomial one-form in the image of `d0` must vanish: its coefficient equals
its own derivative, which would have strictly smaller degree if it were nonzero. -/
private theorem polynomialForm_eq_zero_of_mem_range (p : Polynomial ℝ)
    (hp : polynomialForm p ∈ LinearMap.range d0) : p = 0 := by
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp hp
  have he : (f : ℝ → ℝ) = fun x => p.eval x := by
    have h : deriv (f : ℝ → ℝ) = fun x => p.eval x := congrArg Subtype.val hf
    rwa [f.2.2] at h
  have hsol : deriv (fun x => p.eval x) = (fun x => p.eval x) := by
    rw [← he]
    exact f.2.2
  have hder : p.derivative = p := Polynomial.funext fun x =>
    (p.hasDerivAt x).deriv.symm.trans (congrFun hsol x)
  by_contra hn
  have hlt := Polynomial.degree_derivative_lt hn
  rw [hder] at hlt
  exact (lt_irrefl _) hlt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333528.main) := by
  intro hfin
  let : FiniteDimensional ℝ (C1 ⧸ LinearMap.range d0) := hfin
  let j := (LinearMap.range d0).mkQ.comp polynomialForm
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro p hp
    exact polynomialForm_eq_zero_of_mem_range p
      ((Submodule.Quotient.mk_eq_zero (LinearMap.range d0)).mp hp)
  exact Polynomial.not_finite (FiniteDimensional.of_injective j hj)
