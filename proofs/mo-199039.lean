import OMAStatements.S_mo_199039
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open OMA.S_mo_199039 MeasureTheory
open scoped BigOperators ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_199039.main := by
  intro E _ _ _ P _ hm
  let e (f : E) (u : E →ₗ[ℝ] ℝ) : ℂ := Complex.exp (Complex.I * (u f : ℂ))
  have he (f : E) (u : E →ₗ[ℝ] ℝ) : ‖e f u‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have hi (f : E) : Integrable (e f) P := by
    have hc : Continuous (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) := by
      fun_prop
    exact Integrable.of_bound (hc.comp_aestronglyMeasurable (hm f)) 1
      (ae_of_all P fun u => (he f u).le)
  have hc (f : E) (u : E →ₗ[ℝ] ℝ) : e (-f) u = conj (e f u) := by
    simp [e, ← Complex.exp_conj]
  have hs (a b : E) (u : E →ₗ[ℝ] ℝ) : e (a - b) u = e a u * conj (e b u) := by
    rw [← hc]
    simp [e, sub_eq_add_neg, mul_add, Complex.exp_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [charFunc]
  · intro f
    calc
      ‖charFunc P f‖ ≤ ∫ u, ‖e f u‖ ∂P := norm_integral_le_integral_norm _
      _ = 1 := by simp [he]
  · intro f
    change (∫ u, e (-f) u ∂P) = conj (∫ u, e f u ∂P)
    simpa only [hc] using (integral_conj (μ := P) (f := e f))
  · intro n c f
    let q (j k : Fin n) (u : E →ₗ[ℝ] ℝ) :=
      c j * conj (c k) * e (f j - f k) u
    have hq (j k : Fin n) : Integrable (q j k) P :=
      (hi (f j - f k)).const_mul (c j * conj (c k))
    have hrow (j : Fin n) : Integrable (fun u => ∑ k, q j k u) P :=
      integrable_finsetSum _ fun k _ => hq j k
    have hsum : Integrable (fun u => ∑ j, ∑ k, q j k u) P :=
      integrable_finsetSum _ fun j _ => hrow j
    have hsplit :
        (∫ u, ∑ j, ∑ k, q j k u ∂P) =
          ∑ j, ∑ k, c j * star (c k) * charFunc P (f j - f k) := by
      rw [integral_finsetSum _ (fun j _ => hrow j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun k _ => hq j k)]
      apply Finset.sum_congr rfl
      intro k _
      exact integral_const_mul _ _
    rw [← hsplit]
    change 0 ≤ RCLike.re (∫ u, ∑ j, ∑ k, q j k u ∂P)
    rw [← integral_re hsum]
    apply integral_nonneg
    intro u
    let z := ∑ j, c j * e (f j) u
    have hz : (∑ j, ∑ k, q j k u) = z * conj z := by
      dsimp only [z]
      rw [Finset.sum_mul, map_sum]
      simp only [Finset.mul_sum, q, hs, map_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ac_rfl
    change 0 ≤ RCLike.re (∑ j, ∑ k, q j k u)
    rw [hz, Complex.mul_conj']
    change 0 ≤ ((‖z‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
