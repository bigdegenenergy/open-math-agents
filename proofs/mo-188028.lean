import OMAStatements.S_mo_188028
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open OMA.S_mo_188028
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_188028.main := by
  intro p L T ux uxt ut f hp hL hT hux huxt hut hf hder hweak
  have hp0 : p ≠ 0 := by linarith
  let flux : ℝ → ℝ := fun y => |y| ^ (p - 2) * y
  have hflux : Continuous flux := by
    have hcont : ContDiff ℝ 1 (fun y : ℝ => |y| ^ p) := by
      simpa only [Real.norm_eq_abs] using (contDiff_norm_rpow (E := ℝ) hp)
    have heq : flux = fun y => deriv (fun z : ℝ => |z| ^ p) y / p := by
      funext y
      rw [(hasDerivAt_abs_rpow y hp).deriv]
      dsimp [flux]
      field_simp
    rw [heq]
    exact hcont.continuous_deriv_one.div_const p
  let D : ℝ → ℝ → ℝ := fun t x => flux (ux t x) * uxt t x
  let E : ℝ → ℝ → ℝ := fun t x => (1 / p) * |ux t x| ^ p
  have hD : Continuous (Function.uncurry D) := (hflux.comp hux).mul huxt
  have hE : Continuous (Function.uncurry E) :=
    continuous_const.mul (hux.abs.rpow_const (fun _ => Or.inr (by linarith)))
  have hFTC (x : ℝ) : (∫ t in (0 : ℝ)..T, D t x) = E T x - E 0 x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      have hh := ((hasDerivAt_abs_rpow (ux t x) hp).comp t (hder t x)).const_mul (1 / p)
      have hcoef : (1 / p) * (p * |ux t x| ^ (p - 2) * ux t x * uxt t x) = D t x := by
        dsimp [D, flux]
        field_simp
      rw [← hcoef]
      exact hh
    · exact (hD.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have henergy : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, D t x) =
      (1 / p) * (∫ x in (0 : ℝ)..L, |ux T x| ^ p) -
        (1 / p) * (∫ x in (0 : ℝ)..L, |ux 0 x| ^ p) := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
    · simp_rw [hFTC]
      have hEi (t : ℝ) : IntervalIntegrable (E t) volume 0 L :=
        (hE.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hEi T) (hEi 0)]
      simp only [E, intervalIntegral.integral_const_mul]
    · exact (hD.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  let A : ℝ → ℝ → ℝ := fun t x => (ut t x) ^ 2
  let B : ℝ → ℝ → ℝ := fun t x => (f t x) ^ 2
  let C : ℝ → ℝ → ℝ := fun t x => f t x * ut t x
  let G : ℝ → ℝ → ℝ := fun t x => (1 / 2 : ℝ) * A t x + (1 / 2 : ℝ) * B t x
  have hA : Continuous (Function.uncurry A) := hut.pow 2
  have hB : Continuous (Function.uncurry B) := hf.pow 2
  have hC : Continuous (Function.uncurry C) := hf.mul hut
  have hG : Continuous (Function.uncurry G) := (continuous_const.mul hA).add (continuous_const.mul hB)
  have ci {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
      Continuous (fun t => ∫ x in (0 : ℝ)..L, g t x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
  have hi {g : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) (t : ℝ) :
      IntervalIntegrable (g t) volume 0 L :=
    (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hCG : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, C t x) ≤
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G t x) := by
    apply intervalIntegral.integral_mono_on hT ((ci hC).intervalIntegrable _ _)
      ((ci hG).intervalIntegrable _ _)
    intro t _
    apply intervalIntegral.integral_mono_on hL.le (hi hC t) (hi hG t)
    intro x _
    dsimp [C, G, A, B]
    nlinarith [sq_nonneg (f t x - ut t x)]
  have hsum : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, A t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, D t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, C t x) := by
    rw [← intervalIntegral.integral_add ((ci hA).intervalIntegrable _ _)
      ((ci hD).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun t _ => hweak t)
  have hhalf : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G t x) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, A t x) +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, B t x) := by
    have hpoint (t : ℝ) : (∫ x in (0 : ℝ)..L, G t x) =
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, A t x) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, B t x) := by
      unfold G
      rw [intervalIntegral.integral_add ((hi hA t).const_mul _) ((hi hB t).const_mul _)]
      simp only [intervalIntegral.integral_const_mul]
    simp_rw [hpoint]
    rw [intervalIntegral.integral_add (((ci hA).const_mul _).intervalIntegrable _ _)
      (((ci hB).const_mul _).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul]
  rw [hhalf, ← hsum, henergy] at hCG
  dsimp [A, B] at hCG
  linarith
