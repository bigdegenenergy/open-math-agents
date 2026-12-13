import OMAStatements.S_mo_480054
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open OMA.S_mo_480054
open Set MeasureTheory Filter
open scoped Topology

namespace OMA.P_mo_480054

lemma energy_deriv {L : ℝ} (hL : 0 ≤ L) {u ut : ℝ → ℝ → ℝ}
    (hu : Continuous fun q : ℝ × ℝ => u q.1 q.2)
    (hut : Continuous fun q : ℝ × ℝ => ut q.1 q.2)
    (ht : ∀ t x, HasDerivAt (fun s => u s x) (ut t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, (u s x)^2)
      (∫ x in (0 : ℝ)..L, 2 * u t x * ut t x) t := by
  let S := Icc (t - 1) (t + 1)
  let F := fun s x => (u s x)^2
  let D := fun s x => 2 * u s x * ut s x
  have hF (s : ℝ) : Continuous (F s) :=
    (hu.comp (continuous_const.prodMk continuous_id)).pow 2
  have hD : Continuous fun q : ℝ × ℝ => D q.1 q.2 :=
    (continuous_const.mul hu).mul hut
  have hDs (s : ℝ) : Continuous (D s) :=
    hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := L))).bddAbove_image
    (hD.norm.continuousOn (s := S ×ˢ Icc 0 L))
  let μ := volume.restrict (Ioc 0 L)
  have hb : ∀ᵐ x ∂μ, ∀ s ∈ S, ‖D s x‖ ≤ C :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun x hx s hs =>
      hC ⟨(s, x), ⟨hs, ⟨hx.1.le, hx.2⟩⟩, rfl⟩
  have hd : ∀ᵐ x ∂μ, ∀ s ∈ S, HasDerivAt (fun r => F r x) (D s x) s :=
    Eventually.of_forall fun x s _ => by
      simpa [F, D] using (ht s x).fun_pow 2
  have hm : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hi (s : ℝ) : Integrable (F s) μ := ((hF s).intervalIntegrable 0 L).1
  have hc : Integrable (fun _ : ℝ => C) μ :=
    (continuous_const.intervalIntegrable 0 L).1
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hm
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) (hi t)
    (hDs t).aestronglyMeasurable hb hc hd).2
  simpa only [intervalIntegral.integral_of_le hL, F, D, μ] using h

end OMA.P_mo_480054

theorem OMA.solution : type_of% @OMA.S_mo_480054.main := by
  intro L M u ux ut Au V V' hL hM hu hut hux hAu hV hV' htime hspace hvdiff hbound hflux hdiss hpde
  let E := fun t => ∫ x in (0 : ℝ)..L, (u t x)^2
  let R := fun t => (∫ x in (0 : ℝ)..L, V' x * (u t x)^2) -
    2 * (∫ x in (0 : ℝ)..L, u t x * Au t x)
  have hus (t : ℝ) : Continuous (u t) :=
    hu.comp (continuous_const.prodMk continuous_id)
  have hDer (t : ℝ) : HasDerivAt E (R t) t := by
    let B := fun x => V' x * (u t x)^2
    let C := fun x => u t x * Au t x
    let P := fun x => B x + V x * (2 * u t x * ux t x)
    have hB : Continuous B := hV'.mul ((hus t).pow 2)
    have hC : Continuous C := (hus t).mul (hAu t)
    have hP : Continuous P :=
      hB.add (hV.mul ((continuous_const.mul (hus t)).mul (hux t)))
    have hBP : Continuous (fun x => B x - P x) := hB.sub hP
    have h2C : Continuous (fun x => 2 * C x) := continuous_const.mul hC
    have hfluxD (x : ℝ) : HasDerivAt (fun y => V y * (u t y)^2) (P x) x := by
      simpa [P, B] using (hvdiff x).fun_mul ((hspace t x).fun_pow 2)
    have hzero : (∫ x in (0 : ℝ)..L, P x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hfluxD x)
        (hP.intervalIntegrable 0 L), hflux t, sub_self]
    have heq : (∫ x in (0 : ℝ)..L, 2 * u t x * ut t x) = R t := by
      calc
        _ = ∫ x in (0 : ℝ)..L, (B x - P x) - 2 * C x := by
          apply intervalIntegral.integral_congr
          intro x _
          have hx : ut t x = -Au t x - V x * ux t x := by linarith [hpde t x]
          dsimp [P, B, C]
          rw [hx]
          ring
        _ = R t := by
          rw [intervalIntegral.integral_sub (hBP.intervalIntegrable 0 L)
            (h2C.intervalIntegrable 0 L),
            intervalIntegral.integral_sub (hB.intervalIntegrable 0 L) (hP.intervalIntegrable 0 L),
            intervalIntegral.integral_const_mul, hzero, sub_zero]
    rw [← heq]
    exact OMA.P_mo_480054.energy_deriv hL.le hu hut htime t
  have hle (t : ℝ) : R t ≤ M * E t := by
    have h : (∫ x in (0 : ℝ)..L, V' x * (u t x)^2) ≤ M * E t := by
      rw [show M * E t = ∫ x in (0 : ℝ)..L, M * (u t x)^2 from
        (intervalIntegral.integral_const_mul _ _).symm]
      exact intervalIntegral.integral_mono_on hL.le
        ((hV'.mul ((hus t).pow 2)).intervalIntegrable 0 L)
        ((continuous_const.mul ((hus t).pow 2)).intervalIntegrable 0 L)
        (fun x hx => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbound x hx)) (sq_nonneg _))
    dsimp [R]
    linarith [hdiss t]
  constructor
  · intro t
    exact ⟨hDer t, (hDer t).deriv.symm ▸ hle t⟩
  · intro t ht
    let G := fun s => Real.exp (-(M * s)) * E s
    have hG (s : ℝ) : HasDerivAt G
        (-(Real.exp (-(M * s)) * M) * E s + Real.exp (-(M * s)) * R s) s := by
      have hlin : HasDerivAt (fun r : ℝ => -(M * r)) (-M) s := by
        simpa using ((hasDerivAt_id s).const_mul M).fun_neg
      simpa [G, mul_neg] using hlin.exp.fun_mul (hDer s)
    have ha : Antitone G := by
      apply antitone_of_deriv_nonpos (fun s => (hG s).differentiableAt)
      intro s
      rw [(hG s).deriv]
      have hh := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(M * s))).le
        (sub_nonpos.mpr (hle s))
      linarith only [show -(Real.exp (-(M * s)) * M) * E s +
        Real.exp (-(M * s)) * R s = Real.exp (-(M * s)) * (R s - M * E s) by ring, hh]
    have hh : Real.exp (-(M * t)) * E t ≤ E 0 := by
      simpa [G] using ha ht
    rw [Real.exp_neg, ← div_eq_inv_mul] at hh
    simpa only [mul_comm] using (div_le_iff₀ (Real.exp_pos (M * t))).mp hh
