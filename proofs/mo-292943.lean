import OMAStatements.S_mo_292943
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_292943 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_292943.main := by
  intro L t u_t u_tt u_x u_xx u_tx w' w'' hL ht htt htx hxt hxx hw hcont hEt hE0
    hwCont hwwCont heq htrace hboundary
  let density (s x : ℝ) := u_t s x ^ 2 + u_x s x ^ 2
  let rate (s x : ℝ) := u_t s x * u_tt s x + u_x s x * u_tx s x
  let flux (s : ℝ) := w' s * u_x s L
  have hrate : ContinuousOn (Function.uncurry rate) (Icc 0 t ×ˢ Icc 0 L) := hcont
  have htime (x : ℝ) (hx : x ∈ Icc 0 L) :
      (∫ s in (0 : ℝ)..t, rate s x) = (1 / 2 : ℝ) * (density t x - density 0 x) := by
    have hc : ContinuousOn (fun s => rate s x) (Icc 0 t) :=
      hrate.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, hx⟩)
    have hd (s : ℝ) (hs : s ∈ uIcc 0 t) :
        HasDerivAt (fun r => (1 / 2 : ℝ) * density r x) (rate s x) s := by
      rw [uIcc_of_le ht] at hs
      have h := (((htt s hs x hx).fun_pow 2).add ((htx s hs x hx).fun_pow 2)).const_mul
        (1 / 2 : ℝ)
      have hv : (1 / 2 : ℝ) *
          (2 * u_t s x ^ (2 - 1 : ℕ) * u_tt s x + 2 * u_x s x ^ (2 - 1 : ℕ) * u_tx s x) =
          rate s x := by
        norm_num [rate] <;> ring
      rw [← hv]
      exact h
    calc
      _ = (1 / 2 : ℝ) * density t x - (1 / 2 : ℝ) * density 0 x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (1 / 2 : ℝ) * density s x)
          hd (hc.intervalIntegrable_of_Icc ht)
      _ = _ := by ring
  have hspace (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ x in (0 : ℝ)..L, rate s x) = flux s := by
    have hc : ContinuousOn (rate s) (Icc 0 L) :=
      hrate.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hs, hx⟩)
    have hd (x : ℝ) (hx : x ∈ uIcc 0 L) :
        HasDerivAt (fun y => u_t s y * u_x s y) (rate s x) x := by
      rw [uIcc_of_le hL] at hx
      have hv : u_tx s x * u_x s x + u_t s x * u_xx s x = rate s x := by
        dsimp [rate]
        rw [heq s hs x hx]
        ring
      rw [← hv]
      exact (hxt s hs x hx).mul (hxx s hs x hx)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hL)]
    simp [flux, (htrace s hs).1, (htrace s hs).2]
  have hswap :
      (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, rate s x) =
        ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, rate s x := by
    apply intervalIntegral_intervalIntegral_swap
    rw [uIoc_of_le ht, uIoc_of_le hL]
    exact (hrate.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun _ h => ⟨Ioc_subset_Icc_self h.1, Ioc_subset_Icc_self h.2⟩)
  have hWave :
      (∫ s in (0 : ℝ)..t, flux s) =
        (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..L, density t x) - ∫ x in (0 : ℝ)..L, density 0 x) := by
    calc
      _ = (∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, rate s x) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        exact fun s hs => (hspace s hs).symm
      _ = (∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, rate s x) := hswap
      _ = (∫ x in (0 : ℝ)..L, (1 / 2 : ℝ) * (density t x - density 0 x)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hL]
        exact htime
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          (hEt.intervalIntegrable_of_Icc hL) (hE0.intervalIntegrable_of_Icc hL)]
  have hBoundary :
      (∫ s in (0 : ℝ)..t, w' s * w'' s) =
        (1 / 2 : ℝ) * (w' t) ^ 2 - (1 / 2 : ℝ) * (w' 0) ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (1 / 2 : ℝ) * (w' s) ^ 2) _
      ((hwCont.mul hwwCont).intervalIntegrable_of_Icc ht)
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hv : (1 / 2 : ℝ) * (2 * w' s ^ (2 - 1 : ℕ) * w'' s) = w' s * w'' s := by
      norm_num <;> ring
    change HasDerivAt (fun r => (1 / 2 : ℝ) * (w' r) ^ 2) (w' s * w'' s) s
    rw [← hv]
    exact ((hw s hs).fun_pow 2).const_mul (1 / 2 : ℝ)
  have hFluxCont : ContinuousOn flux (Icc 0 t) := by
    have hux : ContinuousOn (fun s => u_x s L) (Icc 0 t) :=
      fun s hs => (htx s hs L ⟨hL, le_rfl⟩).continuousAt.continuousWithinAt
    exact hwCont.mul hux
  have hDiss :
      (∫ s in (0 : ℝ)..t, flux s) + (∫ s in (0 : ℝ)..t, w' s * w'' s) =
        -(∫ s in (0 : ℝ)..t, (w' s) ^ 2) := by
    rw [← intervalIntegral.integral_add (g := fun s => w' s * w'' s)
      (hFluxCont.intervalIntegrable_of_Icc ht)
      ((hwCont.mul hwwCont).intervalIntegrable_of_Icc ht), ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    have hb := congrArg (fun y : ℝ => w' s * y) (hboundary s hs)
    dsimp [flux]
    nlinarith only [hb]
  have hEnergy : coupledEnergy L u_t u_x w' t - coupledEnergy L u_t u_x w' 0 =
      -(∫ s in (0 : ℝ)..t, (w' s) ^ 2) := by
    rw [hWave, hBoundary] at hDiss
    change (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, density t x) + (1 / 2 : ℝ) * (w' t) ^ 2 -
      ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, density 0 x) + (1 / 2 : ℝ) * (w' 0) ^ 2) = _
    linarith only [hDiss]
  exact ⟨hEnergy, sub_nonpos.mp (hEnergy.trans_le (neg_nonpos.mpr
    (intervalIntegral.integral_nonneg_of_forall ht (fun s => sq_nonneg (w' s)))))⟩
