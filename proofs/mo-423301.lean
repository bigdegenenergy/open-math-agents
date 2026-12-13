import OMAStatements.S_mo_423301
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

open OMA.S_mo_423301
open Set MeasureTheory

namespace OMA.P_mo_423301

lemma integrateParts {R : ℝ} (hR : 0 ≤ R) {u du v dv : ℝ → ℝ}
    (hu : ∀ x ∈ Icc 0 R, HasDerivAt u (du x) x)
    (hv : ∀ x ∈ Icc 0 R, HasDerivAt v (dv x) x)
    (hdu : ContinuousOn du (Icc 0 R)) (hdv : ContinuousOn dv (Icc 0 R))
    (h0 : u 0 * v 0 = 0) (hR' : u R * v R = 0) :
    (∫ x in (0 : ℝ)..R, u x * dv x) = -(∫ x in (0 : ℝ)..R, du x * v x) := by
  have hu' : ContinuousOn u (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hv' : ContinuousOn v (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu' hv'
    (by simpa [min_eq_left hR, max_eq_right hR] using
      (fun x (hx : x ∈ Ioo 0 R) => hu x (Ioo_subset_Icc_self hx)))
    (by simpa [min_eq_left hR, max_eq_right hR] using
      (fun x (hx : x ∈ Ioo 0 R) => hv x (Ioo_subset_Icc_self hx)))
    (hdu.intervalIntegrable_of_Icc hR) (hdv.intervalIntegrable_of_Icc hR)
  simpa only [h0, hR', sub_zero, zero_sub] using h

end OMA.P_mo_423301

open OMA.P_mo_423301

theorem OMA.solution : type_of% @OMA.S_mo_423301.main := by
  intro R t p pt b σ qx qxx bpx ρ f df ddf hR ht hf0 hf hdf cdf cddf
    hpt hq hqx hbp cqx cqxx cbpx cpt hpde hinit hboundary
  have cf : ContinuousOn f (Icc 0 R) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have spatial (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ x in (0 : ℝ)..R, f x * pt s x) =
        ∫ x in (0 : ℝ)..R, (b s x * df x + (σ s x) ^ 2 / 2 * ddf x) * p s x := by
    obtain ⟨hp0, hpR, hqxR⟩ := hboundary s hs
    have cq : ContinuousOn (fun x => (σ s x) ^ 2 * p s x) (Icc 0 R) :=
      fun x hx => (hq s hs x hx).continuousAt.continuousWithinAt
    have cbp : ContinuousOn (fun x => b s x * p s x) (Icc 0 R) :=
      fun x hx => (hbp s hs x hx).continuousAt.continuousWithinAt
    have i₁ := integrateParts hR hf (hqx s hs) cdf (cqxx s hs)
      (by simp [hf0]) (by simp [hqxR])
    have i₂ := integrateParts hR hdf (hq s hs) cddf (cqx s hs)
      (by simp [hp0]) (by simp [hpR])
    have i₃ := integrateParts hR hf (hbp s hs) cdf (cbpx s hs)
      (by simp [hf0]) (by simp [hpR])
    have hA := (continuousOn_const.mul (cf.mul (cqxx s hs)) :
      ContinuousOn (fun x => (1 / 2 : ℝ) * (f x * qxx s x)) (Icc 0 R))
    have hB := cf.mul (cbpx s hs)
    have hC := (continuousOn_const.mul (cddf.mul cq) :
      ContinuousOn (fun x => (1 / 2 : ℝ) * (ddf x * ((σ s x) ^ 2 * p s x))) (Icc 0 R))
    have hD := cdf.mul cbp
    calc
      _ = ∫ x in (0 : ℝ)..R, (1 / 2 : ℝ) * (f x * qxx s x) - f x * bpx s x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hR] at hx
        dsimp only
        rw [hpde s hs x hx]
        ring
      _ = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, f x * qxx s x) -
          (∫ x in (0 : ℝ)..R, f x * bpx s x) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_sub (hA.intervalIntegrable_of_Icc hR)
          (hB.intervalIntegrable_of_Icc hR)
      _ = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..R, ddf x * ((σ s x) ^ 2 * p s x)) +
          (∫ x in (0 : ℝ)..R, df x * (b s x * p s x)) := by rw [i₁, i₂, i₃, neg_neg, sub_neg_eq_add]
      _ = ∫ x in (0 : ℝ)..R, (b s x * df x + (σ s x) ^ 2 / 2 * ddf x) * p s x := by
        rw [← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.integral_add (hC.intervalIntegrable_of_Icc hR)
          (hD.intervalIntegrable_of_Icc hR)).symm.trans ?_
        apply intervalIntegral.integral_congr
        intro x _
        change (1 / 2 : ℝ) * (ddf x * ((σ s x) ^ 2 * p s x)) + df x * (b s x * p s x) = _
        dsimp only
        ring
  have timewise (x : ℝ) (hx : x ∈ Icc 0 R) :
      f x * (p t x - ρ x) = ∫ s in (0 : ℝ)..t, f x * pt s x := by
    have hslice : ContinuousOn (fun s => pt s x) (Icc 0 t) :=
      cpt.comp (Continuous.prodMk_left x).continuousOn (fun _ hs => ⟨hs, hx⟩)
    have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => f x * p r x) (f x * pt s x) s := by
      rw [uIcc_of_le ht]
      exact fun s hs => (hpt s hs x hx).const_mul (f x)
    have hcont : ContinuousOn (fun s => f x * pt s x) (Icc 0 t) :=
      continuousOn_const.mul hslice
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc ht),
      ← hinit x hx, mul_sub]
  have hprod : ContinuousOn (fun z : ℝ × ℝ => f z.2 * pt z.1 z.2)
      (Icc 0 t ×ˢ Icc 0 R) :=
    (cf.comp continuous_snd.continuousOn (fun _ hz => hz.2)).mul cpt
  have hint : IntegrableOn (fun z : ℝ × ℝ => f z.1 * pt z.2 z.1)
      (uIoc 0 R ×ˢ uIoc 0 t) := by
    rw [uIoc_of_le hR, uIoc_of_le ht]
    have hswap : ContinuousOn (fun z : ℝ × ℝ => f z.1 * pt z.2 z.1)
        (Icc 0 R ×ˢ Icc 0 t) :=
      hprod.comp continuous_swap.continuousOn (mapsTo_swap_prod _ _)
    exact (hswap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc
    _ = ∫ x in (0 : ℝ)..R, ∫ s in (0 : ℝ)..t, f x * pt s x := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact timewise x (uIcc_of_le hR ▸ hx)
    _ = ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..R, f x * pt s x :=
      intervalIntegral_intervalIntegral_swap (F := fun x s => f x * pt s x)
        hint
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact spatial s (uIcc_of_le ht ▸ hs)
