import OMAStatements.S_mo_137537
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_137537
open Set MeasureTheory intervalIntegral

namespace OMA.P_mo_137537

lemma young_bound {a : ℝ} (ha : 0 < a) (r s : ℝ) :
    r * s ≤ (a / 2) * s ^ 2 + (1 / (2 * a)) * r ^ 2 := by
  rw [one_div_mul_eq_div, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) ha)).2
  nlinarith only [sq_nonneg (a * s - r)]

end OMA.P_mo_137537

open OMA.P_mo_137537

theorem OMA.solution : type_of% @OMA.S_mo_137537.main := by
  constructor
  · intro L a u c d e r hL ha hc hd hdc hec hrc heq h0 h1
    have hcc := HasDerivAt.continuousOn hc
    have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) :
        IntervalIntegrable f volume 0 L := hf.intervalIntegrable_of_Icc hL
    have hcongr {f g : ℝ → ℝ} (hfg : EqOn f g (Icc 0 L)) :
        (∫ x in 0..L, f x) = ∫ x in 0..L, g x := by
      apply integral_congr
      rwa [uIcc_of_le hL]
    have hds : IntervalIntegrable (fun x ↦ d x ^ 2) volume 0 L := hint (hdc.pow 2)
    have hcs : IntervalIntegrable (fun x ↦ c x ^ 2) volume 0 L := hint (hcc.pow 2)
    have hecI : IntervalIntegrable (fun x ↦ e x * c x) volume 0 L := hint (hec.mul hcc)
    have hrcI : IntervalIntegrable (fun x ↦ r x * c x) volume 0 L := hint (hrc.mul hcc)
    have hAc : IntervalIntegrable (fun x ↦ a * c x ^ 2) volume 0 L :=
      hint (continuousOn_const.mul (hcc.pow 2))
    have hDrift : (∫ x in 0..L, (u * d x) * c x) = 0 := by
      calc
        _ = (u / 2) * (c L * c L) - (u / 2) * (c 0 * c 0) := by
          apply integral_eq_sub_of_hasDerivAt_of_le
            (f := fun x ↦ (u / 2) * (c x * c x)) (f' := fun x ↦ (u * d x) * c x) hL
          · exact continuousOn_const.mul (hcc.mul hcc)
          · intro x hx
            have hx' := hc x (Ioo_subset_Icc_self hx)
            have h : HasDerivAt (fun y ↦ (u / 2) * (c y * c y))
                ((u / 2) * (d x * c x + c x * d x)) x := (hx'.mul hx').const_mul (u / 2)
            rwa [show (u / 2) * (d x * c x + c x * d x) = (u * d x) * c x by ring] at h
          · exact hint ((continuousOn_const.mul hdc).mul hcc)
        _ = 0 := by simp [h0, h1]
    have hParts : (∫ x in 0..L, e x * c x + d x ^ 2) = 0 := by
      calc
        _ = d L * c L - d 0 * c 0 := by
          apply integral_eq_sub_of_hasDerivAt_of_le
            (f := fun x ↦ d x * c x) (f' := fun x ↦ e x * c x + d x ^ 2) hL (hdc.mul hcc)
          · intro x hx
            have hx' := Ioo_subset_Icc_self hx
            rw [pow_two]
            exact (hd x hx').mul (hc x hx')
          · exact hecI.add hds
        _ = 0 := by simp [h0, h1]
    rw [integral_add hecI hds] at hParts
    have hPde : (∫ x in 0..L, (u * d x) * c x) =
        ∫ x in 0..L, (e x * c x - a * c x ^ 2) + r x * c x := by
      apply hcongr
      intro x hx
      change (u * d x) * c x = (e x * c x - a * c x ^ 2) + r x * c x
      rw [heq x hx]
      ring
    have hSub : IntervalIntegrable (fun x ↦ e x * c x - a * c x ^ 2) volume 0 L :=
      hecI.sub hAc
    rw [integral_add hSub hrcI, integral_sub hecI hAc,
      intervalIntegral.integral_const_mul, hDrift] at hPde
    have hEnergy : (∫ x in 0..L, d x ^ 2) + a * (∫ x in 0..L, c x ^ 2) =
        ∫ x in 0..L, r x * c x := by
      linarith only [hParts, hPde]
    refine ⟨hDrift, hEnergy, ?_, ?_⟩
    · have hC : IntervalIntegrable (fun x ↦ (a / 2) * c x ^ 2) volume 0 L :=
        hint (continuousOn_const.mul (hcc.pow 2))
      have hR : IntervalIntegrable (fun x ↦ (1 / (2 * a)) * r x ^ 2) volume 0 L :=
        hint (continuousOn_const.mul (hrc.pow 2))
      have hSum : IntervalIntegrable
          (fun x ↦ (a / 2) * c x ^ 2 + (1 / (2 * a)) * r x ^ 2) volume 0 L := hC.add hR
      have hy := integral_mono_on hL hrcI hSum (fun x _ ↦ young_bound ha (r x) (c x))
      rw [integral_add hC hR, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hy
      linarith only [hy, hEnergy]
    · intro hr x hx
      have hr0 : (∫ y in 0..L, r y * c y) = 0 := by
        calc
          _ = ∫ y in 0..L, (0 : ℝ) :=
            hcongr (fun y hy ↦ by change r y * c y = 0; rw [hr y hy, zero_mul])
          _ = 0 := by simp
      have hd0 : 0 ≤ ∫ y in 0..L, d y ^ 2 :=
        integral_nonneg_of_forall hL (fun y ↦ sq_nonneg (d y))
      have hc0 : 0 ≤ ∫ y in 0..L, c y ^ 2 :=
        integral_nonneg_of_forall hL (fun y ↦ sq_nonneg (c y))
      have hz : (∫ y in 0..L, c y ^ 2) = 0 := by
        by_contra hne
        have hp := mul_pos ha (lt_of_le_of_ne hc0 (Ne.symm hne))
        linarith only [hd0, hp, hr0, hEnergy]
      have hae := (integral_eq_zero_iff_of_le_of_nonneg_ae hL
        (Filter.Eventually.of_forall (fun y ↦ sq_nonneg (c y))) hcs).mp hz
      rcases hx.1.eq_or_lt with hx0 | hx0
      · simpa [← hx0] using h0
      have hxz := Measure.eqOn_Ioc_of_ae_eq volume hae
        ((hcc.pow 2).mono Ioc_subset_Icc_self)
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioc 0 L)) ⟨hx0, hx.2⟩
      have hxz' : c x ^ 2 = 0 := hxz
      simpa only [pow_two, mul_eq_zero, or_self] using hxz'
  · intro H n₀ n₁ b f a M c ha hb hf he
    rw [hb c, add_zero] at he
    have hle := (le_abs_self (f c)).trans hf
    have hy := young_bound ha M (n₀ c)
    rw [one_div_mul_eq_div] at hy
    linarith only [he, hle, hy]
