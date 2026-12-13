import OMAStatements.S_mo_374274
import Mathlib.Analysis.Calculus.Deriv.Support

open OMA.S_mo_374274
open MeasureTheory Set Function

theorem OMA.solution : type_of% @OMA.S_mo_374274.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M hR _ φ _ hzero hbound
    have hab : -R ≤ R := by linarith
    have hs : support φ ⊆ Icc (-R) R := by
      intro x hx
      exact abs_le.mp (le_of_not_gt fun h => hx (hzero x h))
    have heq : (∫ x in Icc (-R) R, φ x) = ∫ x, φ x := by
      rw [← integral_indicator measurableSet_Icc, indicator_eq_self.mpr hs]
    rw [← heq, ← Real.norm_eq_abs]
    have hmass := norm_setIntegral_le_of_norm_le_const_ae
      (μ := volume) (s := Icc (-R) R) (f := φ)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound x)
    rw [Real.volume_real_Icc_of_le hab] at hmass
    convert hmass using 1 <;> ring
  · intro R hR f hd hc hzero
    have hs : support f ⊆ Icc (-R) R := by
      intro x hx
      exact abs_le.mp (le_of_not_gt fun h => hx (hzero x h.le))
    have ht : tsupport f ⊆ Icc (-R) R := closure_minimal hs isClosed_Icc
    have hds : support (deriv f) ⊆ Ioc (-(R + 1)) (R + 1) := by
      intro x hx
      obtain ⟨hl, hr⟩ := ht (support_deriv_subset hx)
      exact ⟨by linarith, by linarith⟩
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hds,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable _ _)]
    rw [hzero (R + 1) (by rw [abs_of_pos (by linarith)]; linarith),
      hzero (-(R + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), sub_self]
  · intro K hK
    obtain ⟨B, hB⟩ := hK.bddAbove
    let c : ℝ := B + 2
    let φ : ℝ → ℝ := fun x => max 0 (1 - |x - c|)
    have hc : Continuous φ := continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).abs))
    have hzero (x : ℝ) (hx : 1 ≤ |x - c|) : φ x = 0 :=
      max_eq_left (sub_nonpos.mpr hx)
    have hs : support φ ⊆ Icc (c - 1) (c + 1) := by
      intro x hx
      have h : |x - c| ≤ 1 := le_of_not_gt fun hn => hx (hzero x hn.le)
      obtain ⟨hl, hr⟩ := abs_le.mp h
      exact ⟨by linarith, by linarith⟩
    have hcomp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc hs
    refine ⟨φ, hc, ⟨|c| + 1, ?_⟩, ?_, ?_⟩
    · intro x hx
      apply hzero
      by_contra! hn
      have ht : |x| ≤ |x - c| + |c| := by
        simpa using (abs_add_le (x - c) c)
      linarith
    · intro x hx
      have hb : x ≤ B := hB hx
      exact hzero x (by dsimp [c]; rw [abs_of_nonpos (by linarith)]; linarith)
    · exact (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (μ := volume) hcomp (fun x => le_max_left _ _)
        (x := c) (by simp [φ])).ne'
