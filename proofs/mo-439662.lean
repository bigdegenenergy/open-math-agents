import OMAStatements.S_mo_439662
import Mathlib.Analysis.Calculus.Deriv.Add

open OMA.S_mo_439662
open Set Filter
open scoped Topology

namespace OMA.P_mo_439662

lemma drift_zero : drift 0 = 0 := by
  simp [drift]

lemma drift_neg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : drift (-x) = -drift x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [drift]
  · have hn : -x < 0 := neg_lt_zero.mpr hx
    simp [drift, hx, hn, hx.not_gt, hn.not_gt]

lemma pos_nonneg (c t : ℝ) : 0 ≤ peanoPos c t := by
  by_cases h : t ≤ c
  · simp [peanoPos, h]
  · simpa [peanoPos, h] using sq_nonneg (t - c)

lemma pos_positive {c t : ℝ} (h : c < t) : 0 < peanoPos c t := by
  simpa [peanoPos, h.not_ge] using pow_pos (sub_pos.mpr h) 2

lemma square_deriv (c t : ℝ) :
    HasDerivAt (fun y : ℝ => (y - c) ^ 2) (2 * (t - c)) t := by
  simpa using (HasDerivAt.fun_pow (HasDerivAt.sub_const c (hasDerivAt_id' t)) 2)

lemma pos_deriv (c t : ℝ) : HasDerivAt (peanoPos c) (drift (peanoPos c t)) t := by
  rcases lt_trichotomy t c with h | rfl | h
  · rw [peanoPos, if_pos h.le, drift_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_pos (le_of_lt (show y < c from hy))
  · rw [show peanoPos t t = 0 by simp [peanoPos], drift_zero]
    have hleft : HasDerivWithinAt (peanoPos t) 0 (Iic t) t := by
      apply (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_mem
      · intro y hy
        exact if_pos (show y ≤ t from hy)
      · exact (le_rfl : t ≤ t)
    have hsquare : HasDerivAt (fun y : ℝ => (y - t) ^ 2) 0 t := by
      simpa using square_deriv t t
    have hright : HasDerivWithinAt (peanoPos t) 0 (Ici t) t := by
      apply hsquare.hasDerivWithinAt.congr_of_mem
      · intro y hy
        rcases (show t ≤ y from hy).eq_or_lt with rfl | hy
        · simp [peanoPos]
        · simp [peanoPos, hy.not_ge]
      · exact (le_rfl : t ≤ t)
    apply (hleft.union hright).hasDerivAt
    rw [Iic_union_Ici]
    exact univ_mem
  · have hvalue : drift (peanoPos c t) = 2 * (t - c) := by
      rw [drift, if_pos (pos_positive h), peanoPos, if_neg h.not_ge,
        Real.sqrt_sq (sub_nonneg.mpr h.le)]
    rw [hvalue]
    apply (square_deriv c t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_neg (show c < y from hy).not_ge

lemma pos_ne_of_lt {c d : ℝ} (h : c < d) : peanoPos c ≠ peanoPos d := by
  intro heq
  have hz : peanoPos c d = 0 := by
    simpa [peanoPos] using congrFun heq d
  exact (ne_of_gt (pos_positive h)) hz

end OMA.P_mo_439662

open OMA.P_mo_439662

theorem OMA.solution : type_of% @OMA.S_mo_439662.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    simpa only [drift_zero] using hasDerivAt_const t (0 : ℝ)
  · intro c hc
    have hz : peanoPos c 0 = 0 := if_pos hc
    refine ⟨hz, by simp [peanoNeg, hz], pos_deriv c, ?_⟩
    intro t
    rw [peanoNeg, drift_neg_of_nonneg (pos_nonneg c t)]
    exact HasDerivAt.neg (pos_deriv c t)
  · intro c d _ _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact pos_ne_of_lt h
    · exact (pos_ne_of_lt h).symm
  · intro c d _ _ heq
    have hp := pos_positive (lt_add_of_pos_right c (show (0 : ℝ) < 1 from zero_lt_one))
    have hn : peanoNeg d (c + 1) ≤ 0 := neg_nonpos.mpr (pos_nonneg d (c + 1))
    exact (not_lt_of_ge hn) ((congrFun heq (c + 1)) ▸ hp)
