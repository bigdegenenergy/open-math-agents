import OMAStatements.S_mo_483660
import Mathlib.Tactic.Linarith

open OMA.S_mo_483660

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_483660.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q v hq hv
    constructor
    · apply Quaternion.star_eq_neg.mp
      have hv' := Quaternion.star_eq_neg.mpr hv
      simp [star_mul, hv', mul_assoc]
    · simp [map_mul, Quaternion.normSq_star, hq]
  · intro q₁ q₂ v
    simp only [star_mul, mul_assoc]
  · intro q v₁ v₂ c
    constructor
    · simp only [mul_add, add_mul]
    · rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul, ← mul_assoc q,
        ← Quaternion.coe_commutes c q]
      simp only [mul_assoc]
  · intro q hq
    constructor
    · intro h
      have hunit : star q * q = 1 := by
        rw [Quaternion.star_mul_self, hq]
        rfl
      have commute (v : Quaternion ℝ) (hv : v.re = 0) : q * v = v * q := by
        calc
          q * v = (q * v * star q) * q := by rw [mul_assoc, hunit, mul_one]
          _ = v * q := by rw [h v hv]
      let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
      let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
      have hiJ : q.re * 0 - q.imI * 0 + q.imJ * 0 + q.imK * 1 =
          0 * q.imJ - 1 * q.imK + 0 * q.re + 0 * q.imI :=
        (Quaternion.imJ_mul q i).symm.trans <|
          (congrArg (fun z : Quaternion ℝ => z.imJ) (commute i rfl)).trans
            (Quaternion.imJ_mul i q)
      have hiK : q.re * 0 + q.imI * 0 - q.imJ * 1 + q.imK * 0 =
          0 * q.imK + 1 * q.imJ - 0 * q.imI + 0 * q.re :=
        (Quaternion.imK_mul q i).symm.trans <|
          (congrArg (fun z : Quaternion ℝ => z.imK) (commute i rfl)).trans
            (Quaternion.imK_mul i q)
      have hjK : q.re * 0 + q.imI * 1 - q.imJ * 0 + q.imK * 0 =
          0 * q.imK + 0 * q.imJ - 1 * q.imI + 0 * q.re :=
        (Quaternion.imK_mul q j).symm.trans <|
          (congrArg (fun z : Quaternion ℝ => z.imK) (commute j rfl)).trans
            (Quaternion.imK_mul j q)
      have hi : q.imI = 0 := by linarith only [hjK]
      have hj : q.imJ = 0 := by linarith only [hiK]
      have hk : q.imK = 0 := by linarith only [hiJ]
      have hs : q.re ^ 2 = 1 := by
        simpa [Quaternion.normSq_def', hi, hj, hk] using hq
      have hfactor : (q.re - 1) * (q.re + 1) = 0 := by nlinarith only [hs]
      rcases mul_eq_zero.mp hfactor with hpos | hneg
      · left
        exact Quaternion.ext _ _ (sub_eq_zero.mp hpos) hi hj hk
      · right
        have hre : q.re = -1 := by linarith only [hneg]
        apply Quaternion.ext
        · exact hre
        · simpa only [Quaternion.imI_neg, Quaternion.imI_one, neg_zero] using hi
        · simpa only [Quaternion.imJ_neg, Quaternion.imJ_one, neg_zero] using hj
        · simpa only [Quaternion.imK_neg, Quaternion.imK_one, neg_zero] using hk
    · rintro (heq | heq) v _
      · rw [heq, star_one, one_mul, mul_one]
      · rw [heq]
        have hstar : star (-1 : Quaternion ℝ) = -1 :=
          (star_neg (1 : Quaternion ℝ)).trans (congrArg Neg.neg (star_one (Quaternion ℝ)))
        calc
          _ = -(1 * v) * -1 := congrArg₂ (· * ·) (neg_mul (1 : Quaternion ℝ) v) hstar
          _ = (1 * v) * 1 := neg_mul_neg (1 * v) (1 : Quaternion ℝ)
          _ = v := by rw [one_mul, mul_one]
