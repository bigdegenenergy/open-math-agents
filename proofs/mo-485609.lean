import OMAStatements.S_mo_485609
import Mathlib.Tactic

open OMA.S_mo_485609

namespace OMA.P_mo_485609

lemma constant_nonneg (p : ℝ) : 0 ≤ smoothConst p := by
  unfold smoothConst
  split
  · norm_num
  · exact Real.rpow_nonneg (div_nonneg (le_of_lt (lt_of_not_ge ‹¬ p ≤ 0›))
      (Real.exp_pos _).le) _

lemma exp_bound {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p) :
    x ^ p * Real.exp (-x) ≤ smoothConst p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [smoothConst, Real.exp_le_one_iff, hx.le]
  rw [smoothConst, if_neg hp.not_ge, Real.rpow_def_of_pos hx,
    Real.rpow_def_of_pos (div_pos hp (Real.exp_pos _)), ← Real.exp_add, Real.exp_le_exp,
    Real.log_div hp.ne' (Real.exp_ne_zero _), Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hp.le
  simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hh
  linarith

lemma error_bound {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    |Real.exp (-x) - 1| ≤ x ^ q := by
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
  by_cases h : x ≤ 1
  · have hex := Real.add_one_le_exp (-x)
    calc
      1 - Real.exp (-x) ≤ x := by linarith
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ q := Real.rpow_le_rpow_of_exponent_ge hx h hq1
  · calc
      1 - Real.exp (-x) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
      _ = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
      _ ≤ x ^ q := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hq

lemma rescale {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (p : ℝ) :
    l ^ p = t ^ p * (l / t) ^ p := by
  rw [← Real.mul_rpow ht.le (div_nonneg hl.le ht.le), mul_div_cancel₀ _ ht.ne']

lemma lift {N : ℕ} {lam u m : Fin N → ℝ} {a b C : ℝ}
    (hlam : ∀ k, 0 < lam k) (hC : 0 ≤ C)
    (hm : ∀ k, lam k ^ (b - a) * |m k| ≤ C) :
    scaleNorm lam b (fun k => m k * u k) ≤ C * scaleNorm lam a u := by
  unfold scaleNorm
  calc
    Real.sqrt (∑ k, lam k ^ (2 * b) * (m k * u k) ^ 2) ≤
        Real.sqrt (∑ k, C ^ 2 * (lam k ^ (2 * a) * u k ^ 2)) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro k _
      have h₀ : 0 ≤ lam k ^ (b - a) * |m k| :=
        mul_nonneg (Real.rpow_nonneg (hlam k).le _) (abs_nonneg _)
      have hs := (sq_le_sq₀ h₀ hC).mpr (hm k)
      have hsPow : (lam k ^ (b - a)) ^ 2 = lam k ^ (2 * (b - a)) := by
        rw [← Real.rpow_mul_natCast (hlam k).le]
        congr 1
        push_cast <;> ring
      rw [mul_pow, sq_abs, hsPow] at hs
      have hw : lam k ^ (2 * b) = lam k ^ (2 * (b - a)) * lam k ^ (2 * a) := by
        rw [← Real.rpow_add (hlam k)]
        congr 1
        ring
      have hu : 0 ≤ lam k ^ (2 * a) * u k ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (hlam k).le _) (sq_nonneg _)
      rw [hw]
      calc
        _ = (lam k ^ (2 * (b - a)) * m k ^ 2) * (lam k ^ (2 * a) * u k ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hs hu
    _ = _ := by rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

end OMA.P_mo_485609

open OMA.P_mo_485609

theorem OMA.solution : type_of% @OMA.S_mo_485609.main := by
  intro N lam u θ α β hlam hθ _ _
  have ht : 0 < θ := by linarith
  have hl (k : Fin N) : 0 < lam k := lt_of_lt_of_le zero_lt_one (hlam k)
  have hx (k : Fin N) : 0 < lam k / θ := div_pos (hl k) ht
  refine ⟨?_, ?_, ?_⟩
  · apply lift hl (mul_nonneg (constant_nonneg _) (Real.rpow_nonneg ht.le _))
    intro k
    rw [abs_of_pos (Real.exp_pos _)]
    by_cases hp : β - α ≤ 0
    · rw [smoothConst, if_pos hp, max_eq_right hp, Real.rpow_zero, mul_one]
      exact mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos (hlam k) hp)
        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx k).le))
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hp)), rescale (hl k) ht, mul_assoc, mul_comm (smoothConst _)]
      exact mul_le_mul_of_nonneg_left (exp_bound (hx k) (le_of_lt (lt_of_not_ge hp)))
        (Real.rpow_nonneg ht.le _)
  · intro hβα hgap
    have hm (k : Fin N) : lam k ^ (β - α) * |Real.exp (-(lam k / θ)) - 1| ≤ θ ^ (β - α) := by
      rw [rescale (hl k) ht, mul_assoc]
      conv_rhs => rw [← mul_one (θ ^ (β - α))]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
      calc
        _ ≤ (lam k / θ) ^ (β - α) * (lam k / θ) ^ (α - β) :=
          mul_le_mul_of_nonneg_left (error_bound (hx k) (sub_nonneg.mpr hβα) hgap)
            (Real.rpow_nonneg (hx k).le _)
        _ = 1 := by
          rw [← Real.rpow_add (hx k), show β - α + (α - β) = 0 by ring, Real.rpow_zero]
    simpa only [sub_mul, one_mul] using
      (lift (u := u) hl (Real.rpow_nonneg ht.le (β - α)) hm)
  · intro hp
    apply lift hl (mul_nonneg (constant_nonneg _) (Real.rpow_nonneg ht.le _))
    intro k
    rw [abs_of_nonneg (mul_nonneg (div_nonneg (hl k).le (sq_nonneg θ))
      (Real.exp_pos _).le), mul_comm (smoothConst _)]
    calc
      lam k ^ (β - α) * (lam k / θ ^ 2 * Real.exp (-(lam k / θ))) =
          θ ^ (β - α - 1) * ((lam k / θ) ^ (β - α + 1) * Real.exp (-(lam k / θ))) := by
        rw [rescale (hl k) ht, Real.rpow_sub_one ht.ne', Real.rpow_add_one (hx k).ne']
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_bound (hx k) hp) (Real.rpow_nonneg ht.le _)
