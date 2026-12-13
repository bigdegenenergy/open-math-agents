import OMAStatements.S_mo_422715
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Data.Real.Pointwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_422715
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_422715.main := by
  intro B _ _ U α hU _
  have quotient_le (F : ℂ → B) (hF : BddAbove (holderSet U α F))
      {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (hp : 0 < ‖z - w‖)
      (hd : ‖z - w‖ < 1) :
      ‖F z - F w‖ / ‖z - w‖ ^ α ≤ holderSeminorm U α F :=
    le_csSup hF ⟨z, hz, w, hw, hp, hd, rfl⟩
  have seminorm_nonneg (F : ℂ → B) (hF : BddAbove (holderSet U α F)) :
      0 ≤ holderSeminorm U α F := by
    unfold holderSeminorm
    rcases (holderSet U α F).eq_empty_or_nonempty with he | hn
    · rw [he, Real.sSup_empty]
    · obtain ⟨r, hr⟩ := hn
      apply le_trans _ (le_csSup hF hr)
      obtain ⟨z, hz, w, hw, hp, hd, rfl⟩ := hr
      exact div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hp α).le
  refine ⟨?_, ?_, ?_⟩
  · intro F G hF hG
    apply Real.sSup_le _ (add_nonneg (seminorm_nonneg F hF) (seminorm_nonneg G hG))
    rintro r ⟨z, hz, w, hw, hp, hd, rfl⟩
    simp only [Pi.add_apply]
    calc
      ‖F z + G z - (F w + G w)‖ / ‖z - w‖ ^ α
          ≤ (‖F z - F w‖ + ‖G z - G w‖) / ‖z - w‖ ^ α := by
            apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hp α).le
            rw [show F z + G z - (F w + G w) = (F z - F w) + (G z - G w) by abel]
            exact norm_add_le _ _
      _ ≤ holderSeminorm U α F + holderSeminorm U α G := by
        rw [add_div]
        exact add_le_add (quotient_le F hF hz hw hp hd) (quotient_le G hG hz hw hp hd)
  · intro c F _
    have quotient_smul (z w : ℂ) :
        ‖(c • F) z - (c • F) w‖ / ‖z - w‖ ^ α =
          ‖c‖ * (‖F z - F w‖ / ‖z - w‖ ^ α) := by
      simp only [Pi.smul_apply, ← smul_sub, norm_smul, mul_div_assoc]
    have hset : holderSet U α (c • F) = ‖c‖ • holderSet U α F := by
      ext r
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨z, hz, w, hw, hp, hd, rfl⟩
        exact ⟨_, ⟨z, hz, w, hw, hp, hd, rfl⟩, (quotient_smul z w).symm⟩
      · rintro ⟨q, ⟨z, hz, w, hw, hp, hd, rfl⟩, rfl⟩
        exact ⟨z, hz, w, hw, hp, hd, (quotient_smul z w).symm⟩
    rw [holderSeminorm, hset, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]
    rfl
  · intro F hF hzero
    have local_eq {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) (hd : dist z w < 1) :
        F z = F w := by
      by_contra hne
      have hzw : z ≠ w := fun h => hne (congrArg F h)
      have hp : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
      have hq := quotient_le F hF hz hw hp (by simpa only [dist_eq_norm] using hd)
      rw [hzero] at hq
      exact (not_lt_of_ge hq)
        (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (Real.rpow_pos_of_pos hp α))
    have eq_of_lt_pow (n : ℕ) :
        ∀ z ∈ U, ∀ w ∈ U, dist z w < (2 : ℝ) ^ n → F z = F w := by
      induction n with
      | zero =>
        intro z hz w hw hd
        exact local_eq hz hw (by simpa only [pow_zero] using hd)
      | succ n ih =>
        intro z hz w hw hd
        let m := midpoint ℝ z w
        have hm : m ∈ U := hU.midpoint_mem hz hw
        have hzm : dist z m = (2 : ℝ)⁻¹ * dist z w := by
          simpa only [m, Real.norm_two] using (dist_left_midpoint (𝕜 := ℝ) z w)
        have hmw : dist m w = (2 : ℝ)⁻¹ * dist z w := by
          simpa only [m, Real.norm_two] using (dist_midpoint_right (𝕜 := ℝ) z w)
        rw [pow_succ] at hd
        exact (ih z hz m hm (by rw [hzm]; linarith)).trans
          (ih m hm w hw (by rw [hmw]; linarith))
    intro z hz w hw
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist z w) (one_lt_two : (1 : ℝ) < 2)
    exact eq_of_lt_pow n z hz w hw hn
