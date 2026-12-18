import OMAStatements.S_mo_452101

open OMA.S_mo_452101

namespace OMA.P_mo_452101

theorem summableOrdered (x y : ℂ) (hx : 1 < ‖x‖) (hxy : ‖y‖ < ‖x‖) :
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
  have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
  have hdiff : 0 < ‖x‖ - ‖y‖ := sub_pos.mpr hxy
  have hgeom : Summable (fun i : ℕ => (‖x‖⁻¹) ^ i) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hxpos.le) (inv_lt_one_of_one_lt₀ hx)
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_
    (hgeom.mul_left (‖x‖ - ‖y‖)⁻¹)
  intro i
  have hpow := pow_le_pow_left₀ (norm_nonneg y) hxy.le i
  have hbound : (‖x‖ - ‖y‖) * ‖x‖ ^ i ≤ ‖x ^ (i + 1) - y ^ (i + 1)‖ := by
    calc
      (‖x‖ - ‖y‖) * ‖x‖ ^ i ≤ ‖x‖ ^ (i + 1) - ‖y‖ ^ (i + 1) := by
        rw [sub_mul, pow_succ', pow_succ' ‖y‖]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left hpow (norm_nonneg y)) _
      _ ≤ _ := by simpa only [norm_pow] using norm_sub_norm_le (x ^ (i + 1)) (y ^ (i + 1))
  have hpos : 0 < (‖x‖ - ‖y‖) * ‖x‖ ^ i := mul_pos hdiff (pow_pos hxpos _)
  rw [one_div, norm_inv, inv_pow, ← mul_inv]
  exact (inv_le_inv₀ (hpos.trans_le hbound) hpos).2 hbound

end OMA.P_mo_452101

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  suffices hs : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) from
    ⟨hs.of_norm, hs⟩
  rcases lt_or_gt_of_ne hne with h | h
  · convert OMA.P_mo_452101.summableOrdered y x hy h using 1
    funext i
    rw [norm_div, norm_div, norm_sub_rev]
  · exact OMA.P_mo_452101.summableOrdered x y hx h
