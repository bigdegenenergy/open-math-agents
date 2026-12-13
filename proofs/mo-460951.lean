import OMAStatements.S_mo_460951
import Mathlib.Algebra.Order.Archimedean.Basic

open OMA.S_mo_460951

theorem OMA.solution : type_of% @OMA.S_mo_460951.main := by
  intro p hp
  have hnorm : ‖(p : ℚ_[p])‖ < 1 :=
    Padic.norm_natCast_lt_one_iff.mpr (dvd_refl p)
  constructor
  · intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (padicIntSubgroup p) x
    have hpos : 0 < ‖q‖ + 1 :=
      add_pos_of_nonneg_of_pos (norm_nonneg q) zero_lt_one
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hpos) hnorm
    refine ⟨k, ?_⟩
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change ‖(p ^ k) • q‖ ≤ 1
    rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow]
    calc
      _ ≤ ‖(p : ℚ_[p])‖ ^ k * (‖q‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          (pow_nonneg (norm_nonneg _) _)
      _ ≤ 1 := (le_div_iff₀ hpos).mp (by simpa only [one_div] using hk.le)
  · intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (padicIntSubgroup p) x
    refine ⟨QuotientAddGroup.mk' (padicIntSubgroup p) (q / (p : ℚ_[p])), ?_⟩
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ q hp0]
