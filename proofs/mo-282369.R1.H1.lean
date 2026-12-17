import OMAReductions.R_mo_282369_R1
import Mathlib

/-! Credit: @bigdegenenergy. -/

open NumberField
open scoped nonZeroDivisors

theorem OMA.solution : OMA.R_mo_282369_R1.H1 := by
  intro K _ _ hodd q I hq hI
  have hnorm : q ^ Module.finrank ℚ K = FractionalIdeal.absNorm I ^ 2 := by
    calc
      q ^ Module.finrank ℚ K = |Algebra.norm ℚ (algebraMap ℚ K q)| := by
        rw [Algebra.norm_algebraMap, abs_of_nonneg (pow_nonneg hq.le _)]
      _ = FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰
            (algebraMap ℚ K q)) := (FractionalIdeal.absNorm_span_singleton (𝓞 K) _).symm
      _ = FractionalIdeal.absNorm I ^ 2 := by rw [hI, map_pow]
  obtain ⟨m, hm⟩ := hodd.exists_bit1
  rw [hm, pow_add, pow_mul, pow_one] at hnorm
  refine ⟨FractionalIdeal.absNorm I / q ^ m, ?_⟩
  rw [div_pow, ← hnorm]
  have hn : q ^ m ≠ 0 := pow_ne_zero _ hq.ne'
  field_simp
  exact pow_right_comm q m 2
