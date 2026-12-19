import OMAStatements.S_mo_256361

open OMA.S_mo_256361 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_256361.main := by
  intro R _ _
  have hv : (v : S R) ≠ 0 := X_ne_zero
  have hsyzygy (a b : S R) :
      u * a + v * b = 0 ↔ ∃ t : S R, a = -v * t ∧ b = u * t := by
    constructor
    · intro h
      have ha : (X : Polynomial R) * a.coeff 0 = 0 := by
        simpa only [u, v, coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero,
          coeff_zero] using congrArg (fun f : S R => f.coeff 0) h
      rcases X_dvd_iff.mpr ((mul_eq_zero.mp ha).resolve_left X_ne_zero) with ⟨s, hs⟩
      change a = v * s at hs
      refine ⟨-s, by rw [hs]; ring, ?_⟩
      apply mul_left_cancel₀ hv
      rw [hs] at h
      linear_combination h
    · rintro ⟨t, rfl, rfl⟩
      ring
  refine ⟨?_, ?_, hsyzygy, ?_, ?_, ?_⟩
  · intro r
    exact ⟨C (C r), by simp [diag]⟩
  · intro f
    constructor
    · intro hf
      rcases X_dvd_iff.mpr (show (f.coeff 0).coeff 0 = 0 from hf) with ⟨c, hc⟩
      have hz : (f - u * C c).coeff 0 = 0 := by
        simp [u, coeff_C_mul, hc]
      rcases X_dvd_iff.mpr hz with ⟨b, hb⟩
      change f - u * C c = v * b at hb
      exact ⟨C c, b, by linear_combination hb⟩
    · rintro ⟨a, b, rfl⟩
      simp only [diag, u, v, coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero]
  · intro s t h
    have he : (-v : S R) * s = -v * t := congrArg Prod.fst h
    exact mul_left_cancel₀ (neg_ne_zero.mpr hv) he
  · intro a b
    constructor
    · intro h
      have hb : u * b + v * (-a) = 0 := by linear_combination h
      obtain ⟨t, ht, ha⟩ := (hsyzygy b (-a)).mp hb
      exact ⟨-t, by linear_combination -ha, by linear_combination ht⟩
    · rintro ⟨t, rfl, rfl⟩
      ring
  · rintro ⟨e⟩
    have hz (t : {t : S R // u * t = 0 ∧ v * t = 0}) : t.val = 0 :=
      (mul_eq_zero.mp t.property.2).resolve_left hv
    exact zero_ne_one (e.injective (Subtype.ext ((hz (e 0)).trans (hz (e 1)).symm)))
