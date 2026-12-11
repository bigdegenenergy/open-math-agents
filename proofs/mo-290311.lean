import OMAStatements.S_mo_290311

open OMA.S_mo_290311
open scoped BigOperators

namespace OMA.P_mo_290311

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

lemma square_sum (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (c : F) (hc : c ≠ 0) :
    (∑ y : F, ψ (c * y ^ 2)) =
      (quadraticChar F c : ℂ) * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
  let χ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hodd : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have hcount (z : F) : ((Finset.univ.filter fun y : F => y ^ 2 = z).card : ℂ) =
      (quadraticChar F z : ℂ) + 1 := by
    have hh := quadraticChar_card_sqrts hodd z
    rw [Set.toFinset_ofPred] at hh
    exact_mod_cast hh
  have hzero : (∑ z : F, ψ (c * z)) = 0 := by
    simpa [hc, mul_comm] using AddChar.sum_mulShift c hψ
  have hgauss : (∑ z : F, χ z * ψ (c * z)) = χ c * gaussSum χ ψ := by
    have h := gaussSum_mulShift χ ψ (Units.mk0 c hc)
    change χ c * (∑ z : F, χ z * ψ (c * z)) = gaussSum χ ψ at h
    have hs : χ c * χ c = 1 := by
      change (quadraticChar F c : ℂ) * (quadraticChar F c : ℂ) = 1
      rw [← pow_two]
      exact_mod_cast quadraticChar_sq_one hc
    rw [← h, ← mul_assoc, hs, one_mul]
  calc
    _ = ∑ z : F, ∑ _y ∈ Finset.univ.filter (fun y : F => y ^ 2 = z), ψ (c * z) :=
      (Finset.sum_fiberwise' Finset.univ (fun y : F => y ^ 2) (fun z => ψ (c * z))).symm
    _ = ∑ z : F, (χ z * ψ (c * z) + ψ (c * z)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcount, add_mul, one_mul, χ]
      rfl
    _ = _ := by rw [Finset.sum_add_distrib, hzero, add_zero, hgauss]; rfl

lemma salie_eq (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (a : F) :
    salie ψ a 1 = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ *
      ∑ y : F, if y ^ 2 = a then ψ y else 0 := by
  let χ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  let G := gaussSum χ ψ
  have hodd : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have hχ : χ ≠ 1 := MulChar.ringHomComp_ne_one_iff
    (Int.cast_injective (α := ℂ)) |>.mpr (quadraticChar_ne_one hodd)
  have hquad : χ.IsQuadratic := (quadraticChar_isQuadratic F).comp _
  have hG : G ^ 2 = χ (-1) * (Fintype.card F : ℂ) := gaussSum_sq hχ hquad hψ
  have hGne : G ≠ 0 := gaussSum_ne_zero_of_nontrivial
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hχ hψ
  have hminus : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  have hchar : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hinner (r : F) : (∑ y : F, ψ (r * (a - y ^ 2) + y)) =
      χ (-1) * G * (χ r * ψ (a * r + 1 / r)) := by
    by_cases hr : r = 0
    · subst r
      simpa [χ] using AddChar.sum_eq_zero_of_ne_one (ψ := ψ)
        (by simpa using hψ (a := 1) one_ne_zero)
    have he (y : F) : r * (a - y ^ 2) + y =
        (-r) * (y + 1 / r) ^ 2 + (a * r + 1 / r) := by
      field_simp
      linear_combination (y * r) * hchar
    simp_rw [he, AddChar.map_add_eq_mul, ← Finset.sum_mul]
    rw [show (∑ y : F, ψ ((-r) * (y + 1 / r) ^ 2)) = ∑ y : F, ψ ((-r) * y ^ 2) from
      Fintype.sum_bijective _ (AddGroup.addRight_bijective _) _ _ (fun _ => rfl)]
    rw [square_sum ψ hψ (-r) (neg_ne_zero.mpr hr)]
    change χ (-r) * G * _ = _
    rw [show -r = (-1) * r by simp, map_mul]
    ring
  have hd : χ (-1) * G * salie ψ a 1 =
      (Fintype.card F : ℂ) * ∑ y : F, if y ^ 2 = a then ψ y else 0 := by
    simp only [salie, Finset.mul_sum]
    change (∑ r : F, χ (-1) * G * (χ r * ψ (a * r + 1 / r))) = _
    simp_rw [← hinner]
    rw [Finset.sum_comm]
    simp_rw [AddChar.map_add_eq_mul, ← Finset.sum_mul, AddChar.sum_mulShift _ hψ,
      sub_eq_zero, eq_comm (a := a)]
    simp only [ite_mul, zero_mul, Finset.mul_sum, mul_ite]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul_eq_one hminus) hGne)
  rw [hd]
  have he : χ (-1) * G * G = (Fintype.card F : ℂ) := by
    rw [mul_assoc, ← pow_two, hG, ← mul_assoc, hminus, one_mul]
  rw [← mul_assoc, he]

lemma trace_cube [Fact (Nat.Prime 3)] [Algebra (ZMod 3) F] (t : F) :
    traceChar 3 F (t ^ 3 - t) = 1 := by
  have htr : Algebra.trace (ZMod 3) F (t ^ 3) = Algebra.trace (ZMod 3) F t := by
    apply (algebraMap (ZMod 3) F).injective
    rw [FiniteField.algebraMap_trace_eq_sum_pow, ← ZMod.pow_card (Algebra.trace (ZMod 3) F t),
      map_pow, FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_eq_fintype_card, ZMod.card,
      sum_pow_char]
    simp_rw [← pow_mul, Nat.mul_comm 3]
  change ZMod.stdAddChar (Algebra.trace (ZMod 3) F (t ^ 3 - t)) = 1
  rw [map_sub, htr, sub_self, AddChar.map_zero_eq_one]

end

end OMA.P_mo_290311

open OMA.P_mo_290311 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290311.main) := by
  classical
  intro h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdeg : ((X ^ 3 - X : (ZMod 3)[X]) ^ 2).natDegree = 6 := by
    rw [natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  obtain ⟨C, hC, hbound⟩ := h 3 (by decide) (ZMod 3) ((X ^ 3 - X) ^ 2) 1
    one_ne_zero (by exact ⟨0, 1, by simp⟩) (by
      intro c hc
      have hd := congrArg natDegree hc
      simp [hdeg] at hd)
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt (C ^ 2)
  let F := GaloisField 3 (m + 1)
  letI : Fintype F := Fintype.ofFinite F
  let ψ := traceChar 3 F
  let χ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  let G := gaussSum χ ψ
  have hψ : ψ.IsPrimitive := by
    apply AddChar.IsPrimitive.of_ne_one
    intro he
    have hzero (x : F) : Algebra.trace (ZMod 3) F x = 0 := by
      apply ZMod.injective_stdAddChar
      change ψ x = ZMod.stdAddChar 0
      simp [he]
    have hn := (traceForm_nondegenerate (ZMod 3) F).1 (1 : F)
    exact one_ne_zero (hn (fun x => by simpa [Algebra.traceForm_apply] using hzero x))
  have hodd : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have hχ : χ ≠ 1 := MulChar.ringHomComp_ne_one_iff
    (Int.cast_injective (α := ℂ)) |>.mpr (quadraticChar_ne_one hodd)
  have hnorm : ‖G‖ ^ 2 = (Fintype.card F : ℝ) := by
    have hh := gaussSum_mul_gaussSum_eq_card hχ hψ
    rw [← star_gaussSum_eq] at hh
    change G * star G = _ at hh
    rw [show star G = (starRingEnd ℂ) G from rfl, Complex.mul_conj'] at hh
    exact_mod_cast hh
  have hcard : (Fintype.card F : ℝ) > C ^ 2 := by
    refine hm.trans (Nat.cast_lt.mpr ?_)
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 (m + 1) (by omega)]
    exact (Nat.lt_succ_self m).trans (Nat.lt_pow_self (by decide))
  have hs (t y : F) (hy : y ^ 2 = (t ^ 3 - t) ^ 2) : ψ y = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hyt | hyt
    · rw [hyt]; exact trace_cube t
    · rw [hyt, AddChar.map_neg_eq_inv, trace_cube, inv_one]
  let roots (t : F) := Finset.univ.filter fun y : F => y ^ 2 = (t ^ 3 - t) ^ 2
  have hr (t : F) : 1 ≤ (roots t).card :=
    Finset.card_pos.mpr ⟨t ^ 3 - t, by simp [roots]⟩
  have hsum (t : F) : salie ψ ((t ^ 3 - t) ^ 2) 1 = G * ((roots t).card : ℂ) := by
    rw [salie_eq ψ hψ, ← Finset.sum_filter]
    congr 1
    exact (Finset.sum_congr rfl (fun y hy => hs t y (Finset.mem_filter.mp hy).2)).trans (by simp [roots])
  have hb := hbound F 1 one_ne_zero
  simp only [eval₂_one, one_ne_zero, if_false, div_one, eval₂_pow, eval₂_sub, eval₂_X] at hb
  change ‖∑ t : F, salie ψ ((t ^ 3 - t) ^ 2) 1‖ ≤ _ at hb
  simp_rw [hsum, ← Finset.mul_sum, Complex.norm_mul, ← Nat.cast_sum, Complex.norm_natCast] at hb
  have hle : Fintype.card F ≤ ∑ t : F, (roots t).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun t _ => hr t
  have hpos : (0 : ℝ) < Fintype.card F := by positivity
  have hlt : C < ‖G‖ := lt_of_not_ge fun he =>
    (not_le_of_gt (hnorm.symm ▸ hcard)) (pow_le_pow_left₀ (norm_nonneg G) he 2)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hlt hpos))
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (norm_nonneg G)).trans hb)
