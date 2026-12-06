import OMAStatements.S_mo_425283

open OMA.S_mo_425283 PowerSeries

namespace OMA.P_mo_425283

variable {R : Type} [CommRing R]

lemma hP (h : R⟦X⟧) : constantCoeff (reversionInput h) = 0 := by
  simp [reversionInput]

lemma hu_of (h : R⟦X⟧) : IsUnit (coeff 1 (reversionInput h)) := by
  change IsUnit (coeff (0 + 1) (X * invOfUnit h 1))
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_invOfUnit]
  simp

lemma T_eq (h : R⟦X⟧) (hu : IsUnit (coeff 1 (reversionInput h))) :
    narayanaTransform h =
      PowerSeries.mk (fun n => coeff (n + 1) ((reversionInput h).substInvOfIsUnit hu)) := rfl

lemma Q_eq (h : R⟦X⟧) (hu : IsUnit (coeff 1 (reversionInput h))) :
    (reversionInput h).substInvOfIsUnit hu = X * narayanaTransform h := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => rw [coeff_succ_X_mul, T_eq h hu, coeff_mk]

lemma subst_rev (h : R⟦X⟧) (hh : constantCoeff h = 1) (Y : R⟦X⟧) (hY : constantCoeff Y = 0) :
    (subst Y (reversionInput h) : R⟦X⟧) * (subst Y h : R⟦X⟧) = Y := by
  have hs := HasSubst.of_constantCoeff_zero' hY
  rw [← subst_mul hs, reversionInput, mul_assoc, invOfUnit_mul h 1 (by simp [hh]), mul_one,
    subst_X hs]

lemma T_spec (h : R⟦X⟧) (hh : constantCoeff h = 1) :
    narayanaTransform h = (subst (X * narayanaTransform h) h : R⟦X⟧) := by
  have hu := hu_of h
  have hY : constantCoeff (X * narayanaTransform h) = 0 := by simp
  have h1 := subst_substInvOfIsUnit_right (reversionInput h) (hP h) hu
  rw [Q_eq h hu] at h1
  have h2 := subst_rev h hh (X * narayanaTransform h) hY
  rw [h1] at h2
  exact (X_mul_cancel h2).symm

lemma T_unique (h G : R⟦X⟧) (hh : constantCoeff h = 1) (hG : G = (subst (X * G) h : R⟦X⟧)) :
    narayanaTransform h = G := by
  have hu := hu_of h
  have hY : constantCoeff (X * G) = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hY
  have e2 : (subst (X * G) h : R⟦X⟧) * (subst (X * G) (invOfUnit h 1) : R⟦X⟧) = 1 := by
    rw [← subst_mul hs, mul_invOfUnit h 1 (by simp [hh]), ← coe_substAlgHom hs, map_one]
  have h3 : (subst (X * G) (reversionInput h) : R⟦X⟧) = (X : R⟦X⟧) := by
    calc (subst (X * G) (reversionInput h) : R⟦X⟧)
        = (X * G) * (subst (X * G) (invOfUnit h 1) : R⟦X⟧) := by
          rw [reversionInput, subst_mul hs, subst_X hs]
      _ = X * (G * (subst (X * G) (invOfUnit h 1) : R⟦X⟧)) := mul_assoc _ _ _
      _ = X * ((subst (X * G) h : R⟦X⟧) * (subst (X * G) (invOfUnit h 1) : R⟦X⟧)) := by
          rw [← hG]
      _ = X := by rw [e2, mul_one]
  have hL := subst_substInvOfIsUnit_left (reversionInput h) (hP h) hu
  have hrev : HasSubst (reversionInput h) := HasSubst.of_constantCoeff_zero' (hP h)
  have key : X * G = (reversionInput h).substInvOfIsUnit hu := by
    calc X * G = (subst (X * G) (X : R⟦X⟧) : R⟦X⟧) := (subst_X hs).symm
      _ = (subst (X * G) (subst (reversionInput h) ((reversionInput h).substInvOfIsUnit hu)
            : R⟦X⟧) : R⟦X⟧) := by rw [hL]
      _ = (subst (subst (X * G) (reversionInput h) : R⟦X⟧)
            ((reversionInput h).substInvOfIsUnit hu) : R⟦X⟧) := by
          rw [subst_comp_subst_apply hrev hs]
      _ = (reversionInput h).substInvOfIsUnit hu := by rw [h3, X_subst]
  rw [Q_eq h hu] at key
  exact (X_mul_cancel key).symm

lemma cc_subst (f Y : R⟦X⟧) (hY : constantCoeff Y = 0) :
    constantCoeff (subst Y f : R⟦X⟧) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hY),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hY, zero_pow hd]

lemma cc_T (h : R⟦X⟧) (hh : constantCoeff h = 1) : constantCoeff (narayanaTransform h) = 1 := by
  rw [T_spec h hh, cc_subst _ _ (by simp), hh]

lemma comp_gen (h G F : R⟦X⟧) (hG : G = (subst ((X : R⟦X⟧) * G) h : R⟦X⟧))
    (hF : F = (subst ((X : R⟦X⟧) * F) G : R⟦X⟧)) :
    (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧) =
      (subst ((X : R⟦X⟧) * (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧))
        (subst (X ^ 2 : R⟦X⟧) h : R⟦X⟧) : R⟦X⟧) := by
  have S2 : HasSubst (X ^ 2 : R⟦X⟧) := HasSubst.X_pow two_ne_zero
  have hXF : HasSubst ((X : R⟦X⟧) * F) := HasSubst.of_constantCoeff_zero' (by simp)
  have hXG : HasSubst ((X : R⟦X⟧) * G) := HasSubst.of_constantCoeff_zero' (by simp)
  have hW : HasSubst ((X : R⟦X⟧) ^ 2 * (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧)) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hZ : HasSubst ((X : R⟦X⟧) * (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧)) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have e1 : (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧) =
      (subst ((X : R⟦X⟧) ^ 2 * (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧)) G : R⟦X⟧) := by
    conv_lhs => rw [hF]
    rw [subst_comp_subst_apply hXF S2, subst_mul S2, subst_X S2]
  have e2 : (subst ((X : R⟦X⟧) ^ 2 * (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧)) G : R⟦X⟧) =
      (subst (((X : R⟦X⟧) ^ 2 * (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧)) *
        (subst (X ^ 2 : R⟦X⟧) F : R⟦X⟧)) h : R⟦X⟧) := by
    conv_lhs => rw [hG]
    rw [subst_comp_subst_apply hXG hW, subst_mul hW, subst_X hW, ← e1]
  rw [subst_comp_subst_apply S2 hZ, subst_pow hZ, subst_X hZ]
  conv_lhs => rw [e1.trans e2]
  congr 1
  ring

lemma main_gen (h : R⟦X⟧) (hh : constantCoeff h = 1) (n : ℕ) :
    coeff n (narayanaTransform (narayanaTransform h)) =
      coeff (2 * n) (narayanaTransform (subst (X ^ 2 : R⟦X⟧) h : R⟦X⟧)) := by
  have hGc := cc_T h hh
  have h2c : constantCoeff (subst (X ^ 2 : R⟦X⟧) h : R⟦X⟧) = 1 := by
    rw [cc_subst _ _ (by simp)]; exact hh
  have key : narayanaTransform (subst (X ^ 2 : R⟦X⟧) h : R⟦X⟧) =
      (subst (X ^ 2 : R⟦X⟧) (narayanaTransform (narayanaTransform h)) : R⟦X⟧) :=
    T_unique _ _ h2c (comp_gen h _ _ (T_spec h hh) (T_spec _ hGc))
  rw [key, coeff_subst_X_pow two_ne_zero]
  simp [Nat.mul_div_cancel_left n two_pos]

end OMA.P_mo_425283

open OMA.P_mo_425283 in
theorem OMA.solution : type_of% @OMA.S_mo_425283.main := by
  intro n c
  have hcc : constantCoeff (weightSeries c) = 1 := by simp [weightSeries]
  have hW1 : weightSeries (fun k => narayana k c) = narayanaTransform (weightSeries c) := by
    refine PowerSeries.ext fun k => ?_
    simp only [weightSeries, narayana, coeff_mk]
    split_ifs with hk
    · subst hk
      rw [coeff_zero_eq_constantCoeff_apply]
      exact (cc_T _ hcc).symm
    · rfl
  have hW2 : weightSeries (fun k => if 2 ∣ k then c (k / 2) else 0) =
      (subst (X ^ 2 : (MvPolynomial ℕ ℤ)⟦X⟧) (weightSeries c) : (MvPolynomial ℕ ℤ)⟦X⟧) := by
    refine PowerSeries.ext fun k => ?_
    rw [coeff_subst_X_pow two_ne_zero]
    simp only [weightSeries, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases h2 : 2 ∣ k
      · have : k / 2 ≠ 0 := by omega
        simp [hk, h2, this]
      · simp [hk, h2]
  show coeff n (narayanaTransform (weightSeries _)) =
    coeff (2 * n) (narayanaTransform (weightSeries _))
  rw [hW1, hW2]
  exact main_gen _ hcc n
