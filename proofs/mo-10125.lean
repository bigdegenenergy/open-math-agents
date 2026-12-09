import OMAStatements.S_mo_10125

open OMA.S_mo_10125
open TrivSqZeroExt

namespace OMA.P_mo_10125

set_option maxHeartbeats 2000000 in
theorem eventual {C K : Type} [CommRing C] [IsDomain C] [IsLocalRing C]
    [Field K] [Algebra C K] [IsFractionRing C K]
    [Module Cᵐᵒᵖ K] [IsCentralScalar C K]
    (t : C) (ht : t ≠ 0) (hu : ¬ IsUnit t) :
    type_of% @OMA.S_mo_10125.main := by
  let B := TrivSqZeroExt C K
  have hloc : IsLocalRing B := by
    apply IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add
    intro a b hab
    rw [isUnit_iff_isUnit_fst] at hab
    change IsUnit (a.fst + b.fst) at hab
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab).imp
      (isUnit_iff_isUnit_fst (x := a)).mpr (isUnit_iff_isUnit_fst (x := b)).mpr
  let f : B →+* B := RingHom.id B
  let g : B →+* B := (inlHom C K).comp (fstHom C C K).toRingHom
  refine ⟨B, B, inferInstance, inferInstance, hloc, hloc, f, g, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a h => h⟩
  · refine ⟨fun a h => ?_⟩
    change IsUnit (inl a.fst : B) at h
    exact isUnit_iff_isUnit_fst.mpr ((isUnit_inl_iff (M := K)).mp h)
  · intro h
    have hz := congrArg (fun k : B →+* B => (k (inr (1 : K))).snd) h
    change (1 : K) = 0 at hz
    exact one_ne_zero hz
  · intro R _ p hp
    have hun : ¬ IsUnit (inl t : B) := fun h => hu ((isUnit_inl_iff (M := K)).mp h)
    obtain ⟨n, hn⟩ := hp (inl t) hun
    have hc : algebraMap C K t ≠ 0 :=
      fun h => ht ((IsFractionRing.injective C K) (by simpa using h))
    have hk : ∀ m : K, p (inr m) = 0 := by
      intro m
      let d : K := ((algebraMap C K t)^n)⁻¹ * m
      have hd : (t^n) • d = m := by
        rw [Algebra.smul_def, map_pow]
        dsimp [d]
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc), one_mul]
      calc
        p (inr m) = p ((inl t : B)^n * inr d) := by
          rw [inl_pow, inl_mul_inr, hd]
        _ = 0 := by rw [map_mul, map_pow, hn, zero_mul]
    ext x
    change p x = p (inl x.fst)
    conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
    rw [map_add, hk, add_zero]

end OMA.P_mo_10125

theorem OMA.solution : type_of% @OMA.S_mo_10125.main := by
  apply OMA.P_mo_10125.eventual (K := FractionRing (MvPowerSeries Unit ℚ))
    (MvPowerSeries.X () : MvPowerSeries Unit ℚ)
  · intro h
    have hz := congrArg (MvPowerSeries.coeff (Finsupp.single () 1)) h
    simpa using hz
  · intro h
    have hu := MvPowerSeries.isUnit_iff_constantCoeff.mp h
    simpa using hu
