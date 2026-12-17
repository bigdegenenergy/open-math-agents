import OMAReductions.R_mo_105966_R1

-- Credit: @bigdegenenergy.

open OMA.S_mo_105966 (AlgDegLE red)

private lemma degreeOne {K : Type} [CommRing K] (g : PowerSeries K)
    (A B : Polynomial K) (hB : B ≠ 0) (hg : (B : PowerSeries K) * g = A) :
    AlgDegLE K g 1 := by
  refine ⟨Polynomial.monomial 1 B - Polynomial.C A, ?_, ?_, ?_⟩
  · intro h
    apply hB
    simpa using congrArg (fun F : Polynomial (Polynomial K) => F.coeff 1) h
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : 1 ≠ n := ne_of_lt hn
    simp [Polynomial.coeff_monomial, Polynomial.coeff_C, h0, h1]
  · simp [Polynomial.eval_monomial, hg]

private lemma mapCoe {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (A : Polynomial R) :
    PowerSeries.map φ (A : PowerSeries R) = (A.map φ : PowerSeries S) := by
  ext n
  simp [PowerSeries.coeff_map]

theorem OMA.solution : OMA.R_mo_105966_R1.H1 := by
  intro f P Q hQ hf
  have hunit : IsUnit (Q : PowerSeries ℤ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [Polynomial.constantCoeff_coe, hQ]
    exact isUnit_one
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  let g : PowerSeries ℤ := v * (P : PowerSeries ℤ)
  have hg : (Q : PowerSeries ℤ) * g = (P : PowerSeries ℤ) := by
    change (Q : PowerSeries ℤ) * (v * (P : PowerSeries ℤ)) = (P : PowerSeries ℤ)
    rw [← mul_assoc, hv, one_mul]
  have heq {K : Type} [CommRing K] (φ : ℤ →+* K) :
      (Q.map φ : PowerSeries K) * PowerSeries.map φ g = (P.map φ : PowerSeries K) := by
    simpa only [map_mul, mapCoe] using congrArg (PowerSeries.map φ) hg
  have hne {K : Type} [CommRing K] [Nontrivial K] (φ : ℤ →+* K) : Q.map φ ≠ 0 := by
    intro hz
    have hc := congrArg (fun A : Polynomial K => A.coeff 0) hz
    simp [Polynomial.coeff_map, hQ] at hc
  have hqSeries : (Q.map (Int.castRingHom ℚ) : PowerSeries ℚ) ≠ 0 := by
    intro hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    simp [Polynomial.coeff_map, hQ] at hc
  have hRat : f = PowerSeries.map (Int.castRingHom ℚ) g :=
    mul_left_cancel₀ hqSeries (hf.trans (heq (Int.castRingHom ℚ)).symm)
  refine ⟨degreeOne f _ _ (hne (Int.castRingHom ℚ)) hf, ?_, ?_⟩
  · intro n
    rw [hRat, PowerSeries.coeff_map]
    simp
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    have hred : red p f = PowerSeries.map (Int.castRingHom (ZMod p)) g := by
      ext n
      rw [red, PowerSeries.coeff_mk, hRat, PowerSeries.coeff_map, PowerSeries.coeff_map]
      simp
    rw [hred]
    exact degreeOne _ _ _ (hne (Int.castRingHom (ZMod p))) (heq (Int.castRingHom (ZMod p)))
