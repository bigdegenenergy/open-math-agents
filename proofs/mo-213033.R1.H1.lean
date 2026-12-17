import OMAReductions.R_mo_213033_R1

-- Credit: @bigdegenenergy

open WeierstrassCurve Polynomial NumberField
open scoped NumberField

private lemma noCubeRootOfThree (K : Type) [Field K] [NumberField K]
    (hd : ¬ (3 : ℤ) ∣ NumberField.discr K) (x : K) : x ^ 3 ≠ 3 := by
  intro hx
  have hxint : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n := 3) (by decide)
    rw [hx]
    simpa using (isIntegral_intCast (R := ℤ) (B := K) (3 : ℤ))
  let a : 𝓞 K := ⟨x, hxint⟩
  have ha : a ^ 3 = 3 := by
    apply RingOfIntegers.coe_injective (K := K)
    simp only [map_pow, map_ofNat]
    exact hx
  have hp : Prime (3 : ℤ) := by norm_num
  let p : Ideal ℤ := Ideal.span {3}
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : p.IsMaximal := Int.ideal_span_isMaximal_of_prime 3
  obtain ⟨P, hP, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p
  let : P.IsMaximal := hP
  let : P.LiesOver p := hOver
  have hmap : p.map (algebraMap ℤ (𝓞 K)) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    change p ≤ P.under ℤ
    rw [← Ideal.over_def (p := p) (P := P)]
  have hspan : p.map (algebraMap ℤ (𝓞 K)) = Ideal.span {3} := by
    simp [p, Ideal.map_span]
  have h3 : (3 : 𝓞 K) ∈ P := hmap (hspan.symm ▸ Ideal.subset_span (by simp))
  have haP : a ∈ P := hP.isPrime.mem_of_pow_mem 3 (ha.symm ▸ h3)
  have h3sq : (3 : 𝓞 K) ∈ P ^ 2 := by
    rw [← ha, pow_two P, show a ^ 3 = a * (a * a) by ring]
    exact Ideal.mul_mem_left _ a (Ideal.mul_mem_mul haP haP)
  have hne : p.ramificationIdx' P ≠ 1 :=
    (Ideal.ramificationIdx'_ne_one_iff hmap).2 (hspan.symm ▸ Ideal.span_le.mpr (by simpa using h3sq))
  let : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K) hp).mp hd P hP hOver
  apply hne
  have hp0 : p ≠ ⊥ := by simp [p]
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (p := p) (q := P) hp0]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem OMA.solution : OMA.R_mo_213033_R1.H1 := by
  classical
  unfold OMA.R_mo_213033_R1.H1
  intro K _ _ hd P hP
  cases P with
  | zero => rfl
  | some x y hxy =>
    have hn := eq_neg_of_add_eq_zero_left hP
    rw [Affine.Point.neg_some] at hn
    injection hn with _ hy
    have hy' : y = 0 := by
      simp [Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map] at hy
      linear_combination hy / 2
    have he := (Affine.equation_iff x y).mp hxy.left
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, hy'] at he
    exact (noCubeRootOfThree K hd x (by linear_combination -he)).elim
