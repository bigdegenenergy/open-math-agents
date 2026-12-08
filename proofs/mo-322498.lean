import OMAStatements.S_mo_322498

open OMA.S_mo_322498
open MvPolynomial

namespace OMA.P_mo_322498

noncomputable def d : CoxPoly :=
  X 0 ^ 5 * X 2 ^ 2 + X 1 ^ 3 * X 2 * X 3 + X 1 * X 3 ^ 2

lemma weight_d : IsWeightedHomogeneous coxWeight d (2, 5) := by
  have h0 := isWeightedHomogeneous_X (R := ℂ) coxWeight 0
  have h1 := isWeightedHomogeneous_X (R := ℂ) coxWeight 1
  have h2 := isWeightedHomogeneous_X (R := ℂ) coxWeight 2
  have h3 := isWeightedHomogeneous_X (R := ℂ) coxWeight 3
  have a := (h0.pow 5).mul (h2.pow 2)
  have b := ((h1.pow 3).mul h2).mul h3
  have c := h1.mul (h3.pow 2)
  exact (a.add b).add c

lemma smooth_d : smoothInCharts d := by
  intro i j z
  dsimp only
  fin_cases i <;> fin_cases j <;>
    simp [chartEquation, d, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
      pderiv_mul, pderiv_pow, pderiv_one, Pi.single_apply] <;>
    intro h <;> by_contra hh <;> push_neg at hh <;> obtain ⟨ha, hb⟩ := hh
  · have hz : (z 0) * (z 1)^2 = 0 := by
      linear_combination (3 * z 1 * hb - z 0 * ha) / 5
    rcases mul_eq_zero.mp hz with hz | hz
    · simp [hz] at h
    · have hz' := eq_zero_of_pow_eq_zero hz
      simp [hz'] at h
  · have hz : z 0 = 0 := by
      linear_combination (6*h - 3*z 1*hb - z 0*ha) / 5
    simp [hz] at ha
  · simp [ha] at h
    have hc : (1 : ℂ) = 0 := by
      linear_combination (1+2*z 1)*hb - 4*h
    exact one_ne_zero hc
  · by_cases hz : z 1 = 0
    · simp [hz] at hb
    · have hz' := ha hz
      simp [hz'] at hb

abbrev A := MvPolynomial (Fin 3) ℂ

noncomputable def k : A := X 0 ^ 3 * X 1 * X 2 + X 0 * X 2 ^ 2
noncomputable def p : Polynomial A := Polynomial.C (X 1 ^ 2) * Polynomial.X ^ 5 + Polynomial.C k

lemma coeff_p (n : ℕ) : p.coeff n = (if n = 5 then X 1 ^ 2 else 0) +
    (if n = 0 then k else 0) := by
  simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]

lemma degree_p : p.natDegree = 5 := by
  unfold p
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X_pow _ _ (pow_ne_zero _ (X_ne_zero _))
  · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow _ _ (pow_ne_zero _ (X_ne_zero _))]
    decide

lemma not_dvd_k : ¬ (X 1 : A) ∣ k := by
  intro h
  obtain ⟨r, hr⟩ := h
  have hh := congrArg (eval ![(1:ℂ), 0, 1]) hr
  simp [k] at hh

lemma primitive_p : p.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨s, hs⟩ := hr
  have h5 : r ∣ (X 1 : A)^2 := by
    refine ⟨s.coeff 5, ?_⟩
    have hh := congrArg (fun f : Polynomial A => f.coeff 5) hs
    simpa [coeff_p, Polynomial.coeff_C_mul] using hh
  have h0 : r ∣ k := by
    refine ⟨s.coeff 0, ?_⟩
    have hh := congrArg (fun f : Polynomial A => f.coeff 0) hs
    simpa [coeff_p, Polynomial.coeff_C_mul] using hh
  obtain ⟨n, hn, h⟩ := (dvd_prime_pow (X_prime (R := ℂ) (i := (1 : Fin 3))) 2).mp h5
  cases n with
  | zero => simpa [associated_one_iff_isUnit] using h
  | succ n =>
    exfalso
    apply not_dvd_k
    exact (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (h.symm.dvd.trans h0)

lemma irr_p : Irreducible p := by
  let I : Ideal A := Ideal.span {X 0}
  have hi : I.IsPrime := (Ideal.span_singleton_prime (X_ne_zero _)).mpr (X_prime (i := (0 : Fin 3)))
  have hp : p ≠ 0 := by intro h; have hh := degree_p; simp [h] at hh
  have hd : p.degree = 5 := by rw [Polynomial.degree_eq_natDegree hp, degree_p]; rfl
  apply Polynomial.irreducible_of_eisenstein_criterion hi
  · rw [Polynomial.leadingCoeff, degree_p, coeff_p]
    norm_num
    change ¬ (X 1 : A)^2 ∈ Ideal.span {X 0}
    rw [Ideal.mem_span_singleton]
    intro h
    obtain ⟨r, hr⟩ := h
    have hh := congrArg (eval ![(0:ℂ), 1, 1]) hr
    simp at hh
  · intro n hn
    rw [hd] at hn
    have hn' : n < 5 := by exact_mod_cast hn
    rw [coeff_p, if_neg (Nat.ne_of_lt hn'), zero_add]
    split_ifs
    · change k ∈ Ideal.span {X 0}
      rw [Ideal.mem_span_singleton]
      refine ⟨X 0 ^ 2 * X 1 * X 2 + X 2 ^ 2, ?_⟩
      unfold k
      ring
    · exact I.zero_mem
  · rw [hd]; decide
  · rw [coeff_p]; norm_num
    change ¬ k ∈ (Ideal.span {X 0} : Ideal A)^2
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    obtain ⟨r, hr⟩ := h
    have he : (X 0 : A) * (X 0 ^ 2 * X 1 * X 2 + X 2 ^ 2) = X 0 * (X 0 * r) := by
      calc
        _ = k := by unfold k; ring
        _ = _ := by rw [hr]; ring
    have he' := mul_left_cancel₀ (X_ne_zero (0 : Fin 3)) he
    have hh := congrArg (eval ![(0:ℂ), 1, 1]) he'
    simp at hh
  · exact primitive_p

lemma irr_d : Irreducible d := by
  let e := finSuccEquiv ℂ 3
  have he : e d = p := by
    unfold d p k e
    have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    rw [h1,h2,h3]
    simp only [map_add, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    ring
  apply (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mp
  change Irreducible (e d)
  rw [he]
  exact irr_p

end OMA.P_mo_322498

open OMA.P_mo_322498

theorem OMA.solution : type_of% @OMA.S_mo_322498.main := by
  refine ⟨d, 0, 1, X 0, 1, weight_d, irr_d, smooth_d, isHomogeneous_zero (Fin 2) ℂ 2, one_ne_zero,
    isHomogeneous_X _ _, X_ne_zero _, one_ne_zero, ?_⟩
  simp [restrictToSection, d, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
