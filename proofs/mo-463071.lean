import OMAStatements.S_mo_463071

open OMA.S_mo_463071

theorem OMA.solution : type_of% @OMA.S_mo_463071.main := by
  intro k _ p _ _ h
  letI : FiniteDimensional k (firstDeRhamBGa k) := h
  have hm (n : ℕ) : (Polynomial.X : Polynomial k) ^ (p ^ (n + 1)) ∈
      firstDeRhamBGa k := by
    rw [firstDeRhamBGa, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · change Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : TwoVariables k)
          (Polynomial.X ^ (p ^ (n + 1))) -
        Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : TwoVariables k)
          (Polynomial.X ^ (p ^ (n + 1))) +
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : TwoVariables k)
          (Polynomial.X ^ (p ^ (n + 1))) = 0
      simp only [Polynomial.aeval_X_pow, add_pow_char_pow _ _ p (n + 1)]
      abel
    · change Polynomial.derivative ((Polynomial.X : Polynomial k) ^ (p ^ (n + 1))) = 0
      rw [Polynomial.derivative_X_pow]
      have hp : ((p ^ (n + 1) : ℕ) : k) = 0 := by
        rw [pow_succ, Nat.cast_mul, CharP.cast_eq_zero k p, mul_zero]
      simp [hp]
  let v : ℕ → firstDeRhamBGa k := fun n => ⟨_, hm n⟩
  have hi : Function.Injective (fun n : ℕ => p ^ (n + 1)) := by
    intro a b hab
    have he := Nat.pow_right_injective (Fact.out : p.Prime).two_le hab
    omega
  have hb : LinearIndependent k (fun n : ℕ => Polynomial.monomial (p ^ (n + 1)) (1 : k)) := by
    simpa only [Function.comp_def, Polynomial.coe_basisMonomials] using
      (Polynomial.basisMonomials k).linearIndependent.comp _ hi
  have hv : LinearIndependent k v := by
    apply LinearIndependent.of_comp (firstDeRhamBGa k).subtype
    simpa only [Function.comp_def, v, Submodule.subtype_apply,
      Polynomial.monomial_one_right_eq_X_pow] using hb
  exact Module.Finite.not_linearIndependent_of_infinite v hv
