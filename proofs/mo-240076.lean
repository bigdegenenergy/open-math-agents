import OMAStatements.S_mo_240076

open OMA.S_mo_240076
open Polynomial

namespace OMA.P_mo_240076

lemma family_irreducible (n : ℤ) : Irreducible (X ^ 4 + C (4*n+2) : Polynomial ℤ) := by
  have hm : (X ^ 4 + C (4*n+2) : Polynomial ℤ).Monic :=
    monic_X_pow_add_C _ (by decide)
  apply irreducible_of_eisenstein_criterion
    (P := Ideal.span ({2} : Set ℤ))
    ((Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two)
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro k hk
    have h : k < 4 := by
      rw [coe_lt_degree, natDegree_X_pow_add_C] at hk
      exact hk
    rw [coeff_add, coeff_X_pow, if_neg (by omega : k ≠ 4), zero_add,
      coeff_C, Ideal.mem_span_singleton]
    split_ifs
    · exact ⟨2*n+1, by ring⟩
    · simp
  · rw [degree_X_pow_add_C (by decide : 0 < (4 : ℕ))]
    norm_num
  · rw [coeff_add, coeff_X_pow, coeff_C, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_num
  · exact hm.isPrimitive

end OMA.P_mo_240076

theorem OMA.solution : type_of% @OMA.S_mo_240076.main := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun n : ℤ => (12*(4*n+2), (0 : ℤ)))
  · intro n m h
    have he := congrArg Prod.fst h
    change 12*(4*n+2) = 12*(4*m+2) at he
    omega
  · intro n
    refine ⟨1, 0, 0, 0, 4*n+2, by norm_num, ?_, ?_, ?_⟩
    · simpa using OMA.P_mo_240076.family_irreducible n
    · simp
    · simp
