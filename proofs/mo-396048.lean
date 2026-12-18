import OMAStatements.S_mo_396048

open OMA.S_mo_396048 Polynomial

namespace OMA.P_mo_396048

lemma reducible_of_factorization {p a b : ℚ[X]} (h : p = a * b)
    (ha : 0 < a.natDegree) (hb : 0 < b.natDegree) : ¬ Irreducible p := by
  intro hp
  exact (hp.isUnit_or_isUnit h).elim
    (not_isUnit_of_natDegree_pos a ha) (not_isUnit_of_natDegree_pos b hb)

end OMA.P_mo_396048

open OMA.P_mo_396048

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  have hlinear : ((X - C 1 : ℚ[X]).comp (X ^ 2)) =
      (X - C 1) * (X + C 1) := by
    simp only [sub_comp, X_comp, C_comp]
    simp only [C_1]
    ring
  have hquadratic : ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    simp only [add_comp, pow_comp, X_comp, C_comp]
    simp only [C_ofNat]
    ring
  have hdegree : (C 2 * X : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
    rw [natDegree_C_mul_X _ (by norm_num), natDegree_X_pow]
    decide
  refine ⟨⟨irreducible_X_sub_C 1, reducible_of_factorization hlinear ?_ ?_⟩, ?_⟩
  · simp only [natDegree_sub_C, natDegree_X, Nat.zero_lt_one]
  · simp only [natDegree_add_C, natDegree_X, Nat.zero_lt_one]
  · refine ⟨?_, reducible_of_factorization hquadratic ?_ ?_, hquadratic⟩
    · apply irreducible_of_degree_le_three_of_not_isRoot
      · norm_num [Finset.mem_Icc, natDegree_X_pow_add_C]
      · intro x hx
        simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
        nlinarith [sq_nonneg x]
    · rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt hdegree, natDegree_X_pow]
      decide
    · rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt hdegree, natDegree_X_pow]
      decide
