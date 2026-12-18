import OMAStatements.S_mo_258536

open OMA.S_mo_258536
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_258536.main := by
  intro n
  classical
  let g (j : ℕ) : ℝ := 4 * Real.cos (Real.pi * (j : ℝ) / (2 * n + 1)) ^ 2
  have hK : (∏ j ∈ Finset.range n, g (j + 1)) = K 1 n := by
    unfold K
    refine Finset.prod_bij (fun j _ _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr (by omega)
    · intro i hi j hj hij
      have h := congrFun hij (0 : Fin 1)
      omega
    · intro l hl
      have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl 0)
      refine ⟨l 0 - 1, Finset.mem_range.mpr (by omega), ?_⟩
      funext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      omega
    · intro j hj
      simp [Fin.sum_univ_one, g]
  rw [← hK]
  let m := 2 * n + 1
  let x : ℂ := 2 * ↑Real.pi * Complex.I / (m : ℂ)
  let z := Complex.exp x
  let f (j : ℕ) : ℂ := 1 + z ^ j
  have hm : 0 < m := by dsimp [m]; omega
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  have ho : Odd m := ⟨n, by dsimp [m]⟩
  have hall : (∏ j ∈ Finset.range m, f j) = 2 := by
    have hp := X_pow_sub_C_eq_prod hz hm (ho.neg_one_pow (α := ℂ))
    have he := congrArg (fun p : Polynomial ℂ => p.eval 1) hp
    norm_num [Polynomial.eval_prod, f, sub_neg_eq_add] at he ⊢
    exact he.symm
  have hsplit : (∏ j ∈ Finset.range n, f (j + 1)) *
      (∏ j ∈ Finset.range n, f (n + j + 1)) = 1 := by
    have he : m = n + n + 1 := by dsimp [m]; omega
    rw [he, Finset.prod_range_succ' f,
      Finset.prod_range_add (fun j => f (j + 1)) n n] at hall
    have hf : f 0 = 2 := by norm_num [f]
    rw [hf] at hall
    exact mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (hall.trans (one_mul _).symm)
  have hreflect : (∏ j ∈ Finset.range n, f (m - (j + 1))) =
      ∏ j ∈ Finset.range n, f (n + j + 1) := by
    calc
      _ = ∏ j ∈ Finset.range n, f (n + (n - 1 - j) + 1) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        congr 1
        dsimp [m]
        omega
      _ = _ := Finset.prod_range_reflect (fun j => f (n + j + 1)) n
  rw [← hreflect, ← Finset.prod_mul_distrib] at hsplit
  apply Complex.ofReal_injective
  push_cast
  calc
    (∏ j ∈ Finset.range n, (g (j + 1) : ℂ)) =
        ∏ j ∈ Finset.range n, f (j + 1) * f (m - (j + 1)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hjm : j + 1 ≤ m := by dsimp [m]; omega
      let t : ℝ := Real.pi * ((j + 1 : ℕ) : ℝ) / (2 * n + 1)
      let a : ℂ := (t : ℂ) * Complex.I
      have ha : ((j + 1 : ℕ) : ℂ) * x = a + a := by
        dsimp [a, t, x, m]
        push_cast
        ring
      have hmx : (m : ℂ) * x = 2 * ↑Real.pi * Complex.I := by
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
        dsimp [x]
        field_simp
      have hb : ((m - (j + 1) : ℕ) : ℂ) * x =
          2 * ↑Real.pi * Complex.I + (-a + -a) := by
        rw [Nat.cast_sub hjm, sub_mul, hmx, ha]
        ring
      have hpos : z ^ (j + 1) = Complex.exp a ^ 2 := by
        rw [show z = Complex.exp x from rfl, ← Complex.exp_nat_mul, ha,
          Complex.exp_add, pow_two]
      have hneg : z ^ (m - (j + 1)) = Complex.exp (-a) ^ 2 := by
        rw [show z = Complex.exp x from rfl, ← Complex.exp_nat_mul, hb,
          Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_add, pow_two]
      have hpair : Complex.exp a * Complex.exp (-a) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      change ((4 * Real.cos t ^ 2 : ℝ) : ℂ) = _
      push_cast
      rw [Complex.cos, neg_mul, show (t : ℂ) * Complex.I = a from rfl]
      dsimp [f]
      rw [hpos, hneg]
      calc
        _ = (Complex.exp a + Complex.exp (-a)) ^ 2 := by ring
        _ = _ := by
          symm
          calc
            _ = (Complex.exp a + Complex.exp (-a)) ^ 2 +
                (Complex.exp a * Complex.exp (-a) - 1) ^ 2 := by ring
            _ = _ := by rw [hpair]; ring
    _ = 1 := hsplit
