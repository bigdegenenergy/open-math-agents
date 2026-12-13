import OMAStatements.S_mo_237222

open OMA.S_mo_237222

theorem OMA.solution : type_of% @OMA.S_mo_237222.main := by
  intro n k f
  change IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ MvPolynomial.eval x (f i)} ∧ _
  constructor
  · have hset : {x : Fin n → ℝ | ∀ i, 0 ≤ MvPolynomial.eval x (f i)} =
        ⋂ i : Fin k, {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (f i)} := by
      ext x
      simp
    rw [hset]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (MvPolynomial.continuous_eval (f i))
  · intro h
    apply convex_iff_add_mem.mpr
    intro x hx y hy u v hu hv huv
    change ∀ i, 0 ≤ MvPolynomial.eval (u • x + v • y) (f i)
    intro i
    obtain ⟨c, a, ha⟩ := h i
    have heval (z : Fin n → ℝ) :
        MvPolynomial.eval z (f i) = c + ∑ j : Fin n, a j * z j := by
      rw [ha]
      simp [map_sum]
    have hx' : 0 ≤ MvPolynomial.eval x (f i) := hx i
    have hy' : 0 ≤ MvPolynomial.eval y (f i) := hy i
    have hcombo : MvPolynomial.eval (u • x + v • y) (f i) =
        u * MvPolynomial.eval x (f i) + v * MvPolynomial.eval y (f i) := by
      simp only [heval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ j : Fin n, a j * (u * x j + v * y j)) =
          u * (∑ j : Fin n, a j * x j) + v * (∑ j : Fin n, a j * y j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsum]
      linear_combination -c * huv
    rw [hcombo]
    exact add_nonneg (mul_nonneg hu hx') (mul_nonneg hv hy')
