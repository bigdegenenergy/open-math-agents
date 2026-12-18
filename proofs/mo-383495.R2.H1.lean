import OMAReductions.R_mo_383495_R2

/- Credit: @bigdegenenergy. -/

open Polynomial

private lemma small_bits (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have ha := ZMod.val_lt a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
  · left
    apply ZMod.val_injective 2
    simpa using h
  · right
    apply ZMod.val_injective 2
    change a.val = 1
    exact h

private lemma small_trinomial_rootless (n : ℕ) (hn : 2 ≤ n) (a : ZMod 2) :
    ¬ (X ^ n - X - 1 : (ZMod 2)[X]).IsRoot a := by
  rcases small_bits a with rfl | rfl
  · simp [Polynomial.IsRoot, zero_pow (show n ≠ 0 by omega)]
  · simp [Polynomial.IsRoot]

private lemma small_monic_quadratic {q : (ZMod 2)[X]} (hq : q.Monic)
    (hdeg : q.natDegree = 2) (hroot : ∀ a, ¬ q.IsRoot a) :
    q = X ^ 2 + X + 1 := by
  have hc : q.coeff 2 = 1 := by simpa only [hdeg] using hq.coeff_natDegree
  have hshape : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    simpa only [hc, C_1, one_mul] using
      (eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hdeg.le))
  have h0 : q.coeff 0 = 1 := by
    rcases small_bits (q.coeff 0) with h | h
    · exfalso
      exact hroot 0 (by rw [hshape]; simp [Polynomial.IsRoot, h])
    · exact h
  have h1 : q.coeff 1 = 1 := by
    rcases small_bits (q.coeff 1) with h | h
    · exfalso
      exact hroot 1 (by
        rw [hshape]
        simp [Polynomial.IsRoot, h, h0, show (1 : ZMod 2) + 1 = 0 by decide])
    · exact h
  simpa [h0, h1] using hshape

theorem OMA.solution : OMA.R_mo_383495_R2.H1 := by
  intro n hn hn4
  let f : (ZMod 2)[X] := X ^ n - X - 1
  change Irreducible f
  have hX : (X : (ZMod 2)[X]).degree < (X ^ n : (ZMod 2)[X]).degree := by
    simpa using (show 1 < n by omega)
  have hsub : (X ^ n - X : (ZMod 2)[X]).degree = n := by
    rw [degree_sub_eq_left_of_degree_lt hX, degree_X_pow]
  have hONE : (1 : (ZMod 2)[X]).degree < (X ^ n - X : (ZMod 2)[X]).degree := by
    rw [degree_one, hsub]
    exact_mod_cast (show 0 < n by omega)
  have hfdeg : f.degree = n := by
    change (X ^ n - X - 1 : (ZMod 2)[X]).degree = n
    rw [degree_sub_eq_left_of_degree_lt hONE, hsub]
  have hfnat : f.natDegree = n := natDegree_eq_of_degree_eq_some hfdeg
  have hf : f.Monic := ((monic_X_pow n).sub_of_left hX).sub_of_left hONE
  have hf1 : f ≠ 1 := by
    intro he
    simp [he] at hfnat
    omega
  apply (hf.irreducible_iff_lt_natDegree_lt hf1).2
  intro q hq hqbound hdvd
  rw [Finset.mem_Ioc, hfnat] at hqbound
  have hroot (a : ZMod 2) : ¬ q.IsRoot a := by
    intro ha
    apply small_trinomial_rootless n hn a
    change f.eval a = 0
    rcases hdvd with ⟨r, hr⟩
    rw [hr, eval_mul, show q.eval a = 0 from ha, zero_mul]
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with hq1 | hq2
  · have hlin : (X + C (q.coeff 0)).IsRoot (-q.coeff 0) := by
      simp only [Polynomial.IsRoot, eval_add, eval_X, eval_C, neg_add_cancel]
    have heval := congrArg (fun p : (ZMod 2)[X] => p.IsRoot (-q.coeff 0))
      (hq.eq_X_add_C hq1)
    exact hroot (-q.coeff 0) (Eq.mpr heval hlin)
  · have hn' : n = 4 := by omega
    have hprod : q * (X ^ 2 - X) = X ^ 4 - X := by
      rw [small_monic_quadratic hq hq2 hroot]
      ring
    have hd : q ∣ (X ^ 4 - X : (ZMod 2)[X]) := ⟨X ^ 2 - X, hprod.symm⟩
    have he : (X ^ 4 - X : (ZMod 2)[X]) - f = 1 := by
      dsimp [f]
      rw [hn']
      ring
    have hone : q ∣ (1 : (ZMod 2)[X]) := he ▸ dvd_sub hd hdvd
    exact one_ne_zero (eq_zero_of_dvd_of_natDegree_lt hone (by simp [hq2]))
