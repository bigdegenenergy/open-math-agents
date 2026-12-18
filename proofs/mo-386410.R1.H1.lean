import OMAReductions.R_mo_386410_R1

/- Credit: @bigdegenenergy. -/

open MvPolynomial (C X)

 theorem OMA.solution : OMA.R_mo_386410_R1.H1 := by
  intro k _ _ a b c d e f p q hJ
  let S := Algebra.adjoin k ({p, q} : Set (MvPolynomial (Fin 2) k))
  let Δ := a * e - b * d
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hJ' : OMA.S_mo_386410.jacobianDet p q = C Δ := by
    dsimp [OMA.S_mo_386410.jacobianDet, p, q, Δ]
    simp only [map_add, MvPolynomial.pderiv_C_mul, MvPolynomial.derivation_C,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h01,
      MvPolynomial.pderiv_X_of_ne h01.symm, mul_one, mul_zero, zero_add,
      add_zero, map_sub, map_mul]
  have hΔ : Δ ≠ 0 := by
    intro hz
    exact hJ.ne_zero (by rw [hJ', hz, map_zero])
  have hC (t : k) : C t ∈ S := S.algebraMap_mem t
  have hp : p ∈ S := Algebra.subset_adjoin (Set.mem_insert p _)
  have hq : q ∈ S := Algebra.subset_adjoin (Set.mem_insert_of_mem p (Set.mem_singleton q))
  have hp' := S.sub_mem hp (hC c)
  have hq' := S.sub_mem hq (hC f)
  have hinv : C Δ⁻¹ * (C Δ : MvPolynomial (Fin 2) k) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hΔ, map_one]
  have hx : X (0 : Fin 2) ∈ S := by
    have heq : C e * (p - C c) - C b * (q - C f) = C Δ * X 0 := by
      dsimp [p, q, Δ]
      simp only [map_sub, map_mul]
      ring
    have hmem := S.mul_mem (hC Δ⁻¹) (S.sub_mem (S.mul_mem (hC e) hp') (S.mul_mem (hC b) hq'))
    rwa [heq, ← mul_assoc, hinv, one_mul] at hmem
  have hy : X (1 : Fin 2) ∈ S := by
    have heq : C a * (q - C f) - C d * (p - C c) = C Δ * X 1 := by
      dsimp [p, q, Δ]
      simp only [map_sub, map_mul]
      ring
    have hmem := S.mul_mem (hC Δ⁻¹) (S.sub_mem (S.mul_mem (hC a) hq') (S.mul_mem (hC d) hp'))
    rwa [heq, ← mul_assoc, hinv, one_mul] at hmem
  change S = ⊤
  apply top_unique
  rw [← MvPolynomial.adjoin_range_X]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy
