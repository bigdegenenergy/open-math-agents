import OMAReductions.R_mo_412200_R1

-- Credit: @bigdegenenergy

open MvPolynomial
open OMA.S_mo_412200 (linSubst invariants)

private theorem pullback_one (n : ℕ) :
    linSubst n (1 : Matrix (Fin n) (Fin n) ℂ) = AlgHom.id ℂ _ := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  simp [linSubst, Matrix.one_apply, apply_ite C]

private theorem pullback_mul (n : ℕ) (g h : Matrix (Fin n) (Fin n) ℂ) :
    linSubst n (g * h) = (linSubst n h).comp (linSubst n g) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, linSubst, aeval_X, map_mul, aeval_C,
    MvPolynomial.algebraMap_eq, Matrix.mul_apply, map_sum, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The orbit polynomials give integrality; Artin–Tate then gives finite generation. -/
theorem OMA.solution : OMA.R_mo_412200_R1.H1 := by
  intro n W hW
  let R := MvPolynomial (Fin n) ℂ
  let A := invariants n W
  let σ : W → R →ₐ[ℂ] R := fun g =>
    linSubst n (((g⁻¹ : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  let : MulSemiringAction W R :=
    { smul := fun g p => σ g p
      one_smul := fun p => by
        change σ 1 p = p
        simp only [σ, inv_one, Subgroup.coe_one, Units.val_one, pullback_one]
        rfl
      mul_smul := fun g h p => by
        change σ (g * h) p = σ g (σ h p)
        simp only [σ, mul_inv_rev, Subgroup.coe_mul, Units.val_mul, pullback_mul,
          AlgHom.comp_apply]
      smul_zero := fun g => map_zero (σ g)
      smul_add := fun g => map_add (σ g)
      smul_one := fun g => map_one (σ g)
      smul_mul := fun g => map_mul (σ g) }
  let : Algebra.IsInvariant A R W := ⟨fun p hp => by
    have hm : p ∈ A := by
      change p ∈ ⨅ g : W, AlgHom.equalizer
        (linSubst n ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) (AlgHom.id ℂ R)
      rw [Algebra.mem_iInf]
      intro g
      have hg : σ g⁻¹ p = p := hp g⁻¹
      change linSubst n ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p = p
      simpa only [σ, inv_inv] using hg
    exact ⟨⟨p, hm⟩, rfl⟩⟩
  let : Finite W := hW
  let : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R W
  let : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  let : Module.Finite A R := Algebra.IsIntegral.finite
  apply (Subalgebra.fg_top A).mp
  exact fg_of_fg_of_fg ℂ A R Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective
