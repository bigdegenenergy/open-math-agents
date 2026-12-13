import OMAStatements.S_mo_429946
import Mathlib.Algebra.MvPolynomial.Eval

open OMA.S_mo_429946

theorem OMA.solution : type_of% @OMA.S_mo_429946.main := by
  constructor
  · intro R σ _ C _ _ I _ φ
    classical
    choose x hx using fun i : σ =>
      Ideal.Quotient.mkₐ_surjective R I (φ (MvPolynomial.X i))
    refine ⟨MvPolynomial.aeval x, MvPolynomial.algHom_ext fun i => ?_⟩
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hx i
  · intro R A B _ _ _ _ _ _ _ hA hB C _ _ I hI φ
    obtain ⟨f, hf⟩ := hA C I hI (φ.comp (IsScalarTower.toAlgHom R A B))
    letI : Algebra A C := f.toRingHom.toAlgebra
    letI : IsScalarTower R A C := IsScalarTower.of_algHom f
    let φA : B →ₐ[A] C ⧸ I :=
      { φ.toRingHom with
        commutes' := fun a => (AlgHom.congr_fun hf a).symm }
    obtain ⟨g, hg⟩ := hB C I hI φA
    exact ⟨g.restrictScalars R, AlgHom.ext fun b => AlgHom.congr_fun hg b⟩
