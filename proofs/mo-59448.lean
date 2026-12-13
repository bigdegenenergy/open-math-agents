import OMAStatements.S_mo_59448

open OMA.S_mo_59448

namespace OMA.P_mo_59448

theorem invert_eigenvector {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Submodule ℝ H) (A : D →ₗ[ℝ] H) (T : H →ₗ[ℝ] H)
    (hTD : ∀ x : H, T x ∈ D) (hT : Function.Injective T)
    (hA : ∀ x : H, A ⟨T x, hTD x⟩ = x)
    {v : H} {μ : ℝ} (hv : v ≠ 0) (heig : T v = μ • v) :
    μ ≠ 0 ∧ ∃ (hi : v ∈ D), A ⟨v, hi⟩ = μ⁻¹ • v := by
  have hμ : μ ≠ 0 := by
    intro hz
    apply hv
    apply hT
    simpa [hz] using heig
  have hreconstruct : μ⁻¹ • T v = v := by
    rw [heig, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hi : v ∈ D := hreconstruct ▸ D.smul_mem μ⁻¹ (hTD v)
  have heq : (⟨v, hi⟩ : D) = μ⁻¹ • (⟨T v, hTD v⟩ : D) :=
    Subtype.ext hreconstruct.symm
  exact ⟨hμ, hi, by rw [heq, map_smul, hA]⟩

end OMA.P_mo_59448

theorem OMA.solution : type_of% @OMA.S_mo_59448.main := by
  constructor
  · intro H ι _ _ D A T hTD hT hA e μ he heig i
    exact OMA.P_mo_59448.invert_eigenvector D A T hTD hT hA (he.ne_zero i) (heig i)
  · intro E _ _ _ n D A T hTD hn hsym hT hA
    let b := hsym.eigenvectorBasis hn
    refine ⟨b, fun i => (hsym.eigenvalues hn i)⁻¹, ?_⟩
    intro i
    exact (OMA.P_mo_59448.invert_eigenvector D A T hTD hT hA
      (b.orthonormal.ne_zero i) (hsym.apply_eigenvectorBasis hn i)).2
