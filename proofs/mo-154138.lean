import OMAStatements.S_mo_154138
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Tactic.Linarith

open OMA.S_mo_154138

namespace OMA.P_mo_154138

lemma intJacobson : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP => ?_
  by_cases h : P = ⊥
  · subst P
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp hx x
    have hz' : z * (x * x + 1) = 1 := by
      rw [Ideal.mem_bot] at hz
      linarith only [show z * (x * x + 1) = z * x * x + z by ring, hz]
    rcases Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one z (by rwa [mul_comm])) with h | h
    · exact Ideal.mem_bot.mpr (by nlinarith)
    · nlinarith [sq_nonneg x]
  · have : P.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime h
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma finiteFieldOfFiniteType (K : Type) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  letI : IsJacobsonRing ℤ := intJacobson
  letI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  let I : Ideal ℤ := RingHom.ker (algebraMap ℤ K)
  have hI : I.IsMaximal := by
    rw [show I = Ideal.comap (algebraMap ℤ K) ⊥ from RingHom.ker_eq_comap_bot _]
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (⊥ : Ideal K)
  letI : Finite (ℤ ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ring.ne_bot_of_isMaximal_of_not_isField hI Int.not_isField)
  let f : ℤ ⧸ I →+* K := Ideal.Quotient.lift I (algebraMap ℤ K) (fun _ hx => hx)
  letI : Algebra (ℤ ⧸ I) K := f.toAlgebra
  letI : IsScalarTower ℤ (ℤ ⧸ I) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite (ℤ ⧸ I) K := Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ I) K
  exact Module.finite_of_finite (ℤ ⧸ I)

end OMA.P_mo_154138

theorem OMA.solution : type_of% @OMA.S_mo_154138.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R K _ _ _ _ _ _
    constructor
    · intro h
      letI : Ring.KrullDimLE 0 R := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr h
      have hR : IsField R := Ring.KrullDimLE.isField_of_isDomain
      have hs : Function.Surjective (algebraMap R K) := IsFractionRing.surjective_iff_isField.mpr hR
      letI : Algebra.FiniteType ℤ K := Algebra.FiniteType.of_surjective
        (IsScalarTower.toAlgHom ℤ R K) hs
      exact OMA.P_mo_154138.finiteFieldOfFiniteType K
    · intro h
      letI : Finite R := Finite.of_injective (algebraMap R K) (IsFractionRing.injective R K)
      exact ringKrullDim_eq_zero_of_isField (Finite.isField_of_domain R)
  · intro K _ h
    exact ⟨inferInstance, inferInstance, ringKrullDim_eq_zero_of_field K⟩
  · exact ⟨inferInstance, inferInstance, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField⟩
