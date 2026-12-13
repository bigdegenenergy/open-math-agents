import OMAStatements.S_mo_257791
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Ring.Int.Field

open OMA.S_mo_257791
open nonZeroDivisors

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257791.main) := by
  intro h
  have hinj := IsFractionRing.injective ℤ ℚ
  have hmul : Function.Bijective (Algebra.TensorProduct.lmul' ℤ (S := ℚ)) :=
    IsLocalization.bijective_linearMap_mul' (nonZeroDivisors ℤ) ℚ
  have hlocal : ∀ (P : Ideal ℚ) [P.IsPrime],
      Nonempty (Localization.AtPrime (P.comap (algebraMap ℤ ℚ)) ≃ₐ[ℤ]
        Localization.AtPrime P) := by
    intro P _
    have hP : P = ⊥ := Ideal.eq_bot_of_prime P
    have hc : P.comap (algebraMap ℤ ℚ) = ⊥ := by
      rw [hP, Ideal.comap_bot_of_injective _ hinj]
    have hM : (P.comap (algebraMap ℤ ℚ)).primeCompl = nonZeroDivisors ℤ := by
      ext x
      rw [Ideal.mem_primeCompl_iff, hc]
      simp
    letI : IsFractionRing ℤ (Localization.AtPrime (P.comap (algebraMap ℤ ℚ))) := by
      change IsLocalization (nonZeroDivisors ℤ) _
      rw [← hM]
      infer_instance
    have hu : P.primeCompl ≤ IsUnit.submonoid ℚ := by
      intro x hx
      have hn : x ∉ P := Ideal.mem_primeCompl_iff.mp hx
      change IsUnit x
      apply isUnit_iff_ne_zero.mpr
      simpa [hP] using hn
    exact ⟨(IsLocalization.algEquiv (nonZeroDivisors ℤ) _ ℚ).trans
      ((IsLocalization.atUnits ℚ P.primeCompl hu).restrictScalars ℤ)⟩
  letI : Module.Finite ℤ ℚ := h ℤ ℚ hmul hlocal
  exact Int.not_isField (isField_of_isIntegral_of_isField hinj (Field.toIsField ℚ))
