import OMAStatements.S_mo_487551
import Mathlib.LinearAlgebra.Projection

open OMA.S_mo_487551

theorem OMA.solution : type_of% @OMA.S_mo_487551.main := by
  intro K L _ _ _ _ hd
  have happly (x : L) :
      traceProj K L x =
        algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x) := rfl
  have hproj : LinearMap.IsProj (LinearMap.range (Algebra.linearMap K L)) (traceProj K L) := by
    constructor
    · intro x
      exact ⟨(Module.finrank K L : K)⁻¹ * Algebra.trace K L x, happly x |>.symm⟩
    · rintro _ ⟨a, rfl⟩
      change traceProj K L (algebraMap K L a) = algebraMap K L a
      rw [happly, Algebra.trace_algebraMap, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have hker : LinearMap.ker (traceProj K L) = LinearMap.ker (Algebra.trace K L) := by
    ext x
    simp only [LinearMap.mem_ker, happly, FaithfulSMul.algebraMap_eq_zero_iff, mul_eq_zero,
      inv_eq_zero, hd, false_or]
  refine ⟨?_, ?_, hker, ?_⟩
  · ext x
    exact hproj.map_id _ (hproj.map_mem x)
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hproj.map_mem x
    · intro x hx
      exact ⟨x, hproj.map_id x hx⟩
  · rw [← hker]
    exact hproj.isCompl
