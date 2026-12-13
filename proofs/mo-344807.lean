import OMAStatements.S_mo_344807
import Mathlib.Algebra.Algebra.Basic

open OMA.S_mo_344807

theorem OMA.solution : type_of% @OMA.S_mo_344807.main := by
  constructor
  · intro k K V _ _ _ _ _ _ _ _ hadd hsmul
    refine ⟨{ carrier := {v | ∀ σ : K ≃ₐ[k] K, σ • v = v}
              zero_mem' := ?_
              add_mem' := ?_
              smul_mem' := ?_ }, fun _ => Iff.rfl⟩
    · intro u v hu hv σ
      exact (hadd σ u v).trans (congrArg₂ (· + ·) (hu σ) (hv σ))
    · intro σ
      simpa only [zero_smul, map_zero] using hsmul σ 0 (0 : V)
    · intro a v hv σ
      change σ • (a • v) = a • v
      rw [← algebraMap_smul K a v, hsmul, σ.commutes, hv σ]
  · intro k K V W _ _ _ _ _ _ _ _ _ f hequiv v hv σ
    rw [← hequiv, hv σ]
