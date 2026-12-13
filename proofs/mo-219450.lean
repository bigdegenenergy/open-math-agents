import OMAStatements.S_mo_219450
import Mathlib.Tactic.Abel

open OMA.S_mo_219450

theorem OMA.solution : type_of% @OMA.S_mo_219450.main := by
  intro R _ _ F _ _
  have htwice (u : F →ₗ[R] (F →ₗ[R] R)) :
      transposeMap R F (transposeMap R F u) = u := by
    ext x y
    rfl
  have hinv (u : F →ₗ[R] (F →ₗ[R] R)) :
      ⅟(2 : R) • (u + u) = u := by
    rw [← two_smul R u, smul_smul, invOf_mul_self, one_smul]
  have hsplit (u : F →ₗ[R] (F →ₗ[R] R)) :
      (⅟(2 : R) • (u + transposeMap R F u) ∈ symSubmodule R F) ∧
      (⅟(2 : R) • (u - transposeMap R F u) ∈ skewSubmodule R F) ∧
      (⅟(2 : R) • (u + transposeMap R F u) +
        ⅟(2 : R) • (u - transposeMap R F u) = u) := by
    refine ⟨?_, ?_, ?_⟩
    · change transposeMap R F _ = ⅟(2 : R) • (u + transposeMap R F u)
      rw [map_smul, map_add, htwice, add_comm (transposeMap R F u) u]
    · change transposeMap R F _ = -(⅟(2 : R) • (u - transposeMap R F u))
      rw [map_smul, map_sub (transposeMap R F) u (transposeMap R F u),
        htwice, ← smul_neg (⅟(2 : R)) (u - transposeMap R F u),
        neg_sub u (transposeMap R F u)]
    · rw [← smul_add]
      calc
        _ = ⅟(2 : R) • (u + u) := by congr 1 <;> abel
        _ = u := hinv u
  refine ⟨LinearMap.ext htwice, ⟨?_, ?_⟩, hsplit⟩
  · rw [Submodule.disjoint_def]
    intro u hs hk
    change transposeMap R F u = u at hs
    change transposeMap R F u = -u at hk
    have hzero : u + u = 0 := by
      calc
        u + u = -u + u := congrArg (· + u) (hs.symm.trans hk)
        _ = 0 := neg_add_cancel u
    simpa only [hzero, smul_zero] using (hinv u).symm
  · rw [codisjoint_iff_le_sup]
    intro u _
    obtain ⟨hs, hk, heq⟩ := hsplit u
    exact heq ▸ Submodule.add_mem_sup hs hk
