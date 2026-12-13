import OMAStatements.S_mo_474584
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NormNum

open OMA.S_mo_474584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474584.main) := by
  rintro ⟨V, hGroup, hModule, ⟨e⟩⟩
  letI := hGroup
  letI := hModule
  let n := Module.finrank ℚ V
  have h : n * n * n = 2 := by
    simpa [n, Module.finrank_tensorProduct, Module.finrank_prod] using e.finrank_eq
  by_cases hn : 2 ≤ n
  · have hbound : 2 * 2 * 2 ≤ n * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn
    rw [h] at hbound
    norm_num at hbound
  · have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with hzero | hone
    · norm_num [hzero] at h
    · norm_num [hone] at h
