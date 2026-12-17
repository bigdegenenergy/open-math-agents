import OMAStatements.S_mo_380427
import Mathlib.Tactic

open OMA.S_mo_380427

namespace OMA.P_mo_380427

theorem ip0 : intPosPart 0 = 0 := by
  unfold intPosPart; simp

theorem skew {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (hB : IsSkewSymm B) :
    IsSkewSymm (mutate B k) := by
  intro i j
  unfold mutate
  rw [hB i j, hB k j, hB i k]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj] <;> ring

theorem invol {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) :
    mutate (mutate B k) k = B := by
  funext i j
  unfold mutate
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj] <;> ring

theorem comm {n : Nat} (B : Fin n → Fin n → Int) (k1 k2 : Fin n)
    (hB : IsSkewSymm B) (h : B k1 k2 = 0) (hne : k1 ≠ k2) :
    mutate (mutate B k1) k2 = mutate (mutate B k2) k1 := by
  have h21 : B k2 k1 = 0 := by rw [hB k1 k2, h]; simp
  have hne' : k2 ≠ k1 := fun e => hne e.symm
  funext i j
  unfold mutate
  by_cases hi1 : i = k1 <;> by_cases hi2 : i = k2 <;> by_cases hj1 : j = k1 <;>
    by_cases hj2 : j = k2 <;>
    simp [hne, hne', h, h21, ip0, hi1, hi2, hj1, hj2] <;> ring

end OMA.P_mo_380427

theorem OMA.solution : type_of% @OMA.S_mo_380427.main := by
  refine ⟨fun n B k hB => ⟨OMA.P_mo_380427.skew B k hB, OMA.P_mo_380427.invol B k⟩,
    fun n B k1 k2 hB h hne => OMA.P_mo_380427.comm B k1 k2 hB h hne, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold IsSkewSymm; decide
  · decide +kernel
  · intro v1 v2 v3 v4; unfold det2; ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsSkewSymm; decide
    · unfold IsSkewSymm; decide
    · funext i j; revert i j; decide
    · funext i j; revert i j; decide
    · decide
    · decide
