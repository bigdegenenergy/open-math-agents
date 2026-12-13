import OMAStatements.S_mo_393574
import Mathlib.Tactic.NormNum

open OMA.S_mo_393574

theorem OMA.solution : type_of% @OMA.S_mo_393574.main := by
  intro n
  have geom (q : ℤ) : (q - 1) * projPoly n q = q ^ (n + 1) - 1 :=
    mul_geom_sum q (n + 1)
  refine ⟨geom, ?_, ?_⟩
  · simp [projPoly, Nat.cast_add]
  · have h := geom (-1)
    rw [pow_succ, neg_one_pow_eq_ite] at h
    by_cases hn : Even n
    · rw [if_pos hn] at h ⊢
      norm_num at h
      omega
    · rw [if_neg hn] at h ⊢
      norm_num at h
      omega
