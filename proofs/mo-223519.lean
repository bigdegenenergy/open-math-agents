import OMAStatements.S_mo_223519
import Mathlib.Tactic.NormNum

open OMA.S_mo_223519

theorem OMA.solution : type_of% @OMA.S_mo_223519.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x1 x2
    dsimp [aHat1, aHat2, hirzebruchL1, hirzebruchL2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · norm_num
  · intro p1
    unfold aHat1 hirzebruchL1
    ring
  · intro ph0 ph4 p1 h0 h1 h
    have he := congrArg Prod.fst h
    change ph4 + ph0 * aHat1 p1 = ph4 + ph0 * hirzebruchL1 p1 at he
    apply mul_ne_zero h0 h1
    calc
      ph0 * p1 =
          (-8 / 3 : ℚ) * ((ph4 + ph0 * aHat1 p1) - (ph4 + ph0 * hirzebruchL1 p1)) := by
            unfold aHat1 hirzebruchL1
            ring
      _ = 0 := by rw [he, sub_self, mul_zero]
  · norm_num [hirzebruchL1, aHat1]
  · have hk : aHat1 (-48) = 2 := by norm_num [aHat1]
    refine ⟨hk, ?_, ?_⟩
    · norm_num [phStarAHat, hk]
    · intro n
      rw [hk, ← mul_pow]
      norm_num
