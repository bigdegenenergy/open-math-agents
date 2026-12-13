import OMAStatements.S_mo_476159
import Mathlib.Tactic.Linarith

open OMA.S_mo_476159

theorem OMA.solution : type_of% @OMA.S_mo_476159.main := by
  intro σ σ' hσ hσ'
  refine ⟨⟨lt_min hσ hσ', ?_⟩, ?_, ?_⟩
  · intro x hx
    by_cases h : 1 < x
    · simpa only [switchDiff, if_pos h] using
        And.intro (min_le_left σ σ') (le_max_left σ σ')
    · simpa only [switchDiff, if_neg h, if_pos hx] using
        And.intro (min_le_right σ σ') (le_max_right σ σ')
  · intro x hx
    have h : ¬ 1 < x := not_lt.mpr (hx.trans zero_le_one)
    simp only [switchDiff, if_neg h, if_neg (not_lt.mpr hx)]
  · intro n x hx hmono
    have hpos (i : Fin (n + 1)) : 0 < x i :=
      hx.trans_le (hmono.monotone (Fin.zero_le i))
    let f (i : Fin (n + 1)) : ℝ := if 1 < x i then |σ - σ'| else 0
    have hstep (k : Fin n) :
        |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)| =
          f k.succ - f k.castSucc := by
      have hlt := hmono k.castSucc_lt_succ
      by_cases hl : 1 < x k.castSucc
      · have hu := hl.trans hlt
        simp [switchDiff, f, hl, hu]
      · by_cases hu : 1 < x k.succ
        · simp [switchDiff, f, hl, hu, hpos]
        · simp [switchDiff, f, hl, hu, hpos]
    have hsum :
        (∑ k : Fin n, |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)|)
          = f (Fin.last n) - f 0 := by
      simp_rw [hstep, Finset.sum_sub_distrib]
      have hs := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
      linarith only [hs]
    rw [hsum]
    constructor
    · have hf (i : Fin (n + 1)) : 0 ≤ f i ∧ f i ≤ |σ - σ'| := by
        by_cases hi : 1 < x i
        · simp [f, hi]
        · simp [f, hi]
      exact (sub_le_self _ (hf 0).1).trans (hf (Fin.last n)).2
    · intro hstart hend
      simp [f, not_lt.mpr hstart, hend]
