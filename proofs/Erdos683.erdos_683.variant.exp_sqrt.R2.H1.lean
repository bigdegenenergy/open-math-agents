import OMAReductions.R_Erdos683_erdos_683_variant_exp_sqrt_R2
import Mathlib.Data.Nat.Choose.Dvd

/-! The exponential bound for prime upper indices. -/

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R2.H1 := by
  refine ⟨Real.log 2 / 2, div_pos (Real.log_pos (by norm_num)) (by norm_num), ?_⟩
  rintro n k hn ⟨hk, hhalf⟩
  have hn₂ := hn.two_le
  have hkn : k < n := by omega
  have hmem : n ∈ (n.choose k).primeFactors :=
    hn.mem_primeFactors (hn.dvd_choose_self hk.ne' hkn) (Nat.choose_pos hkn.le).ne'
  have hP : n ≤ Erdos683.P n k := by
    unfold Erdos683.P
    exact Finset.le_sup (f := id) hmem
  have hP' : (n : ℝ) ≤ (Erdos683.P n k : ℝ) := by exact_mod_cast hP
  by_cases h : k = 1
  · subst k
    have hExp : Real.exp (Real.log 2 / 2 * Real.sqrt (↑(1 : ℕ))) < 2 := by
      simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      calc
        Real.exp (Real.log 2 / 2) < Real.exp (Real.log 2) := by
          apply Real.exp_lt_exp.mpr
          have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
          linarith
        _ = 2 := Real.exp_log (by norm_num)
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₂
    exact (min_le_right _ _).trans_lt (hExp.trans_le (hn'.trans hP'))
  · have hlt : n - k + 1 < n := by omega
    have hlt' : ((n - k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    exact (min_le_left _ _).trans_lt (hlt'.trans_le hP')
