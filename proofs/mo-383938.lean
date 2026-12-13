import OMAStatements.S_mo_383938
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_383938

theorem OMA.solution : type_of% @OMA.S_mo_383938.main := by
  have angle (n : ℕ) (hn : 3 ≤ n) :
      0 < Real.pi / (n : ℝ) ∧ Real.pi / (n : ℝ) ≤ Real.pi / 2 := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨div_pos Real.pi_pos (by linarith),
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)⟩
  have mem (n : ℕ) (hn : 3 ≤ n) : Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨(angle n hn).1.le, (angle n hn).2.trans (by linarith [Real.pi_pos])⟩
  have cos_nonneg (n : ℕ) (hn : 3 ≤ n) : 0 ≤ Real.cos (Real.pi / (n : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, (angle n hn).1], (angle n hn).2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [jonesIndex, Real.cos_pi_div_three]
  · norm_num [jonesIndex, Real.cos_pi_div_four, div_pow, Real.sq_sqrt]
  · norm_num [jonesIndex, Real.cos_pi_div_six, div_pow, Real.sq_sqrt]
  · intro m n hm hmn
    have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    have hcos := Real.strictAntiOn_cos (mem n (hm.trans hmn.le)) (mem m hm)
      (div_lt_div_of_pos_left Real.pi_pos (by linarith) hmn')
    unfold jonesIndex
    gcongr
    exact cos_nonneg m hm
  · intro n hn
    have hcos := Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (mem n hn) (angle n hn).1
    rw [Real.cos_zero] at hcos
    calc
      jonesIndex n < 4 * (1 : ℝ) ^ 2 := by
        unfold jonesIndex
        gcongr
        exact cos_nonneg n hn
      _ = 4 := by norm_num
  · have h : Continuous (fun x : ℝ => 4 * (Real.cos x) ^ 2) := by fun_prop
    unfold jonesIndex
    simpa [Function.comp_def] using
      (h.continuousAt (x := 0)).tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat Real.pi)
