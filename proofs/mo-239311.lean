import OMAStatements.S_mo_239311
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_239311

theorem OMA.solution : type_of% @OMA.S_mo_239311.main := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne') (congrArg Prod.snd h)
  · intro z hz
    simp [discMap, norm_mul, Complex.norm_conj, Complex.norm_real, hz,
      Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  · intro u v
    simp only [omegaStd, discMap, omegaC, Complex.mul_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · nlinarith [mul_pos (sub_pos.mpr hab) (add_pos hb ha)]
