import OMAStatements.S_mo_333071
import Mathlib.Tactic

open OMA.S_mo_333071

namespace OMA.P_mo_333071

theorem components_zero {α β : ℝ} {m n : ℤ} (h : diracEig α β m n = 0) :
    (m : ℝ) + α = 0 ∧ (n : ℝ) + β = 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hfactor : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  unfold diracEig at h
  have hz := (mul_eq_zero.mp h).resolve_left hfactor
  constructor
  · simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hz
  · simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hz

theorem shift_zero {α : ℝ} {m : ℤ} (hα : α = 0 ∨ α = 1 / 2)
    (h : (m : ℝ) + α = 0) : α = 0 := by
  rcases hα with hα | hα
  · exact hα
  · rw [hα] at h
    have hd : ((2 * m + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    have hd' : 2 * m + 1 = 0 := by exact_mod_cast hd
    omega

end OMA.P_mo_333071

open OMA.P_mo_333071

theorem OMA.solution : type_of% @OMA.S_mo_333071.main := by
  intro α β hα hβ
  constructor
  · constructor
    · rintro ⟨m, n, h⟩
      obtain ⟨hm, hn⟩ := components_zero h
      exact ⟨shift_zero hα hm, shift_zero hβ hn⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 0, by simp [diracEig]⟩
  · intro m n
    constructor
    · intro h
      obtain ⟨hm, hn⟩ := components_zero h
      have hm' : (m : ℝ) = 0 := by simpa only [add_zero] using hm
      have hn' : (n : ℝ) = 0 := by simpa only [add_zero] using hn
      exact ⟨by exact_mod_cast hm', by exact_mod_cast hn'⟩
    · rintro ⟨rfl, rfl⟩
      simp [diracEig]
