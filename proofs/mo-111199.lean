import OMAStatements.S_mo_111199

open OMA.S_mo_111199
open Complex ComplexConjugate

namespace OMA.P_mo_111199

lemma fe (s : ℂ) (hs : ∀ n : ℕ, s ≠ n) :
    riemannZeta s = chi s * riemannZeta (1-s) := by
  have hn : ∀ n : ℕ, 1-s ≠ -(n : ℂ) := by
    intro n h
    apply hs (n+1)
    push_cast
    linear_combination -h
  have h1 : 1-s ≠ 1 := by
    intro h
    apply hs 0
    push_cast
    linear_combination -h
  have h := riemannZeta_one_sub hn h1
  rw [sub_sub_cancel, neg_sub] at h
  have hp : ((2:ℂ) * (Real.pi:ℂ)) ^ (s-1) =
      (2:ℂ) ^ (s-1) * (Real.pi:ℂ) ^ (s-1) := by
    simpa only [ofReal_ofNat] using
      (mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le (s-1))
  have htwo : (2:ℂ) ^ s = 2 * (2:ℂ) ^ (s-1) := by
    conv_lhs => rw [show s = 1 + (s-1) by ring, cpow_add _ _ (by norm_num), cpow_one]
  have hcos : cos (Real.pi * (1-s) / 2) = sin (Real.pi * s / 2) := by
    rw [show (Real.pi:ℂ) * (1-s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
      cos_pi_div_two_sub]
  rw [h, hp, hcos, chi, htwo]
  ring

end OMA.P_mo_111199

theorem OMA.solution : type_of% @OMA.S_mo_111199.main := by
  intro s hs hb
  have hd : riemannZeta (1 - conj s) = conj (riemannZeta (1-s)) := by
    rw [← riemannZeta_conj]
    simp
  have hc : riemannZeta (1-conj s) ≠ 0 := by
    rw [hd]
    simpa using hb
  let x := riemannZeta s / riemannZeta (1-conj s)
  have hx : conj x = riemannZeta (conj s) / riemannZeta (1-s) := by
    simp [x, hd, riemannZeta_conj]
  have hp : gPlus s = conj x + x := by rw [gPlus, hx]
  have hm : gMinus s = conj x - x := by rw [gMinus, hx]
  have hnorm : ‖x‖ = ‖chi s‖ := by
    have hf := OMA.P_mo_111199.fe s hs
    unfold x
    rw [norm_div, hd, norm_conj, hf, norm_mul]
    field_simp
  have hsum : ‖gPlus s‖ ^ 2 + ‖gMinus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2 := by
    rw [hp, hm, parallelogram_law_with_norm ℂ, norm_conj, hnorm]
    ring
  refine ⟨⟨?_, ?_, hsum⟩, ?_, ?_, ?_, ?_⟩
  · rw [hp, add_im, conj_im]
    ring
  · rw [hm, sub_re, conj_re, sub_self]
  · constructor
    · intro h
      rw [h, norm_zero] at hsum
      have h1 := norm_nonneg (gPlus s)
      have h2 := norm_nonneg (chi s)
      nlinarith
    · intro h
      rw [h] at hsum
      have h0 : ‖gMinus s‖ = 0 := by nlinarith
      exact norm_eq_zero.mp h0
  · constructor
    · simp only [gPlus, conj_conj]
      ring
    · simp only [gMinus, conj_conj]
      ring
  · intro ha
    have hae : riemannZeta (conj s) ≠ 0 := by
      rw [riemannZeta_conj]
      simpa using ha
    constructor
    · simp only [gMinus, map_sub, map_one, sub_sub_cancel]
      rw [div_sub_div _ _ ha hae, div_sub_div _ _ hb hc]
      simp only [div_eq_zero_iff, mul_eq_zero, ha, hae, hb, hc, or_false]
      ring_nf
    · simp only [gPlus, map_sub, map_one, sub_sub_cancel]
      rw [div_add_div _ _ ha hae, div_add_div _ _ hb hc]
      simp only [div_eq_zero_iff, mul_eq_zero, ha, hae, hb, hc, or_false]
      ring_nf
  · intro hre
    have he : conj s = 1 - s := by
      apply Complex.ext
      · simp
        linarith
      · simp
    have he' : 1 - conj s = s := by rw [he, sub_sub_cancel]
    rw [gMinus, he', he, div_self hb]
    by_cases ha : riemannZeta s = 0
    · have hh : riemannZeta (conj s) = 0 := by rw [riemannZeta_conj, ha, map_zero]
      rw [he] at hh
      contradiction
    · rw [div_self ha, sub_self]
