import OMAStatements.S_mo_128153
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

open OMA.S_mo_128153

namespace OMA.P_mo_128153

abbrev Phase (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

lemma split_coords {n : ℕ} (q p : Fin n → ℝ) :
    (q, p) =
      (∑ i, q i • ((Pi.single i 1, 0) : Phase n)) +
      (∑ i, p i • ((0, Pi.single i 1) : Phase n)) := by
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_mk, smul_zero,
      Finset.sum_const_zero, add_zero]
    exact pi_eq_sum_univ' q
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_mk, smul_zero,
      Finset.sum_const_zero, zero_add]
    exact pi_eq_sum_univ' p

lemma derivative_eval {n : ℕ} {H : Phase n → ℝ} {z : Phase n}
    (h : DifferentiableAt ℝ (fderiv ℝ H) z) (u v : Phase n) :
    fderiv ℝ (fun w => fderiv ℝ H w v) z u = fderiv ℝ (fderiv ℝ H) z u v := by
  have hc : DifferentiableAt ℝ (fun _ : Phase n => v) z := differentiableAt_const v
  rw [fderiv_clm_apply h hc]
  simp

end OMA.P_mo_128153

open OMA.P_mo_128153

theorem OMA.solution : type_of% @OMA.S_mo_128153.main := by
  intro n H hH z
  constructor
  · change fderiv ℝ H z ((fun i => dP i H z), (fun i => -dQ i H z)) = 0
    rw [split_coords]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    change dP i H z * dQ i H z + -dQ i H z * dP i H z = 0
    ring
  · have hd : DifferentiableAt ℝ (fderiv ℝ H) z :=
      (hH.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hs : IsSymmSndFDerivAt ℝ H z := hH.contDiffAt.isSymmSndFDerivAt (by simp)
    apply Finset.sum_eq_zero
    intro i _
    change
      fderiv ℝ (fun w => fderiv ℝ H w (0, Pi.single i 1)) z (Pi.single i 1, 0) +
        fderiv ℝ (-(fun w => fderiv ℝ H w (Pi.single i 1, 0))) z (0, Pi.single i 1) = 0
    rw [fderiv_neg]
    simp only [ContinuousLinearMap.neg_apply, derivative_eval hd]
    rw [hs.eq (Pi.single i 1, 0) (0, Pi.single i 1), add_neg_cancel]
