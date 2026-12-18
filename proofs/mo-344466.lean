import OMAStatements.S_mo_344466

open OMA.S_mo_344466
open MeasureTheory

namespace OMA.P_mo_344466

lemma gaussian_integrable : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := 1) (by norm_num) 0 0
  simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h.norm

end OMA.P_mo_344466

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344466.main) := by
  intro h
  have hBargmann : InBargmannSpace (fun _ : ℂ => (1 : ℂ)) := by
    refine ⟨analyticOnNhd_const, ?_⟩
    simpa using OMA.P_mo_344466.gaussian_integrable
  have hHermite : SolvesHermite 0 (fun _ : ℂ => (1 : ℂ)) := by
    intro z
    simp [deriv_const']
  have hZero := h 0 _ hBargmann hHermite
  exact one_ne_zero (congrFun hZero (0 : ℂ))
