import OMAStatements.S_mo_468532
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
open OMA.S_mo_468532 Set Matrix ComplexConjugate

namespace OMA.P_mo_468532

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem project_apply (p : V →L[ℂ] ℂ) (w v : V) :
    project p w v = v - ((p w)⁻¹ * p v) • w := rfl

theorem project_kernel (p : V →L[ℂ] ℂ) (w v : V) (hw : p w ≠ 0) :
    p (project p w v) = 0 := by
  rw [project_apply, map_sub, map_smul]
  change p v - ((p w)⁻¹ * p v) * p w = 0
  rw [mul_comm ((p w)⁻¹ * p v), ← mul_assoc, mul_inv_cancel₀ hw, one_mul, sub_self]

theorem project_reverse (p q : V →L[ℂ] ℂ) (w v : V)
    (hw : p w ≠ 0) (hv : p v = 0) : project p w (project q w v) = v := by
  have hzero : project p w w = 0 := by
    rw [project_apply, inv_mul_cancel₀ hw, one_smul, sub_self]
  have hfix : project p w v = v := by
    rw [project_apply, hv, mul_zero, zero_smul, sub_zero]
  rw [project_apply q, map_sub, map_smul, hzero, smul_zero, sub_zero, hfix]

end OMA.P_mo_468532

open OMA.P_mo_468532

theorem OMA.solution : type_of% @OMA.S_mo_468532.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ π u s t x P U hx hdiff hmaps heq hu hπ
    have hcomp := hdiff.eq (hπ.comp x hu hmaps) ((hasFDerivWithinAt_id x s).congr' heq hx)
    exact ⟨hcomp, fun y => ⟨U y, by
      simpa using DFunLike.congr_fun hcomp y⟩⟩
  · intro V _ _ X _ p a hp hsurj
    obtain ⟨w, hw⟩ := hsurj 1
    let U : Set X := {x | p x w ≠ 0}
    have ha : a ∈ U := by
      show p a w ≠ 0
      rw [hw]
      exact one_ne_zero
    have hcont : Continuous (fun x => p x w) := hp.clm_apply continuous_const
    refine ⟨U, w, isOpen_ne_fun hcont continuous_const, ha, ?_, ?_, ?_⟩
    · have hfst : Continuous (fun z : X × V => p z.1 w) := hcont.comp continuous_fst
      have hinv : ContinuousOn (fun z : X × V => (p z.1 w)⁻¹) (U ×ˢ univ) :=
        hfst.continuousOn.inv₀ (fun _ hz => hz.1)
      have happ : Continuous (fun z : X × V => p z.1 z.2) :=
        (hp.comp continuous_fst).clm_apply continuous_snd
      simp only [project_apply]
      exact continuous_snd.continuousOn.sub
        ((hinv.mul happ.continuousOn).smul continuousOn_const)
    · exact (project (p a) w).continuous.comp continuous_snd
    · intro x hx
      refine ⟨?_, fun v hv => ⟨project_kernel (p x) w v hx,
        project_reverse (p a) (p x) w v ha hv⟩,
        fun v hv => ⟨project_kernel (p a) w v ha, project_reverse (p x) (p a) w v hx hv⟩⟩
      intro y
      refine ⟨(y / p x w) • w, ?_⟩
      rw [map_smul]
      exact div_mul_cancel₀ y hx
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro X _ A b hA hb hdet hb0
      have hc : Continuous (fun x => relative (A x) (b x)) := hA.matrix_det.div hb hb0
      have hn : ∀ x, relative (A x) (b x) ≠ 0 :=
        fun x => div_ne_zero (hdet x) (hb0 x)
      refine ⟨hc, hc.div (Complex.continuous_conj.comp hc) (fun x => star_ne_zero.mpr (hn x)), ?_⟩
      intro x
      exact ⟨hn x, by
        rw [doubled, Complex.norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hn x))]⟩
    · intro A B b c
      have h : relative (A * B) (b * c) = relative A b * relative B c := by
        simp only [relative, Matrix.det_mul, div_mul_div_comm]
      refine ⟨h, ?_⟩
      rw [h]
      simp only [doubled, map_mul, div_mul_div_comm]
    · intro B C hB
      have h (D : Matrix (Fin n) (Fin n) ℂ) :
          relative (fromBlocks B 0 C D) B.det = D.det := by
        rw [relative, Matrix.det_fromBlocks_zero₁₂, mul_comm B.det, mul_div_cancel_right₀ _ hB]
      refine ⟨h, ?_⟩
      intro R hR
      rw [h, ← Complex.ofRealHom.map_det, doubled]
      change (R.det : ℂ) / conj (R.det : ℂ) = 1
      rw [Complex.conj_ofReal, div_self (Complex.ofReal_ne_zero.mpr hR)]
