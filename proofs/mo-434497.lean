import OMAStatements.S_mo_434497
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Ring

open OMA.S_mo_434497
open MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_434497.main := by
  intro V _ _ _ R M α Bz hR _ hα hInt hBound hCoercive f
  have hEndpoints : -R ≤ R := (neg_nonpos.mpr hR.le).trans hR.le
  let A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ∫ z in (-R)..R, Bz z u v
          map_add' := by
            intro v w
            simp only [map_add]
            exact intervalIntegral.integral_add (hInt u v) (hInt u w)
          map_smul' := by
            intro c v
            simp only [RingHom.id_apply, map_smul]
            exact intervalIntegral.integral_smul c (fun z => Bz z u v) }
      map_add' := by
        intro u w
        ext v
        change (∫ z in (-R)..R, Bz z (u + w) v) =
          (∫ z in (-R)..R, Bz z u v) + (∫ z in (-R)..R, Bz z w v)
        simp only [map_add, ContinuousLinearMap.add_apply]
        exact intervalIntegral.integral_add (hInt u v) (hInt w v)
      map_smul' := by
        intro c u
        ext v
        change (∫ z in (-R)..R, Bz z (c • u) v) =
          c • (∫ z in (-R)..R, Bz z u v)
        simp only [map_smul, ContinuousLinearMap.smul_apply]
        exact intervalIntegral.integral_smul c (fun z => Bz z u v) }
  have hA : ∀ u v, ‖A u v‖ ≤ ((R - (-R)) * M) * ‖u‖ * ‖v‖ := by
    intro u v
    change ‖∫ z in (-R)..R, Bz z u v‖ ≤ _
    calc
      _ ≤ (M * ‖u‖ * ‖v‖) * |R - (-R)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro z hz
        rw [uIoc_of_le hEndpoints] at hz
        simpa only [Real.norm_eq_abs] using hBound z (Ioc_subset_Icc_self hz) u v
      _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hEndpoints)]; ring
  let B := A.mkContinuous₂ ((R - (-R)) * M) hA
  have hB : ∀ u v, B u v = ∫ z in (-R)..R, Bz z u v := fun _ _ => rfl
  have h : IsCoercive B := by
    have hLength : 0 < R - (-R) := sub_pos.mpr ((neg_nonpos.mpr hR.le).trans_lt hR)
    refine ⟨(R - (-R)) * α, mul_pos hLength hα, ?_⟩
    intro u
    rw [hB]
    calc
      _ = (∫ _ in (-R)..R, α * ‖u‖ * ‖u‖) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on hEndpoints intervalIntegrable_const
        (hInt u u) (fun z hz => hCoercive z hz u)
  let e := h.continuousLinearEquivOfBilin
  let g := (toDual ℝ V).symm f
  have hg : ∀ v : V, ⟪g, v⟫_ℝ = f v := fun _ => toDual_symm_apply
  have he : ∀ u v : V, ⟪e u, v⟫_ℝ = B u v := h.continuousLinearEquivOfBilin_apply
  refine ⟨e.symm g, ?_, ?_⟩
  · intro v
    rw [← hB, ← he, e.apply_symm_apply, hg]
  · intro u hu
    apply e.injective
    rw [e.apply_symm_apply]
    exact (h.unique_continuousLinearEquivOfBilin (v := u) (f := g)
      (fun v => (hg v).trans ((hu v).symm.trans (hB u v).symm))).symm
