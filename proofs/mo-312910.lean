import OMAStatements.S_mo_312910

open OMA.S_mo_312910

theorem OMA.solution : type_of% @OMA.S_mo_312910.main := by
  intro n
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let D := {v : E // v ≠ 0}
  let S := {v : E // ‖v‖ = 1}
  have norm_ne (u : D) : ‖u.val‖ ≠ 0 := by
    exact (norm_pos_iff.mpr u.property).ne'
  let normalize (u : D) : S :=
    ⟨‖u.val‖⁻¹ • u.val, norm_smul_inv_norm (𝕜 := ℝ) u.property⟩
  let includeSphere (v : S) : D := ⟨v.val, by
    intro h
    simpa [h] using v.property⟩
  have same (u v : D) (h : (posRaySetoid n).r u v) :
      normalize u = normalize v := by
    obtain ⟨r, hr, hu⟩ := h
    apply Subtype.val_injective
    change ‖u.val‖⁻¹ • u.val = ‖v.val‖⁻¹ • v.val
    rw [hu, norm_smul_of_nonneg hr.le, smul_smul]
    have hc : (r * ‖v.val‖)⁻¹ * r = ‖v.val‖⁻¹ := by
      field_simp [hr.ne', norm_ne v]
    rw [hc]
  have normalize_cont : Continuous normalize := by
    have hv : Continuous (fun u : D => u.val) := continuous_subtype_val
    exact ((hv.norm.inv₀ norm_ne).smul hv).subtype_mk _
  refine ⟨{
    toFun := Quotient.lift normalize same
    invFun := fun v => Quotient.mk (posRaySetoid n) (includeSphere v)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := normalize_cont.quotient_lift same
    continuous_invFun := continuous_quotient_mk'.comp
      (continuous_subtype_val.subtype_mk _)
  }⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro u
    change Quotient.mk (posRaySetoid n) (includeSphere (normalize u)) =
      Quotient.mk (posRaySetoid n) u
    apply Quotient.sound
    exact ⟨‖u.val‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr u.property), rfl⟩
  · intro v
    apply Subtype.val_injective
    change ‖v.val‖⁻¹ • v.val = v.val
    rw [v.property, inv_one, one_smul]
