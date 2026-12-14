import OMAStatements.S_mo_424658

open OMA.S_mo_424658

theorem OMA.solution : type_of% @OMA.S_mo_424658.main := by
  intro G inst
  let c : G →* MulAut G := MulAut.conj
  change c.ker = Subgroup.center G ∧
    (∃ Φ : (G ⧸ Subgroup.center G) →* MulAut G,
      Function.Injective Φ ∧ Φ.range = c.range) ∧ c.range.Normal
  have hk : c.ker = Subgroup.center G := by
    ext z
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro hz g
      have h : z * g * z⁻¹ = g :=
        congrArg (fun f : MulAut G => f g) hz
      simpa [mul_assoc] using (congrArg (fun x : G => x * z) h).symm
    · intro hz
      apply MulEquiv.ext
      intro g
      change z * g * z⁻¹ = g
      rw [← hz g]
      simp [mul_assoc]
  let Φ := QuotientGroup.lift (Subgroup.center G) c hk.ge
  refine ⟨hk, ⟨Φ, ?_, ?_⟩, ?_⟩
  · apply (injective_iff_map_eq_one Φ).mpr
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
    intro hg
    apply (QuotientGroup.eq_one_iff g).mpr
    rw [← hk, MonoidHom.mem_ker]
    exact hg
  · ext a
    rw [MonoidHom.mem_range, MonoidHom.mem_range]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
      exact ⟨g, hq⟩
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk' (Subgroup.center G) g, rfl⟩
  · refine ⟨?_⟩
    intro a ha f
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp ha
    apply MonoidHom.mem_range.mpr
    refine ⟨f g, MulEquiv.ext fun x => ?_⟩
    change MulAut.conj (f g) x = (f * MulAut.conj g * f⁻¹) x
    simp
