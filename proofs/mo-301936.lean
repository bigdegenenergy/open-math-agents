import OMAStatements.S_mo_301936

open OMA.S_mo_301936

theorem OMA.solution : type_of% @OMA.S_mo_301936.main := by
  intro G H _ _ θ h
  dsimp only
  have conj_injective : Function.Injective (MulAut.conj h) :=
    (MulAut.conj h).injective
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [MonoidHom.mem_ker]
    change MulAut.conj h (θ x) = 1 ↔ θ x = 1
    simpa only [map_one, conj_injective.eq_iff] using
      (show MulAut.conj h (θ x) = MulAut.conj h 1 ↔ θ x = 1 from
        conj_injective.eq_iff)
  · exact ⟨fun hinj x y hxy => hinj (congrArg (MulAut.conj h) hxy),
      fun hinj => conj_injective.comp hinj⟩
  · apply Abelianization.hom_ext
    ext x
    simp only [MonoidHom.comp_apply, Abelianization.map_of]
    change Abelianization.of (MulAut.conj h (θ x)) = Abelianization.of (θ x)
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_right_comm,
      mul_inv_cancel, one_mul]
  · intro K _ ρ x
    change ρ (MulAut.conj h (θ x)) = _
    simp only [MulAut.conj_apply, map_mul, map_inv]
  · intro g
    ext x
    change θ (MulAut.conj g x) = MulAut.conj (θ g) (θ x)
    simp only [MulAut.conj_apply, map_mul, map_inv]
