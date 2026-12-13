import OMAStatements.S_mo_295303

open OMA.S_mo_295303

theorem OMA.solution : type_of% @OMA.S_mo_295303.main := by
  intro p hp
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
  have hp_mem : (p : ℤ_[p]) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hproper : I ≠ ⊤ := by
    intro htop
    exact (PadicInt.not_isUnit_iff.mpr (PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl p)))
      (Ideal.span_singleton_eq_top.mp htop)
  have hno : ¬ ∃ K : Ideal ℤ_[p], IsCompl I K := by
    rintro ⟨K, hK⟩
    have hbot : K = ⊥ := K.eq_bot_iff.mpr (fun x hx => by
      have hmul : (p : ℤ_[p]) * x ∈ I ⊓ K :=
        Submodule.mem_inf.mpr ⟨I.mul_mem_right x hp_mem, K.mul_mem_left _ hx⟩
      rw [disjoint_iff.mp hK.disjoint] at hmul
      exact (mul_eq_zero.mp (by simpa using hmul)).resolve_left hp_ne)
    exact hproper (eq_top_of_isCompl_bot (hbot ▸ hK))
  refine ⟨hno, ?_⟩
  intro h
  letI : IsSemisimpleModule ℤ_[p] ℤ_[p] := h
  exact hno (exists_isCompl I)
