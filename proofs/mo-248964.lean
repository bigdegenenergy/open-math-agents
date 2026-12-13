import OMAStatements.S_mo_248964

open OMA.S_mo_248964

theorem OMA.solution : type_of% @OMA.S_mo_248964.main := by
  intro G _
  have mem_residual (x : G) :
      x ∈ finiteResidual G ↔
        ∀ (N : Subgroup G) (_ : N.Normal) (_ : Finite (G ⧸ N)), x ∈ N := by
    simp only [finiteResidual, Subgroup.mem_iInf]
  have forward (φ : MulAut G) (x : G) (hx : x ∈ finiteResidual G) :
      φ x ∈ finiteResidual G := by
    apply (mem_residual _).2
    intro N hN hFinite
    let f := (QuotientGroup.mk' N).comp φ.toMonoidHom
    have hk : f.ker = N.comap φ.toMonoidHom := by
      ext y
      exact (MonoidHom.mem_ker (f := f)).trans (QuotientGroup.eq_one_iff (N := N) (φ y))
    have hSurj : Function.Surjective f :=
      (QuotientGroup.mk'_surjective N).comp φ.surjective
    have hComapFinite : Finite (G ⧸ N.comap φ.toMonoidHom) := by
      rw [← hk]
      exact Finite.of_injective
        (QuotientGroup.quotientKerEquivOfSurjective f hSurj)
        (QuotientGroup.quotientKerEquivOfSurjective f hSurj).injective
    exact (mem_residual x).1 hx _ (hN.comap _) hComapFinite
  refine ⟨?_, ?_⟩
  · intro φ
    ext x
    change φ x ∈ finiteResidual G ↔ x ∈ finiteResidual G
    exact ⟨fun hx => by simpa only [φ.symm_apply_apply] using forward φ.symm (φ x) hx,
      forward φ x⟩
  · letI hNormal : (finiteResidual G).Normal :=
      ⟨fun x hx g => (mem_residual _).2 fun N hN hFinite =>
        hN.conj_mem x ((mem_residual x).1 hx N hN hFinite) g⟩
    refine ⟨hNormal, ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (finiteResidual G) x
    have hy : y ∉ finiteResidual G := fun hy =>
      hx ((QuotientGroup.eq_one_iff y).2 hy)
    classical
    have hWitness : ∃ (N : Subgroup G) (_ : N.Normal) (_ : Finite (G ⧸ N)), y ∉ N := by
      by_contra h
      exact hy ((mem_residual y).2 fun N hN hFinite =>
        not_not.mp fun hyN => h ⟨N, hN, hFinite, hyN⟩)
    obtain ⟨N, hN, hFinite, hyN⟩ := hWitness
    have hle : finiteResidual G ≤ N := fun z hz => (mem_residual z).1 hz N hN hFinite
    let f := QuotientGroup.map (finiteResidual G) N (MonoidHom.id G) hle
    have hSurj : Function.Surjective f :=
      QuotientGroup.map_surjective_of_surjective (finiteResidual G) N (MonoidHom.id G) (QuotientGroup.mk'_surjective N) hle
    refine ⟨f.ker, inferInstance, ?_, ?_⟩
    · exact Finite.of_injective
        (QuotientGroup.quotientKerEquivOfSurjective f hSurj)
        (QuotientGroup.quotientKerEquivOfSurjective f hSurj).injective
    · intro h
      exact hyN ((QuotientGroup.eq_one_iff y).1 (MonoidHom.mem_ker.1 h))
