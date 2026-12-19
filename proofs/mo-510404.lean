import OMAStatements.S_mo_510404

/-! Restriction along the Kan extension induces the represented hom bijections. -/

open OMA.S_mo_510404 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_510404.main := by
  intro A B I P T _ _ _ _ _ h g F W power X Y L
  dsimp only
  intro kan onB onA changePower naturalB naturalA comparison
  have bijective (t : SSet.hoFunctor.obj T) :
      Function.Bijective (fun e : Y ⟶ t => L ≫ e) := by
    have commutes (e : Y ⟶ t) :
        onA t (L ≫ e) = (restrict h T).map (onB t e) := by
      rw [naturalA Y t e L, comparison, ← Functor.map_comp,
        ← naturalB Y t e (𝟙 Y), Category.id_comp]
    exact ((onA t).bijective.of_comp_iff' _).mp
      (show Function.Bijective (fun e => onA t (L ≫ e)) by
        simp only [commutes]
        exact (kan _).comp (onB t).bijective)
  obtain ⟨inverse, rightInverse⟩ := (bijective X).2 (𝟙 X)
  change L ≫ inverse = 𝟙 X at rightInverse
  have leftInverse : inverse ≫ L = 𝟙 Y := (bijective Y).1 (by
    change L ≫ (inverse ≫ L) = L ≫ 𝟙 Y
    rw [← Category.assoc, rightInverse, Category.id_comp, Category.comp_id])
  refine ⟨⟨⟨inverse, rightInverse, leftInverse⟩⟩, ?_⟩
  intro M Z _
  let S := restrict (M.rep L) Z
  let U := restrict (M.rep inverse) Z
  have unit : 𝟭 _ ≅ S ⋙ U :=
    (M.unit Y Z).symm ≪≫ (by simpa only [leftInverse] using M.comp inverse L Z)
  have counit : U ⋙ S ≅ 𝟭 _ :=
    (by simpa only [rightInverse] using (M.comp L inverse Z).symm) ≪≫ M.unit X Z
  let E := CategoryTheory.Equivalence.mk S U unit counit
  have : S.IsEquivalence := E.isEquivalence_functor
  exact ⟨inferInstance, fun K H => S.asEquivalence.fullyFaithfulFunctor.map_bijective K H⟩
