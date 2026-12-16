import OMAStatements.S_mo_361701

open CategoryTheory MorphismProperty
open OMA.S_mo_361701

universe u

namespace OMA.P_mo_361701

theorem leftHornFactorization :
    ∃ F : FunctorialFactorizationData (leftAnodyne.{u}) (leftFibrations.{u}),
      ∀ f : Arrow SSet.{u},
        transfiniteCompositionsOfShape (coproducts.{u} leftHorns.{u}).pushouts ℕ
          (F.i.app f) := by
  letI := Cardinal.fact_isRegular_aleph0.{u}
  letI := Cardinal.orderBotAleph0OrdToType.{u}
  have hSmall (n : ℕ) : IsSmall.{u} (MorphismProperty.ofHoms
      (fun i : Fin (n + 1) ↦ (SSet.horn.{u} (n + 1) i.castSucc).ι)) :=
    isSmall_ofHoms ..
  letI : IsSmall.{u} leftHorns.{u} := isSmall_iSup _
  letI : IsCardinalForSmallObjectArgument leftHorns.{u} Cardinal.aleph0.{u} :=
    { preservesColimit := by
        intro A B X Y i hi f hf
        have : IsFinitelyPresentable.{u} A := by
          simp only [leftHorns, iSup_iff] at hi
          obtain ⟨n, ⟨i⟩⟩ := hi
          infer_instance
        infer_instance }
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  refine ⟨SmallObject.functorialFactorizationData leftHorns.{u} Cardinal.aleph0.{u}, ?_⟩
  intro f
  rw [transfiniteCompositionsOfShape_eq_of_orderIso _ e]
  exact SmallObject.transfiniteCompositionsOfShape_ιObj leftHorns.{u} Cardinal.aleph0.{u} f.hom

end OMA.P_mo_361701

theorem OMA.solution : type_of% @OMA.S_mo_361701.main :=
  OMA.P_mo_361701.leftHornFactorization
