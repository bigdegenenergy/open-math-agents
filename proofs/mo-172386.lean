import OMAStatements.S_mo_172386

open CategoryTheory Limits OMA.S_mo_172386

theorem OMA.solution : type_of% @OMA.S_mo_172386.main := by
  intro C _ _ _ X Y f
  have hFactor : relDiag f ≫ pbToProd f = absDiag X := by
    apply prod.hom_ext <;> simp [relDiag, pbToProd, absDiag, Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
  have hSquare : IsPullback (pbToProd f) (pullback.fst f f ≫ f)
      (prod.map f f) (absDiag Y) := by
    have hComm : pbToProd f ≫ prod.map f f = (pullback.fst f f ≫ f) ≫ absDiag Y := by
      apply prod.hom_ext
      · simp [pbToProd, absDiag, Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
      · simpa [pbToProd, absDiag, Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc] using (pullback.condition (f := f) (g := f)).symm
    refine ⟨⟨hComm⟩, ⟨?_⟩⟩
    have hFst (s : PullbackCone (prod.map f f) (absDiag Y)) :
        (s.fst ≫ prod.fst) ≫ f = s.snd := by
      simpa [absDiag, Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc] using
        congrArg (fun k => k ≫ (prod.fst : Y ⨯ Y ⟶ Y)) s.condition
    have hSnd (s : PullbackCone (prod.map f f) (absDiag Y)) :
        (s.fst ≫ prod.snd) ≫ f = s.snd := by
      simpa [absDiag, Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc] using
        congrArg (fun k => k ≫ (prod.snd : Y ⨯ Y ⟶ Y)) s.condition
    refine PullbackCone.IsLimit.mk hComm
      (fun s => pullback.lift (s.fst ≫ prod.fst) (s.fst ≫ prod.snd)
        ((hFst s).trans (hSnd s).symm)) ?_ ?_ ?_
    · intro s
      apply prod.hom_ext <;> simp [pbToProd, Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
    · intro s
      simpa [Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc] using hFst s
    · intro s m hm _
      apply pullback.hom_ext
      · simpa [pbToProd, Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc] using
          congrArg (fun k => k ≫ (prod.fst : X ⨯ X ⟶ X)) hm
      · simpa [pbToProd, Category.assoc, prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc] using
          congrArg (fun k => k ≫ (prod.snd : X ⨯ X ⟶ X)) hm
  refine ⟨hFactor, hSquare, ?_⟩
  intro P hComp hBase hY hRel
  rw [← hFactor]
  exact hComp _ _ hRel (hBase hSquare hY)
