import OMAStatements.S_mo_332691

open OMA.S_mo_332691
open scoped unitInterval
open Path.Homotopic.Quotient

theorem OMA.solution : type_of% @OMA.S_mo_332691.main := by
  classical
  intro k X _ _ x _ h
  obtain ⟨mX, mI, e, hunit, hzero, hnat⟩ := h
  obtain ⟨q, hq⟩ := exists_ne (Path.Homotopic.Quotient.refl x)
  obtain ⟨p, rfl⟩ := mk_surjective q
  letI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, (0 : I).property⟩
  let straight : Path (0 : I) 1 :=
    { toFun := id, continuous_toFun := continuous_id, source' := rfl, target' := rfl }
  let f : H0 k x x := fun r => if r = mk p then 0 else 1
  have hp : ((mk straight).map p.toContinuousMap).cast p.source.symm p.target.symm =
      mk p := by
    rw [← mk_map, ← mk_cast]
    congr 1
  have hf : pull p p.source.symm p.target.symm f = 0 := by
    funext r
    rw [Subsingleton.elim r (mk straight)]
    change f (((mk straight).map p.toContinuousMap).cast p.source.symm p.target.symm) = 0
    rw [hp]
    simp [f]
  have hconst :
      ((mk (Path.refl (0 : I))).map p.toContinuousMap).cast p.source.symm p.source.symm =
        Path.Homotopic.Quotient.refl x := by
    rw [← mk_map, ← mk_cast, ← mk_refl]
    congr 1
    ext t
    exact p.source
  have heq := hnat p f e
  rw [hunit, hf, hzero] at heq
  have hval := congrFun heq (mk (Path.refl (0 : I)))
  change f (((mk (Path.refl (0 : I))).map p.toContinuousMap).cast
    p.source.symm p.source.symm) = 0 at hval
  rw [hconst] at hval
  exact one_ne_zero (by simpa [f, Ne.symm hq] using hval : (1 : k) = 0)
