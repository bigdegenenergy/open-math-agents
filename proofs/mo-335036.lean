import OMAStatements.S_mo_335036

open OMA.S_mo_335036

theorem OMA.solution : type_of% @OMA.S_mo_335036.main := by
  intro G _
  have hzero : IsClosed ({f | f 0 = 1} : Set (G → Circle)) :=
    isClosed_eq (continuous_apply (0 : G)) continuous_const
  have hadd (x y : G) :
      IsClosed ({f | f (x + y) = f x * f y} : Set (G → Circle)) :=
    isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).mul (continuous_apply y))
  have hclosed : IsClosed (charSet G) := by
    have heq : charSet G = {f | f 0 = 1} ∩
        ⋂ x : G, ⋂ y : G, {f | f (x + y) = f x * f y} := by
      ext f
      simp [charSet]
    rw [heq]
    exact hzero.inter (isClosed_iInter fun x => isClosed_iInter (hadd x))
  exact ⟨hclosed, hclosed.isCompact, isCompact_iff_compactSpace.mp hclosed.isCompact, inferInstance⟩
