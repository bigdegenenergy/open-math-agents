import OMAStatements.S_mo_477092

open OMA.S_mo_477092
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_477092.main := by
  intro k L hk hL hAlg
  constructor
  · intro X
    letI : LieRing (X → L) :=
      { (inferInstance : AddCommGroup (X → L)) with
        bracket := fun f g x => ⁅f x, g x⁆
        add_lie := fun f g h => funext fun x => add_lie (f x) (g x) (h x)
        lie_add := fun f g h => funext fun x => lie_add (f x) (g x) (h x)
        lie_self := fun f => funext fun x => lie_self (f x)
        leibniz_lie := fun f g h => funext fun x => leibniz_lie (f x) (g x) (h x) }
    letI : LieAlgebra k (X → L) :=
      { (inferInstance : Module k (X → L)) with
        lie_smul := fun t f g => funext fun x => lie_smul t (f x) (g x) }
    refine ⟨inferInstance, inferInstance, ?_, ?_⟩
    · intros
      rfl
    · intro M hM hMod hRM hLM
      letI : LieRingModule (X → L) (X → M) :=
        { bracket := fun f m x => ⁅f x, m x⁆
          add_lie := fun f g m => funext fun x => add_lie (f x) (g x) (m x)
          lie_add := fun f m n => funext fun x => lie_add (f x) (m x) (n x)
          leibniz_lie := fun f g m => funext fun x => leibniz_lie (f x) (g x) (m x) }
      letI : LieModule k (X → L) (X → M) :=
        { smul_lie := fun t f m => funext fun x => smul_lie t (f x) (m x)
          lie_smul := fun t f m => funext fun x => lie_smul t (f x) (m x) }
      refine ⟨inferInstance, inferInstance, ?_⟩
      intros
      rfl
  · intro A hA hKA
    refine ⟨LieAlgebra.ExtendScalars.instLieRing k A L,
      LieAlgebra.ExtendScalars.instBaseLieAlgebra k A L, ?_⟩
    exact LieAlgebra.ExtendScalars.bracket_tmul k A L L
