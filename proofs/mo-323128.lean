import OMAStatements.S_mo_323128

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open OMA.S_mo_323128

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_323128.main := by
  intro C D _ _ J K _ _ _ _ L _ _ _ α
  let A := (constantSheaf J AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  let B := (constantSheaf K AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  let t : Ext B (L.obj A) 0 := α.app A (Ext.mk₀ (𝟙 A))
  let β : ∀ n, Sheaf.functorH J n ⟶ L ⋙ Sheaf.functorH K n := fun n =>
    { app := fun X => AddCommGrpCat.ofHom
        { toFun := fun x : X.H n => t.comp (x.mapExactFunctor L) (zero_add n)
          map_zero' := by simp
          map_add' := by intro x y; simp [Ext.comp_add] }
      naturality := by
        intro X Y f
        apply AddCommGrpCat.ext
        intro x
        change Ext A X n at x
        change t.comp ((x.comp (Ext.mk₀ f) (add_zero n)).mapExactFunctor L)
            (zero_add n) =
          (t.comp (x.mapExactFunctor L) (zero_add n)).comp (Ext.mk₀ (L.map f)) (add_zero n)
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
        exact (Ext.comp_assoc t (x.mapExactFunctor L) (Ext.mk₀ (L.map f))
          (zero_add n) (add_zero n) (by simp)).symm }
  refine ⟨β, ?_, ?_⟩
  · apply NatTrans.ext
    funext X
    apply AddCommGrpCat.ext
    intro x
    change Ext A X 0 at x
    let f : A ⟶ X := Ext.homEquiv₀ x
    have hf : Ext.mk₀ f = x := Ext.mk₀_homEquiv₀_apply x
    have h := congrArg (fun g : (Sheaf.functorH J 0).obj A ⟶
      (L ⋙ Sheaf.functorH K 0).obj X => g (Ext.mk₀ (𝟙 A))) (α.naturality f)
    change α.app X ((Ext.mk₀ (𝟙 A)).comp (Ext.mk₀ f) (add_zero 0)) =
      t.comp (Ext.mk₀ (L.map f)) (add_zero 0) at h
    rw [Ext.mk₀_id_comp, hf] at h
    change t.comp (x.mapExactFunctor L) (zero_add 0) = α.app X x
    rw [← hf, Ext.mapExactFunctor_mk₀]
    rw [hf]
    exact h.symm
  · intro S hS n x
    change t.comp ((x.comp hS.extClass rfl).mapExactFunctor L) (zero_add (n + 1)) =
      (t.comp (x.mapExactFunctor L) (zero_add n)).comp (hS.map_of_exact L).extClass rfl
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact (Ext.comp_assoc t (x.mapExactFunctor L) (hS.map_of_exact L).extClass
      (zero_add n) rfl (by simp)).symm
