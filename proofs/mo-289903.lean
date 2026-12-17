import OMAStatements.S_mo_289903

namespace OMA.P_mo_289903

open CategoryTheory Limits HomotopicalAlgebra Opposite
open OMA.S_mo_289903

local instance : CategoryWithCofibrations Prop := cof
local instance : CategoryWithFibrations Prop := fib
local instance : CategoryWithWeakEquivalences Prop := weq

private abbrev propModel : ModelCategory Prop where
  categoryWithCofibrations := cof
  categoryWithFibrations := fib
  categoryWithWeakEquivalences := weq
  cm2 := by
    change (⊤ : MorphismProperty Prop).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := ⟨fun _ _ => trivial⟩
  cm3b := ⟨fun _ _ => trivial⟩
  cm3c := by
    change (MorphismProperty.isomorphisms Prop).IsStableUnderRetracts
    infer_instance
  cm4a i p hi _ _ := by
    haveI : IsIso i := hi.mem
    infer_instance
  cm4b i p hi _ _ := by
    haveI : IsIso i := hi.mem
    infer_instance
  cm5a := ⟨fun {X _} f =>
    ⟨{ Z := X, i := 𝟙 X, p := f, hi := ⟨(inferInstance : IsIso (𝟙 X)), trivial⟩, hp := trivial }⟩⟩
  cm5b := ⟨fun {X _} f =>
    ⟨{ Z := X, i := 𝟙 X, p := f, hi := (inferInstance : IsIso (𝟙 X)), hp := ⟨trivial, trivial⟩ }⟩⟩

private def identityOperad : ThinOperad where
  operations n := n = 1
  unit := rfl
  substitute n k hn hk := by
    subst n
    simpa only [Fin.sum_univ_one] using hk 0

private theorem isIdentity : IsIdentityOperad identityOperad :=
  fun _ => Iff.rfl

private abbrev algModel : ModelCategory (Algebra identityOperad) :=
  letI := propModel
  letI := algebraCof isIdentity
  letI := algebraFib isIdentity
  letI := algebraWeq isIdentity
  ModelCategory.transport (algebraEquivalence isIdentity) rfl rfl rfl

private theorem barDegree {O : ThinOperad} (h : IsIdentityOperad O) (X : Prop) (n : ℕ) :
    (bar h X).obj (op (SimplexCategory.mk n)) =
      (((freeForgetAdjunction h).toComonad.toFunctor.obj)^[n + 1])
        ((algebraEquivalence h).inverse.obj X) := by
  have hobj (A : Algebra O) : (freeForgetAdjunction h).toComonad.toFunctor.obj A = A := rfl
  have iterateObj (k : ℕ) (A : Algebra O) :
      (((freeForgetAdjunction h).toComonad.toFunctor.obj)^[k]) A = A := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hobj]
  exact (iterateObj (n + 1) _).symm

private theorem zeroLatchingEmpty (f : LatchingIndex 0) : False :=
  Nat.not_lt_zero _ f.prop.2

private theorem barTrueFails : ¬ ReedyCofibrant isIdentity (bar isIdentity True) := by
  letI := algebraColimits isIdentity
  intro h
  let forget := (algebraEquivalence isIdentity).functor
  let free := (algebraEquivalence isIdentity).inverse
  let f := latchingMap (bar isIdentity True) 0
  haveI : IsIso (forget.map f) := h 0
  let c : Cocone (latchingForget 0 ⋙ bar isIdentity True) :=
    { pt := free.obj False
      ι := { app := fun d => (zeroLatchingEmpty d).elim } }
  have backwards := inv (forget.map f) ≫ forget.map (colimit.desc _ c)
  exact leOfHom backwards True.intro

end OMA.P_mo_289903

open OMA.P_mo_289903 in
theorem OMA.solution : type_of% @OMA.S_mo_289903.main :=
  ⟨propModel, identityOperad, isIdentity, algModel,
    rfl, rfl, rfl, rfl, rfl, rfl, barTrueFails⟩
