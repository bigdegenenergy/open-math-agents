import OMAStatements.S_mo_429437

open OMA.S_mo_429437
open CategoryTheory

namespace OMA.P_mo_429437

variable {D : Type} [SmallCategory D]

def generator : SingleObj.star IdemMon ⟶ SingleObj.star IdemMon :=
  IdemMon.idem

def readPair (F : Idem ⥤ D) : Σ X : D, {e : X ⟶ X // e ≫ e = e} :=
  ⟨F.obj (SingleObj.star IdemMon), ⟨F.map generator, (F.map_comp generator generator).symm⟩⟩

def makeFunctor (p : Σ X : D, {e : X ⟶ X // e ≫ e = e}) : Idem ⥤ D :=
  SingleObj.functor
    { toFun := fun
        | IdemMon.one => 𝟙 p.1
        | IdemMon.idem => p.2.1
      map_one' := rfl
      map_mul' := by
        intro a b
        cases a <;> cases b
        · exact (Category.id_comp (𝟙 p.1)).symm
        · exact (Category.comp_id p.2.1).symm
        · exact (Category.id_comp p.2.1).symm
        · exact p.2.2.symm }

theorem read_make (p : Σ X : D, {e : X ⟶ X // e ≫ e = e}) :
    readPair (makeFunctor p) = p := by
  rcases p with ⟨X, e, he⟩
  rfl

theorem make_read (F : Idem ⥤ D) : makeFunctor (readPair F) = F := by
  apply Functor.hext
  · intro x
    obtain rfl : x = SingleObj.star IdemMon := Quiver.SingleObj.ext
    rfl
  · intro x y f
    obtain rfl : x = SingleObj.star IdemMon := Quiver.SingleObj.ext
    obtain rfl : y = SingleObj.star IdemMon := Quiver.SingleObj.ext
    apply heq_of_eq
    change IdemMon at f
    cases f
    · exact (F.map_id (SingleObj.star IdemMon)).symm
    · rfl

end OMA.P_mo_429437

open OMA.P_mo_429437

theorem OMA.solution : type_of% @OMA.S_mo_429437.main := by
  intro D _
  exact ⟨⟨readPair, makeFunctor, make_read, read_make⟩⟩
