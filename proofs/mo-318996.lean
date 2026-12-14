import OMAStatements.S_mo_318996

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_318996

namespace OMA.P_mo_318996

theorem zfSetGraph {a b : ZFSet.{0}}
    (f : Elements (· ∈ ·) a → Elements (· ∈ ·) b) :
    Coded (· ∈ ·) ZFSet.pair f := by
  refine ⟨ZFSet.pairSep (fun x y => ∃ hx : x ∈ a, y = (f ⟨x, hx⟩).val) a b, ?_⟩
  intro p
  simp only [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, _, hp, hx', rfl⟩
    exact ⟨⟨x, hx⟩, hp⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, (f x).val, (f x).property, rfl, x.property, rfl⟩

def zfSetUniverse : MaterialUniverse where
  Carrier := ZFSet.{0}
  mem := (· ∈ ·)
  extensional _ _ h := ZFSet.ext_iff.2 h
  one := {∅}
  point := ∅
  mem_one _ := ZFSet.mem_singleton
  pair := ZFSet.pair
  pair_injective := ZFSet.pair_injective
  identity _ := zfSetGraph id
  compose := fun {a b c f g} _ _ => zfSetGraph (g ∘ f)
  constant := fun a {b} y => zfSetGraph (a := a) (b := b) (fun _ => y)

def singletonObj (M : MaterialUniverse) : M.Obj := ⟨M.one⟩

def singletonElement (M : MaterialUniverse) : Elements M.mem M.one :=
  ⟨M.point, (M.mem_one _).2 rfl⟩

def constantHom (M : MaterialUniverse) (X Y : M.Obj)
    (y : Elements M.mem Y.asSet) : X ⟶ Y :=
  ⟨fun _ => y, M.constant X.asSet y⟩

def singletonTerminal (M : MaterialUniverse) : IsTerminal (singletonObj M) := by
  refine IsTerminal.ofUniqueHom (fun X => constantHom M X (singletonObj M)
    (singletonElement M)) ?_
  intro X f
  apply Subtype.ext
  funext x
  apply Subtype.ext
  exact (M.mem_one _).1 (f.val x).property

theorem singletonSeparator (M : MaterialUniverse) : IsSeparator (singletonObj M) := by
  apply (isSeparator_def _).2
  intro X Y f g h
  apply Subtype.ext
  funext x
  have hx := h (constantHom M (singletonObj M) X x)
  exact congrArg (fun k : singletonObj M ⟶ Y => k.val (singletonElement M)) hx

abbrev TwoComponentTopos := (Discrete Bool)ᵒᵖ ⥤ Type 1

def componentTypes : Bool → Type 1
  | false => PEmpty
  | true => PUnit

def oneComponent : TwoComponentTopos :=
  (Discrete.opposite Bool).functor ⋙ Discrete.functor componentTypes

def twoPoints : TwoComponentTopos :=
  (Functor.const _).obj (ULift.{1} Bool)

def choosePoint (b : Bool) : oneComponent ⟶ twoPoints where
  app _ := TypeCat.ofHom (fun _ => ULift.up b)
  naturality := by
    intros
    rfl

theorem choosePoint_ne : choosePoint false ≠ choosePoint true := by
  intro h
  have h' := congrArg (fun k : oneComponent ⟶ twoPoints =>
    (k.app (Opposite.op (Discrete.mk true)) PUnit.unit).down) h
  exact Bool.false_ne_true h'

theorem terminalNotSeparator {T : TwoComponentTopos} (hT : IsTerminal T) :
    ¬ IsSeparator T := by
  intro h
  apply choosePoint_ne
  apply h.def
  intro f
  let F : TwoComponentTopos := (Functor.const _).obj PUnit
  let i := Opposite.op (Discrete.mk false)
  exact PEmpty.elim (f.app i ((hT.from F).app i PUnit.unit))

end OMA.P_mo_318996

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318996.main) := by
  intro h
  open OMA.P_mo_318996 in
  obtain ⟨M, ⟨e⟩⟩ := h TwoComponentTopos inferInstance inferInstance inferInstance
  exact terminalNotSeparator ((singletonTerminal M).isTerminalObj e.functor)
    ((singletonSeparator M).of_equivalence e)
