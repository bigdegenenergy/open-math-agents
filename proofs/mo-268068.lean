import OMAStatements.S_mo_268068

open CategoryTheory
open OMA.S_mo_268068

namespace OMA.P_mo_268068

inductive Fork.{o,h} (HomLevel : Type h) : Type o where
  | left
  | right
  | top

section

universe x y

variable {L : Type y}

instance : DecidableEq (Fork.{x,y} L) := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

instance : Fintype (Fork.{x,y} L) where
  elems := {Fork.left, Fork.right, Fork.top}
  complete a := by cases a <;> simp

instance : PartialOrder (Fork.{x,y} L) where
  le a b := a = b ∨ b = .top
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hbc with rfl | hc
    · exact hab
    · exact Or.inr hc
  le_antisymm a b hab hba := by
    rcases hab with he | hb
    · exact he
    · rcases hba with he | ha
      · exact he.symm
      · exact ha.trans hb.symm

instance : DecidableRel ((· ≤ ·) : Fork.{x,y} L → Fork.{x,y} L → Prop) :=
  fun a b => inferInstanceAs (Decidable (a = b ∨ b = Fork.top))

instance : Category.{y} (Fork.{x,y} L) where
  Hom a b := ULift.{y} (PLift (a ≤ b))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩

def forkHom {a b : Fork.{x,y} L} (h : a ≤ b) : a ⟶ b := ⟨⟨h⟩⟩

lemma forkLe {a b : Fork.{x,y} L} (f : a ⟶ b) : a ≤ b := f.down.down

instance (a b : Fork.{x,y} L) : Subsingleton (a ⟶ b) :=
  show Subsingleton (ULift.{y} (PLift (a ≤ b))) from inferInstance

end

abbrev Base.{u} := Fork.{u,u} PUnit.{u+1}

abbrev Target.{x,y} := Fork.{x,y} PUnit.{y+1}

/-- The two lower objects of the fork map below the image of its top. -/
abbrev Forward.{x,y} :=
  {t : Target.{x,y} × Target.{x,y} × Target.{x,y} // t.1 ≤ t.2.2 ∧ t.2.1 ≤ t.2.2}

/-- A section reverses the inequalities because precomposition reverses the index arrows. -/
abbrev Reverse.{x,y} :=
  {t : Target.{x,y} × Target.{x,y} × Target.{x,y} // t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1}

lemma forward_card.{x,y} : Fintype.card Forward.{x,y} = 11 := by decide

lemma reverse_card.{x,y} : Fintype.card Reverse.{x,y} = 9 := by decide

abbrev fiberCategory.{v,w} : Category.{v} PUnit.{w+1} where
  Hom _ _ := PUnit.{v+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

abbrev diagram.{u,v,w} : Base.{u} ⥤ Cat.{v,w} :=
  (Functor.const Base.{u}).obj (@Cat.of PUnit.{w+1} fiberCategory.{v,w})

def point.{u,v,w} (j : Base.{u}) : Grothendieck diagram.{u,v,w} := ⟨j, PUnit.unit⟩

def assignment.{u,x,y} (t : Forward.{x,y}) : Base.{u} → Target.{x,y}
  | .left => t.val.1
  | .right => t.val.2.1
  | .top => t.val.2.2

lemma assignment_mono.{u,x,y} (t : Forward.{x,y}) : Monotone (assignment.{u,x,y} t) := by
  intro a b h
  change a = b ∨ b = Fork.top at h
  rcases h with rfl | rfl
  · exact le_rfl
  · cases a
    · exact t.property.1
    · exact t.property.2
    · exact le_rfl

def forwardFunctor.{u,v,w,x,y} (t : Forward.{x,y}) :
    Grothendieck diagram.{u,v,w} ⥤ Target.{x,y} where
  obj X := assignment t X.base
  map f := forkHom (assignment_mono t (forkLe f.base))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

abbrev Sections.{u,v,w,x,y} := SectionFamily diagram.{u,v,w} Target.{x,y}

def sectionValue.{u,v,w,x,y} (S : Sections.{u,v,w,x,y}) (j : Base.{u}) : Target.{x,y} :=
  (S.fib j).obj PUnit.unit

lemma value_top_le.{u,v,w,x,y} (S : Sections.{u,v,w,x,y}) (j : Base.{u}) :
    sectionValue S .top ≤ sectionValue S j :=
  forkLe ((S.hom (forkHom (show j ≤ Fork.top from Or.inr rfl))).app PUnit.unit)

def reverseCode.{u,v,w,x,y} (S : Sections.{u,v,w,x,y}) : Reverse.{x,y} :=
  ⟨(sectionValue S .left, sectionValue S .right, sectionValue S .top),
    value_top_le S .left, value_top_le S .right⟩

def sectionHomOfValues.{u,v,w,x,y} {S T : Sections.{u,v,w,x,y}}
    (h : ∀ j, sectionValue S j = sectionValue T j) : SectionHom S T where
  app j :=
    { app := fun a => eqToHom (by
        have ha : (show PUnit.{w+1} from a) = PUnit.unit := Subsingleton.elim _ _
        exact (congrArg (S.fib j).obj ha).trans
          ((h j).trans (congrArg (T.fib j).obj ha.symm)))
      naturality := fun {_ _} _ => Subsingleton.elim _ _ }
  comm _ := by
    apply NatTrans.ext
    funext a
    exact Subsingleton.elim _ _

lemma sectionHom_unique.{u,v,w,x,y} {S T : Sections.{u,v,w,x,y}} (a b : SectionHom S T) :
    a = b := by
  have happ : a.app = b.app := by
    funext j
    apply NatTrans.ext
    funext z
    exact Subsingleton.elim _ _
  cases a
  cases b
  cases happ
  rfl

def isoOfReverseCode.{u,v,w,x,y} {S T : Sections.{u,v,w,x,y}}
    (h : reverseCode S = reverseCode T) : S ≅ T := by
  have hval : ∀ j, sectionValue S j = sectionValue T j := by
    intro j
    cases j
    · exact congrArg (fun t : Reverse.{x,y} => t.val.1) h
    · exact congrArg (fun t : Reverse.{x,y} => t.val.2.1) h
    · exact congrArg (fun t : Reverse.{x,y} => t.val.2.2) h
  exact
    { hom := sectionHomOfValues hval
      inv := sectionHomOfValues (fun j => (hval j).symm)
      hom_inv_id := sectionHom_unique _ _
      inv_hom_id := sectionHom_unique _ _ }

lemma forward_eq_of_iso.{u,v,w,x,y} {p q : Forward.{x,y}}
    (e : forwardFunctor.{u,v,w,x,y} p ≅ forwardFunctor.{u,v,w,x,y} q) : p = q := by
  have h (j : Base.{u}) : assignment p j = assignment q j :=
    le_antisymm (forkLe (e.hom.app (point j))) (forkLe (e.inv.app (point j)))
  apply Subtype.ext
  exact Prod.ext (h .left) (Prod.ext (h .right) (h .top))

lemma no_equivalence.{u,v,w,x,y}
    (e : (Grothendieck diagram.{u,v,w} ⥤ Target.{x,y}) ≌ Sections.{u,v,w,x,y}) : False := by
  let f (t : Forward.{x,y}) := reverseCode (e.functor.obj (forwardFunctor t))
  have hf : Function.Injective f := by
    intro p q hpq
    exact forward_eq_of_iso
      (e.unitIso.app (forwardFunctor p) ≪≫ e.inverse.mapIso (isoOfReverseCode hpq) ≪≫
        (e.unitIso.app (forwardFunctor q)).symm)
  have hc := Fintype.card_le_of_injective f hf
  rw [forward_card, reverse_card] at hc
  exact (by decide : ¬ 11 ≤ 9) hc

end OMA.P_mo_268068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268068.main) := by
  intro h
  obtain ⟨e⟩ := h OMA.P_mo_268068.Base OMA.P_mo_268068.diagram OMA.P_mo_268068.Target
  exact OMA.P_mo_268068.no_equivalence e
