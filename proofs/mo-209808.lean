import OMAStatements.S_mo_209808

open OMA.S_mo_209808

theorem OMA.solution : type_of% @OMA.S_mo_209808.main := by
  intro L M inst A M₀ hA hmin
  have arcToType : ∀ a b : M, LascarArc (L := L) A a b →
      SameTypeOver (L := L) (M₀ : Set M) a b := by
    intro a b h k φ c
    obtain ⟨N, hN, htype⟩ := h
    exact htype k φ (fun i => ⟨(c i : M), hmin N hN (c i).property⟩)
  have typeToArc : ∀ a b : M, SameTypeOver (L := L) (M₀ : Set M) a b →
      LascarArc (L := L) A a b := by
    intro a b h
    exact ⟨M₀, hA, h⟩
  have eqvToType : ∀ a b : M, Relation.EqvGen (LascarArc (L := L) A) a b →
      SameTypeOver (L := L) (M₀ : Set M) a b := by
    intro a b h
    induction h with
    | rel x y h => exact arcToType x y h
    | refl x => exact fun _ _ _ => Iff.rfl
    | symm x y _ ih => exact fun k φ c => (ih k φ c).symm
    | trans x y z _ _ ihxy ihyz => exact fun k φ c => (ihxy k φ c).trans (ihyz k φ c)
  constructor
  · intro a b
    exact ⟨eqvToType a b, fun h => Relation.EqvGen.rel a b (typeToArc a b h)⟩
  · intro a b
    exact ⟨fun h => typeToArc a b (eqvToType a b h), Relation.EqvGen.rel a b⟩
