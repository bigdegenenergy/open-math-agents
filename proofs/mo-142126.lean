import OMAStatements.S_mo_142126

open OMA.S_mo_142126

namespace OMA.P_mo_142126

theorem fhExt {L M : Frame} {f g : FrameHom L M} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem cmExt {X Z : TopSpace} {f g : ContMap X Z} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem ssExt {X Z : SSet} {f g : SSetHom X Z}
    (h : ∀ n (x : X.obj n), f.app x = g.app x) : f = g := by
  cases f with | mk f hf =>
  cases g with | mk g hg =>
  have he : @f = @g := funext fun n => funext (h n)
  cases he
  rfl

theorem coExt {Y X} {U V : CompatOpen Y X} (h : U.openAt = V.openAt) : U = V := by
  cases U; cases V; cases h; rfl

variable {Y : CosimplicialTop} {X : SSet}

def piece (n : Nat) (x : X.obj n) : ContMap (Y.obj n) (geomReal Y X) :=
  ⟨fun y => Quot.mk _ ⟨n, x, y⟩, fun h => h n x⟩

def unpack (U : (openFrame (geomReal Y X)).Carrier) : CompatOpen Y X where
  openAt n x := (openFrameMap (piece n x)).toFun U
  compat α x y := by
    change U.1 (Quot.mk _ ⟨_, x, (Y.map α).toFun y⟩) ↔
      U.1 (Quot.mk _ ⟨_, X.map α x, y⟩)
    rw [Quot.sound (RealRel.step (Y := Y) (X := X) α x y)]

def pack (U : CompatOpen Y X) : (openFrame (geomReal Y X)).Carrier :=
  ⟨Quot.lift (fun p : RealPt Y X => (U.openAt p.deg p.simplex).1 p.pt)
    (by intro p q h; cases h with | step α x y => exact propext (U.compat α x y).symm),
    fun n x => (U.openAt n x).2⟩

theorem atSup (S : CompatOpen Y X → Prop) (n : Nat) (x : X.obj n) (y : (Y.obj n).Carrier) :
    (((realFrame Y X).sSup S).openAt n x).1 y ↔ ∃ U, S U ∧ (U.openAt n x).1 y := by
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, hy⟩
    exact ⟨U, hU, hy⟩
  · rintro ⟨U, hU, hy⟩
    exact ⟨_, ⟨U, hU, rfl⟩, hy⟩

def realIso (Y : CosimplicialTop) (X : SSet) :
    FrameIso (openFrame (geomReal Y X)) (realFrame Y X) where
  toHom := {
    toFun := unpack
    map_top := by apply coExt; rfl
    map_inf _ _ := by apply coExt; rfl
    map_sSup S := by
      apply coExt
      funext n x
      apply Subtype.ext
      funext y
      apply propext
      refine Iff.trans ?_ (atSup _ n x y).symm
      exact ⟨fun ⟨U, hU, hy⟩ => ⟨unpack U, ⟨U, hU, rfl⟩, hy⟩,
        fun ⟨_, ⟨U, hU, rfl⟩, hy⟩ => ⟨U, hU, hy⟩⟩ }
  invHom := {
    toFun := pack
    map_top := by apply Subtype.ext; funext q; exact Quot.inductionOn q (fun _ => rfl)
    map_inf _ _ := by apply Subtype.ext; funext q; exact Quot.inductionOn q (fun _ => rfl)
    map_sSup S := by
      apply Subtype.ext
      funext q
      refine Quot.inductionOn q ?_
      rintro ⟨n, x, y⟩
      apply propext
      change (((realFrame Y X).sSup S).openAt n x).1 y ↔ _
      refine (atSup S n x y).trans ?_
      exact ⟨fun ⟨U, hU, hy⟩ => ⟨pack U, ⟨U, hU, rfl⟩, hy⟩,
        fun ⟨_, ⟨U, hU, rfl⟩, hy⟩ => ⟨U, hU, hy⟩⟩ }
  left_inv U := by apply Subtype.ext; funext q; exact Quot.inductionOn q (fun _ => rfl)
  right_inv U := by apply coExt; rfl

def toN (Y : CosimplicialTop) (X : SSet) (L : Frame)
    (φ : FrameHom L (openFrame (geomReal Y X))) : SSetHom X (locNerve Y L) where
  app {n} x := FrameHom.comp (openFrameMap (piece n x)) φ
  natural α x := by
    apply fhExt
    funext a
    apply Subtype.ext
    funext y
    exact congrArg (φ.toFun a).1 (Quot.sound (RealRel.step (Y := Y) (X := X) α x y))

def fromN (Y : CosimplicialTop) (X : SSet) (L : Frame) (ψ : SSetHom X (locNerve Y L)) :
    FrameHom L (openFrame (geomReal Y X)) :=
  FrameHom.comp (realIso Y X).invHom {
    toFun a := {
      openAt n x := (ψ.app x).toFun a
      compat α x y := by
        have h := congrArg (fun f => (f.toFun a).1 y) (ψ.natural α x)
        exact Iff.of_eq h.symm }
    map_top := by
      apply coExt
      funext n x
      exact (ψ.app x).map_top
    map_inf a b := by
      apply coExt
      funext n x
      exact (ψ.app x).map_inf a b
    map_sSup S := by
      apply coExt
      funext n x
      apply Subtype.ext
      funext y
      apply propext
      refine Iff.trans ?_ (atSup _ n x y).symm
      have h := congrArg (fun U : (openFrame (Y.obj n)).Carrier => U.1 y) ((ψ.app x).map_sSup S)
      refine (Iff.of_eq h).trans ?_
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ => ⟨_, ⟨a, ha, rfl⟩, hy⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ => ⟨_, ⟨a, ha, rfl⟩, hy⟩⟩ }

def toS {Z : TopSpace} (f : ContMap (geomReal Y X) Z) : SSetHom X (singSSet Y Z) where
  app {n} x := ContMap.comp f (piece n x)
  natural α x := by
    apply cmExt
    funext y
    exact congrArg f.toFun (Quot.sound (RealRel.step (Y := Y) (X := X) α x y))

def fromS {Z : TopSpace} (g : SSetHom X (singSSet Y Z)) : ContMap (geomReal Y X) Z where
  toFun := Quot.lift (fun p : RealPt Y X => (g.app p.simplex).toFun p.pt) (by
    intro p q h
    cases h with | step α x y =>
    exact congrArg (fun f => f.toFun y) (g.natural α x))
  isOpen_preimage h n x := (g.app x).isOpen_preimage h

def yonedaHomeo (Y : CosimplicialTop) (k : Nat) :
    Homeo (geomReal Y (representableSSet k)) (Y.obj k) where
  toMap := fromS {
    app x := Y.map x
    natural α x := cmExt (funext (Y.map_comp x α)) }
  invMap := piece k (simplexId k)
  left_inv q := Quot.inductionOn q (by
    rintro ⟨n, x, y⟩
    exact (Quot.sound (RealRel.step (Y := Y) (X := representableSSet k) x (simplexId k) y)).symm)
  right_inv := Y.map_id k

def reverseOpenIso {X Z : TopSpace} (e : Homeo X Z) : FrameIso (openFrame X) (openFrame Z) where
  toHom := openFrameMap e.invMap
  invHom := openFrameMap e.toMap
  left_inv U := Subtype.ext (funext fun x => congrArg U.1 (e.left_inv x))
  right_inv U := Subtype.ext (funext fun z => congrArg U.1 (e.right_inv z))

def evalPoint (Z : TopSpace) (z : Z.Carrier) : FrameHom (openFrame Z) propFrame where
  toFun U := U.1 z
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup _ := propext ⟨fun ⟨U, hU, hz⟩ => ⟨U.1 z, ⟨U, hU, rfl⟩, hz⟩,
    fun ⟨_, ⟨U, hU, rfl⟩, hz⟩ => ⟨U, hU, hz⟩⟩

theorem soberComparison (T Z : TopSpace) (hZ : IsSober Z) :
    (∀ f g : ContMap T Z, openFrameMap f = openFrameMap g → f = g) ∧
    (∀ φ : FrameHom (openFrame Z) (openFrame T), ∃ f : ContMap T Z, openFrameMap f = φ) := by
  constructor
  · intro f g h
    apply cmExt
    funext t
    obtain ⟨z, _, hu⟩ := hZ (evalPoint Z (f.toFun t))
    exact (hu _ (fun _ => Iff.rfl)).trans (hu _ (fun U =>
      Iff.of_eq (congrArg (fun a => (a.toFun U).1 t) h))).symm
  · intro φ
    classical
    have hp (t : T.Carrier) := hZ (FrameHom.comp (evalPoint T t) φ)
    let f : T.Carrier → Z.Carrier := fun t => (hp t).choose
    have hf (U : (openFrame Z).Carrier) (t : T.Carrier) :
        (φ.toFun U).1 t ↔ U.1 (f t) := (hp t).choose_spec.1 U
    have he (U : (openFrame Z).Carrier) : (fun t => U.1 (f t)) = (φ.toFun U).1 :=
      funext fun t => propext (hf U t).symm
    refine ⟨⟨f, fun {U} h => (he ⟨U, h⟩).symm ▸ (φ.toFun ⟨U, h⟩).2⟩, ?_⟩
    exact fhExt (funext fun U => Subtype.ext (he U))

def middleOpen : (openFrame (alexandrovSimplex 1)).Carrier :=
  ⟨fun i => (1 : Fin 2) ≤ i, fun _ j hij hi => show (1 : Fin 2).val ≤ j.val from Nat.le_trans hi hij⟩

theorem sierpinski : IsSober (alexandrovSimplex 1) := by
  intro φ
  classical
  let Z := alexandrovSimplex 1
  let B := (openFrame Z).sSup (fun _ => False)
  let A := (openFrame Z).top
  have hb : ¬ φ.toFun B := by
    change ¬ φ.toFun ((openFrame Z).sSup (fun _ => False))
    rw [φ.map_sSup]
    rintro ⟨_, ⟨_, h, _⟩, _⟩
    exact h
  have ht : φ.toFun A := by
    change φ.toFun (openFrame Z).top
    rw [φ.map_top]
    trivial
  have hf : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have opens (U : (openFrame Z).Carrier) : U = A ∨ U = B ∨ U = middleOpen := by
    by_cases h0 : U.1 (0 : Fin 2)
    · left
      have h1 := U.2 (0 : Fin 2) (1 : Fin 2) (by decide) h0
      apply Subtype.ext
      funext i
      rcases hf i with rfl | rfl
      · exact propext ⟨fun _ => trivial, fun _ => h0⟩
      · exact propext ⟨fun _ => trivial, fun _ => h1⟩
    · by_cases h1 : U.1 (1 : Fin 2)
      · right; right
        apply Subtype.ext
        funext i
        rcases hf i with rfl | rfl
        · exact propext ⟨fun h => False.elim (h0 h), fun h => False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)⟩
        · exact propext ⟨fun _ => (by decide : (1 : Fin 2) ≤ 1), fun _ => h1⟩
      · right; left
        apply Subtype.ext
        funext i
        have nh : ¬ U.1 i := by rcases hf i with rfl | rfl <;> assumption
        exact propext ⟨fun h => False.elim (nh h), fun ⟨_, h, _⟩ => False.elim h⟩
  have point (i : Fin 2) (hi : φ.toFun middleOpen ↔ (middleOpen).1 i) :
      ∀ U, φ.toFun U ↔ U.1 i := by
    intro U
    rcases opens U with rfl | rfl | rfl
    · exact ⟨fun _ => trivial, fun _ => ht⟩
    · exact ⟨fun h => False.elim (hb h), fun ⟨_, h, _⟩ => False.elim h⟩
    · exact hi
  rcases Classical.em (show Prop from φ.toFun middleOpen) with h | h
  · refine ⟨(1 : Fin 2), point 1 ⟨fun _ => (by decide : (1 : Fin 2) ≤ 1), fun _ => h⟩, ?_⟩
    intro i hi
    rcases hf i with rfl | rfl
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) ((hi middleOpen).1 h))
    · rfl
  · refine ⟨(0 : Fin 2), point 0 ⟨fun hp => False.elim (h hp),
        fun hi => False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hi)⟩, ?_⟩
    intro i hi
    rcases hf i with rfl | rfl
    · rfl
    · exact False.elim (h ((hi middleOpen).2 (by decide : (1 : Fin 2) ≤ 1)))

theorem notSoberBool : ¬ IsSober indiscreteBool := by
  intro h
  obtain ⟨z, _, hu⟩ := h (evalPoint indiscreteBool false)
  have h0 := hu false (fun _ => Iff.rfl)
  have h1 := hu true (fun U => U.2)
  exact Bool.noConfusion (h0.trans h1.symm)

def constantBool (b : Bool) : ContMap (stdOrderCosimp.obj 0) indiscreteBool :=
  ⟨fun _ => b, by
    intro U _ i j _ h
    exact h⟩

end OMA.P_mo_142126

open OMA.P_mo_142126

theorem OMA.solution : type_of% @OMA.S_mo_142126.main := by
  refine ⟨fun Y X => ⟨realIso Y X⟩, ?_, ?_, ?_, fun Y Z h n => soberComparison (Y.obj n) Z h, ?_⟩
  · intro Y
    refine ⟨toN Y, fromN Y, ?_, ?_, ?_, ?_⟩
    · intro X L φ
      apply fhExt
      funext a
      exact (realIso Y X).left_inv (φ.toFun a)
    · intro X L ψ
      apply ssExt
      intro n x
      apply fhExt
      rfl
    · intros
      rfl
    · intros
      rfl
  · intro Y X Z
    refine ⟨toS, fromS, ?_, ?_⟩
    · intro f
      exact cmExt (funext fun q => Quot.inductionOn q (fun _ => rfl))
    · intro g
      apply ssExt
      intro n x
      exact cmExt rfl
  · intro Y k
    exact ⟨⟨yonedaHomeo Y k⟩, ⟨reverseOpenIso (yonedaHomeo Y k)⟩⟩
  · refine ⟨sierpinski, notSoberBool, constantBool false, constantBool true, ?_, ?_⟩
    · intro h
      exact Bool.noConfusion (congrArg (fun f => f.toFun (0 : Fin 1)) h)
    · apply fhExt
      funext U
      exact Subtype.ext (funext fun _ => propext U.2)
