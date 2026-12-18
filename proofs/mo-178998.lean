import OMAStatements.S_mo_178998
import Mathlib.Tactic.SplitIfs

open OMA.S_mo_178998

namespace OMA.P_mo_178998

def selectObj {C D : SmallCat} (F G : CatFunctor C D) (x : C.Obj) : Nat → D.Obj
  | 0 => F.obj x
  | _ + 1 => G.obj x

def selectEdge {C D : SmallCat} {F G : CatFunctor C D} (t : NatTrans F G)
    {x y : C.Obj} (f : C.Hom x y) :
    (i j : Nat) → i ≤ j → D.Hom (selectObj F G x i) (selectObj F G y j)
  | 0, 0, _ => F.map f
  | 0, _ + 1, _ => D.comp (G.map f) (t.app x)
  | _ + 1, 0, h => False.elim (by omega)
  | _ + 1, _ + 1, _ => G.map f

theorem selectEdge_id {C D : SmallCat} {F G : CatFunctor C D} (t : NatTrans F G)
    (x : C.Obj) (i : Nat) :
    selectEdge t (C.id x) i i (Nat.le_refl i) = D.id (selectObj F G x i) := by
  cases i <;> simp [selectEdge, selectObj, CatFunctor.map_id]

theorem selectEdge_comp {C D : SmallCat} {F G : CatFunctor C D} (t : NatTrans F G)
    {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z)
    (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k) :
    D.comp (selectEdge t g j k hjk) (selectEdge t f i j hij) =
      selectEdge t (C.comp g f) i k (Nat.le_trans hij hjk) := by
  cases i <;> cases j <;> cases k <;> try omega
  all_goals simp only [selectEdge, CatFunctor.map_comp]
  all_goals first
    | rfl
    | exact (D.assoc _ _ _).symm
    | exact (D.assoc (G.map g) (t.app y) (F.map f)).trans
        ((congrArg (fun a : D.Hom (F.obj x) (G.obj y) => D.comp (G.map g) a)
          (t.naturality f).symm).trans (D.assoc (G.map g) (G.map f) (t.app x)).symm)

def homotopy {C D : SmallCat} {F G : CatFunctor C D} (t : NatTrans F G) :
    SimpHomotopy (nerveMap F) (nerveMap G) where
  hom :=
    { app := fun (s, b) =>
        { vert := fun i => selectObj F G (s.vert i) (b.fn i).val
          edge := fun i j hij => selectEdge t (s.edge i j hij) _ _ (b.monotone i j hij)
          edge_id := fun i => by
            rw [s.edge_id]
            exact selectEdge_id t _ _
          edge_comp := fun i j k hij hjk => by
            rw [← s.edge_comp i j k hij hjk]
            exact selectEdge_comp t _ _ _ _ _ _ _ }
      natural := fun _ _ => rfl }
  at_zero := fun _ => rfl
  at_one := fun _ => rfl

def pt : SimpMap Delta0 (nerve TerminalCat) where
  app := fun _ => ⟨fun _ => PUnit.unit, fun _ _ _ => PUnit.unit, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  natural := fun _ _ => rfl

def contract {C : SmallCat} (a : CatFunctor TerminalCat C) (b : CatFunctor C TerminalCat)
    (t : NatTrans (a.comp b) (CatFunctor.id C)) : IsSimpContractible (nerve C) :=
  ⟨{ toFun := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
     invFun := (nerveMap a).comp pt
     left_inv := homotopy t
     right_inv := ⟨⟨fun _ => PUnit.unit, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩ }⟩

def splitN (C D : SmallCat) : SimpMap (nerve (ProdCat C D)) (SimpProd (nerve C) (nerve D)) where
  app := fun s =>
    (⟨fun i => (s.vert i).1, fun i j h => (s.edge i j h).1,
      fun i => congrArg Prod.fst (s.edge_id i), fun i j k h l => congrArg Prod.fst (s.edge_comp i j k h l)⟩,
     ⟨fun i => (s.vert i).2, fun i j h => (s.edge i j h).2,
      fun i => congrArg Prod.snd (s.edge_id i), fun i j k h l => congrArg Prod.snd (s.edge_comp i j k h l)⟩)
  natural := fun _ _ => rfl

def joinN (C D : SmallCat) : SimpMap (SimpProd (nerve C) (nerve D)) (nerve (ProdCat C D)) where
  app := fun (s, t) => ⟨fun i => (s.vert i, t.vert i), fun i j h => (s.edge i j h, t.edge i j h),
    fun i => by simp [ProdCat, s.edge_id, t.edge_id],
    fun i j k h l => by simp [ProdCat, s.edge_comp i j k h l, t.edge_comp i j k h l]⟩
  natural := fun _ _ => rfl

def productEquiv {A C D : SmallCat} (e : CatEquiv A (ProdCat C D)) :
    SimpHomotopyEquiv (nerve A) (SimpProd (nerve C) (nerve D)) where
  toFun := (splitN C D).comp (nerveMap e.toFun)
  invFun := (nerveMap e.invFun).comp (joinN C D)
  left_inv := homotopy e.unitIso.inv
  right_inv :=
    { hom :=
        { app := fun (s, b) => (splitN C D).app ((homotopy e.counitIso.hom).hom.app ((joinN C D).app s, b))
          natural := fun u (s, b) => by
            change (splitN C D).app ((homotopy e.counitIso.hom).hom.app
              ((joinN C D).app ((SimpProd (nerve C) (nerve D)).map u s), Delta1.map u b)) = _
            rw [(joinN C D).natural]
            exact (congrArg (splitN C D).app ((homotopy e.counitIso.hom).hom.natural u
              ((joinN C D).app s, b))).trans ((splitN C D).natural u _) }
      at_zero := fun s => congrArg (splitN C D).app ((homotopy e.counitIso.hom).at_zero ((joinN C D).app s))
      at_one := fun s => congrArg (splitN C D).app ((homotopy e.counitIso.hom).at_one ((joinN C D).app s)) }

def Nodes (k : Nat) := {x : Nat // k ≤ x ∧ x ≤ 2}
def cap {k : Nat} (x y : Nodes k) : Nat := if x.val = 1 ∧ y.val = 2 then 1 else 0
def Cells {k : Nat} (x y : Nodes k) := {a : Nat // x.val ≤ y.val ∧ a ≤ cap x y}

def cellCat {k : Nat} (x y : Nodes k) : SmallCat where
  Obj := Cells x y
  Hom := fun a b => PLift (a.val ≤ b.val)
  id := fun _ => ⟨Nat.le_refl _⟩
  comp := fun g f => ⟨Nat.le_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def model (k : Nat) : Strict2Cat where
  Obj := Nodes k
  Hom := cellCat
  id1 := fun x => ⟨0, Nat.le_refl _, Nat.zero_le _⟩
  hcompObj := fun g f => ⟨min (g.val + f.val) _, Nat.le_trans f.property.1 g.property.1, Nat.min_le_right ..⟩
  hcompMap := fun β α => ⟨by
    have h := Nat.add_le_add β.down α.down
    change min _ _ ≤ min _ _
    omega⟩
  hcomp_id := fun _ _ => rfl
  hcomp_comp := fun _ _ _ _ => rfl
  id1_hcompObj := fun f => Subtype.ext (by simpa using Nat.min_eq_left f.property.2)
  hcompObj_id1 := fun f => Subtype.ext (by simpa using Nat.min_eq_left f.property.2)
  hcompObj_assoc := fun {w x y z} h g f => Subtype.ext (by
    change min (min (h.val + g.val) (cap x z) + f.val) (cap w z) =
      min (h.val + min (g.val + f.val) (cap w y)) (cap w z)
    have hh := h.property
    have hg := g.property
    have hf := f.property
    change w.val ≤ x.val ∧ _ at hf
    change x.val ≤ y.val ∧ _ at hg
    change y.val ≤ z.val ∧ _ at hh
    by_cases hwz : w.val = 1 ∧ z.val = 2
    · have hx : x.val = 1 ∨ x.val = 2 := by omega
      have hy : y.val = 1 ∨ y.val = 2 := by omega
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        simp [cap, hwz.1, hwz.2, hx, hy] at * <;> omega
    · simp [cap, hwz])

def a (k : Nat) (h : k ≤ 1) : Nodes k := ⟨1, h, by decide⟩
def b (k : Nat) (h : k ≤ 1) : Nodes k := ⟨2, by omega, by decide⟩
def low (k : Nat) (h : k ≤ 1) : (model k).Hom (a k h) (b k h) |>.Obj :=
  ⟨0, by change 1 ≤ 2; decide, Nat.zero_le _⟩
def high (k : Nat) (h : k ≤ 1) : (model k).Hom (a k h) (b k h) |>.Obj :=
  ⟨1, by change 1 ≤ 2; decide, by change 1 ≤ 1; decide⟩

theorem bad {k : Nat} (h : k ≤ 1) : ¬ IsTwoOneCat (model k) := by
  intro H
  obtain ⟨i⟩ := H (f := low k h) (g := high k h) ⟨by change 0 ≤ 1; decide⟩
  exact (by decide : ¬ 1 ≤ 0) i.inv.down

theorem second : ∃ C : Strict2Cat, ¬ IsTwoOneCat C ∧
    (∃ I, IsInftyInitial C I) ∧ (∀ I, ¬ IsBicatInitial C I) := by
  refine ⟨model 1, bad (k := 1) (by decide), ⟨a 1 (by decide), ?_⟩, ?_⟩
  · intro X
    let s : Cells (a 1 (by decide)) X := ⟨0, X.property.1, Nat.zero_le _⟩
    exact contract ⟨fun _ => s, fun _ => ⟨Nat.le_refl _⟩, fun _ => rfl, fun _ _ => rfl⟩
      ⟨fun _ => PUnit.unit, fun _ => PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
      ⟨fun _ => ⟨Nat.zero_le _⟩, fun _ => rfl⟩
  · intro I H
    obtain ⟨e⟩ := H (a 1 (by decide))
    have hI : I = a 1 (by decide) := Subtype.ext (Nat.le_antisymm (e.invFun.obj PUnit.unit).property.1 I.property.1)
    subst I
    obtain ⟨e⟩ := H (b 1 (by decide))
    have u := (e.unitIso.hom.app (high 1 (by decide))).down
    have v := (e.unitIso.inv.app (low 1 (by decide))).down
    change 1 ≤ (e.invFun.obj PUnit.unit).val at u
    change (e.invFun.obj PUnit.unit).val ≤ 0 at v
    omega

def cellSubsingleton {k : Nat} {x y : Nodes k} (u v : Cells x y) :
    Subsingleton ((cellCat x y).Hom u v) :=
  ⟨fun p q => by cases p; cases q; rfl⟩

def thinEquiv {C D : SmallCat} [∀ x y, Subsingleton (C.Hom x y)]
    [∀ x y, Subsingleton (D.Hom x y)] (f : C.Obj → D.Obj) (g : D.Obj → C.Obj)
    (c : ∀ x y, C.Hom x y) (d : ∀ x y, D.Hom x y) : CatEquiv C D where
  toFun := ⟨f, fun _ => d _ _, fun _ => Subsingleton.elim .., fun _ _ => Subsingleton.elim ..⟩
  invFun := ⟨g, fun _ => c _ _, fun _ => Subsingleton.elim .., fun _ _ => Subsingleton.elim ..⟩
  unitIso := ⟨⟨fun _ => c _ _, fun _ => Subsingleton.elim ..⟩,
    ⟨fun _ => c _ _, fun _ => Subsingleton.elim ..⟩, fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩
  counitIso := ⟨⟨fun _ => d _ _, fun _ => Subsingleton.elim ..⟩,
    ⟨fun _ => d _ _, fun _ => Subsingleton.elim ..⟩, fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩

def E : Nodes 0 := ⟨0, by decide, by decide⟩
def F := low 0 (by decide)
def G := high 0 (by decide)
abbrev A := a 0 (by decide)
abbrev B := b 0 (by decide)

def cone {X : Nodes 0} (h : X.val = 0) : PseudoEqObj (model 0) X F G :=
  ⟨⟨0, by change X.val ≤ 1; omega, Nat.zero_le _⟩,
    ⟨⟨by change min (0 + 0) (cap X B) ≤ min (1 + 0) (cap X B); omega⟩,
     ⟨by change min (1 + 0) (cap X B) ≤ min (0 + 0) (cap X B); simp [cap, h]⟩, rfl, rfl⟩⟩

theorem cone_zero {X : Nodes 0} (p : PseudoEqObj (model 0) X F G) : X.val = 0 := by
  have h := p.mor.property.1
  have hi := p.iso.inv.down
  change min (1 + p.mor.val) (cap X B) ≤ min (0 + p.mor.val) (cap X B) at hi
  have hm := p.mor.property.2
  change p.mor.val ≤ cap X A at hm
  simp [cap, A, a] at hm
  change X.val ≤ 1 at h
  by_cases hx : X.val = 1
  · simp [cap, hx, hm, B, b] at hi
  · omega

theorem pseudo : IsBicatPseudoEqualizer (model 0) F G E := by
  intro X
  letI : ∀ p q, Subsingleton ((PseudoEqCat (model 0) X F G).Hom p q) :=
    fun p q => ⟨fun u v => by
      cases u with
      | mk u hu =>
        cases v with
        | mk v hv =>
          have h : u = v := (cellSubsingleton p.mor q.mor).elim u v
          cases h
          rfl⟩
  refine ⟨@thinEquiv (cellCat X E) (PseudoEqCat (model 0) X F G)
    cellSubsingleton inferInstance
    (fun u => cone (Nat.eq_zero_of_le_zero u.property.1))
    (fun p => ⟨0, Nat.le_of_eq (cone_zero p), Nat.zero_le _⟩) ?_ ?_⟩
  · intro u v
    have hu := u.property.2
    change u.val ≤ cap X E at hu
    simp [cap, E] at hu
    exact ⟨by change u.val ≤ v.val; omega⟩
  · intro p q
    refine ⟨⟨?_⟩, rfl⟩
    have hp := p.mor.property.2
    change p.mor.val ≤ cap X A at hp
    simp [cap, A, a] at hp
    change p.mor.val ≤ q.mor.val
    omega

theorem noEq : ¬ IsInftyEqualizer (model 0) F G E := by
  intro H
  obtain ⟨e⟩ := H A
  let s : (nerve (cellCat A A)).obj 0 :=
    ⟨fun _ => (model 0).id1 A, fun _ _ _ => ⟨Nat.le_refl _⟩, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  let p : HoEqSimplex (nerveMap (postcompFunctor (model 0) A F))
      (nerveMap (postcompFunctor (model 0) A G)) 0 :=
    ⟨s, fun _ β => ⟨fun i => ⟨(β.fn i).val, by decide, by
      have h := (β.fn i).isLt
      change (β.fn i).val ≤ 1
      omega⟩, fun i j h => ⟨β.monotone i j h⟩, fun _ => rfl, fun _ _ _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact (by decide : ¬ 1 ≤ 0) ((e.invFun.app p).vert 0).property.1

end OMA.P_mo_178998

open OMA.P_mo_178998

theorem OMA.solution : type_of% @OMA.S_mo_178998.main := by
  refine ⟨?_, ?_, second, ⟨model 0, A, B, E, F, G, bad (by decide), pseudo, noEq⟩⟩
  · intro C I h X
    obtain ⟨e⟩ := h X
    exact contract e.invFun e.toFun e.unitIso.inv
  · intro C A B P π₁ π₂ h X
    obtain ⟨e, _⟩ := h X
    exact ⟨productEquiv e⟩
