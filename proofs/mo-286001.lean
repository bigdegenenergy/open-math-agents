import OMAStatements.S_mo_286001
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Quot

open OMA.S_mo_286001

namespace OMA.P_mo_286001

abbrev cg {G : Type} (A : AbGrpStruct G) : CommGroup G :=
  letI : Mul G := ⟨A.mul⟩
  letI : One G := ⟨A.one⟩
  letI : Inv G := ⟨A.inv⟩
  { Group.ofLeftAxioms A.mul_assoc A.one_mul A.inv_mul_cancel with mul_comm := A.mul_comm }

abbrev ab (G : Type) [CommGroup G] : AbGrpStruct G :=
  ⟨(· * ·), 1, Inv.inv, mul_assoc, one_mul, mul_comm, inv_mul_cancel⟩

def hom {G H : Type} {A : AbGrpStruct G} {B : AbGrpStruct H} (f : AbHom A B) :
    letI := cg A
    letI := cg B
    G →* H := by
  letI := cg A
  letI := cg B
  exact MonoidHom.mk' f.toFun f.map_mul

def delta {G : Type} [CommGroup G] (s : G →* G) : G →* G :=
  MonoidHom.mk' (fun x => s x / x) fun x y => by rw [map_mul, div_mul_div_comm]

section Quotients

variable {G : Type} [CommGroup G]

def qr (S : Subgroup G) : Setoid G where
  r x y := x / y ∈ S
  iseqv := ⟨fun x => by simp, fun {x y} h => by
    change x / y ∈ S at h
    simpa only [inv_div] using S.inv_mem h,
    fun {x y z} h k => by simpa only [div_mul_div_cancel] using S.mul_mem h k⟩

abbrev qm (S : Subgroup G) : Quot (qr S).r → Quot (qr S).r → Quot (qr S).r :=
  Quot.map₂ (· * ·)
    (fun a b c h => show a * b / (a * c) ∈ S by rw [← div_mul_div_comm, div_self', one_mul]; exact h)
    (fun a b c h => show a * c / (b * c) ∈ S by rw [← div_mul_div_comm, div_self', mul_one]; exact h)

def qg (S : Subgroup G) : AbGrpStruct (Quot (qr S).r) where
  mul := qm S
  one := Quot.mk _ 1
  inv := Quot.map Inv.inv fun x y h => show x⁻¹ / y⁻¹ ∈ S by
    simpa only [inv_div, inv_div_inv] using S.inv_mem h
  mul_assoc x y z := Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => congrArg (Quot.mk _) (mul_assoc a b c)
  one_mul x := Quot.inductionOn x fun a => congrArg (Quot.mk _) (one_mul a)
  mul_comm x y := Quot.inductionOn x fun a => Quot.inductionOn y fun b => congrArg (Quot.mk _) (mul_comm a b)
  inv_mul_cancel x := Quot.inductionOn x fun a => congrArg (Quot.mk _) (inv_mul_cancel a)

theorem qexact (S : Subgroup G) {x y : G}
    (h : Quot.mk (qr S).r x = Quot.mk (qr S).r y) : x / y ∈ S :=
  @Quotient.exact G (qr S) x y h

end Quotients

section Norm

variable {n : Nat} {G : Type} {A : AbGrpStruct G} (t : CyclicAct n A)

theorem itMul (k : Nat) (x y : G) :
    letI := cg A
    iterFun t.sigma.toFun k (x * y) = iterFun t.sigma.toFun k x * iterFun t.sigma.toFun k y := by
  letI := cg A
  induction k with
  | zero => rfl
  | succ k ih =>
    change t.sigma.toFun (iterFun t.sigma.toFun k (x * y)) = _
    rw [ih]
    exact t.sigma.map_mul _ _

def norm (k : Nat) : letI := cg A; G →* G :=
  letI := cg A
  MonoidHom.mk' (normMapAux t k) fun x y => by
    induction k with
    | zero => exact (one_mul (1 : G)).symm
    | succ k ih =>
      change normMapAux t k (x * y) * iterFun t.sigma.toFun k (x * y) = _
      simp only [normMapAux, ih, itMul]
      exact mul_mul_mul_comm _ _ _ _

theorem itShift (k : Nat) (x : G) :
    iterFun t.sigma.toFun k (t.sigma.toFun x) = t.sigma.toFun (iterFun t.sigma.toFun k x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg t.sigma.toFun ih

theorem telescope (k : Nat) (x : G) :
    letI := cg A
    normMapAux t k (delta (hom t.sigma) x) = iterFun t.sigma.toFun k x / x := by
  letI := cg A
  induction k with
  | zero => exact (div_self' x).symm
  | succ k ih =>
    let f : G →* G := MonoidHom.mk' (iterFun t.sigma.toFun k) (itMul t k)
    change normMapAux t k (delta (hom t.sigma) x) * f (t.sigma.toFun x / x) = _
    rw [ih, map_div]
    change iterFun t.sigma.toFun k x / x *
      (iterFun t.sigma.toFun k (t.sigma.toFun x) / iterFun t.sigma.toFun k x) = _
    rw [itShift, div_mul_div_cancel']
    rfl

theorem deltaCoc (x : G) : letI := cg A; IsCocycle t (delta (hom t.sigma) x) := by
  letI := cg A
  exact (telescope t n x).trans (by rw [t.sigma_pow_n]; exact div_self' x)

abbrev Z : letI := cg A; Subgroup G := letI := cg A; (norm t n).ker

abbrev B : letI := cg A; Subgroup (Z t) :=
  letI := cg A
  ((delta (hom t.sigma)).range.comap (Z t).subtype).copy
    {x | ∃ y, x.val = delta (hom t.sigma) y}
    (Set.ext fun _ => exists_congr fun _ => eq_comm)

def hgrp : AbGrpStruct (H1 t) := letI := cg A; qg (B t)

theorem hexact {x y : Cocycle t}
    (h : Quot.mk (H1Rel t) x = Quot.mk (H1Rel t) y) : H1Rel t x y :=
  letI := cg A; qexact (B t) (x := x) (y := y) h

end Norm

section Extension

variable {n : Nat} (E : UnramifiedCyclicExtData n)
local instance : CommGroup E.LCarrier := cg E.Lmul
local instance : CommGroup E.IkCarrier := cg E.Ik
local instance : CommGroup E.ILCarrier := cg E.IL

abbrev p := hom E.princL
abbrev e := hom E.extI
abbrev s := hom E.actL.sigma
abbrev d := delta (s E)
abbrev K : Subgroup E.IkCarrier :=
  ((((s E).eqLocus (MonoidHom.id _)).map (p E)).comap (e E)).copy
    {a | IsPrincipalK E a} (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm)

abbrev P : Subgroup E.ILCarrier :=
  (p E).range.copy {a | ∃ x, a = p E x} (Set.ext fun _ => exists_congr fun _ => eq_comm)

abbrev ua : CyclicAct n (ab ((p E).ker)) where
  sigma :=
    ⟨fun x => ⟨s E x, by
      change E.princL.toFun (E.actL.sigma.toFun x.val) = E.IL.one
      rw [E.princL_equiv]
      change hom E.actI.sigma (p E x.val) = 1
      rw [x.property]
      exact map_one (hom E.actI.sigma)⟩, fun x y => Subtype.ext (map_mul (s E) x.val y.val)⟩
  sigma_pow_n x := Subtype.ext (by
    have h (k : Nat) : (iterFun (fun y : (p E).ker => (⟨s E y, by
        change E.princL.toFun (E.actL.sigma.toFun y.val) = E.IL.one
        rw [E.princL_equiv]
        change hom E.actI.sigma (p E y.val) = 1
        rw [y.property]
        exact map_one (hom E.actI.sigma)⟩ : (p E).ker)) k x).val =
        iterFun E.actL.sigma.toFun k x.val := by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (s E) ih
    exact (h n).trans (E.actL.sigma_pow_n x.val))

theorem unitNorm (k : Nat) (u : UnitL E) :
    (normMapAux (ua E) k u).val = normMapAux E.actL k u.val := by
  have h (j : Nat) :
      (iterFun (ua E).sigma.toFun j u).val = iterFun E.actL.sigma.toFun j u.val := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (s E) ih
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg₂ E.Lmul.mul ih (h k)

theorem pd (x : E.LCarrier) : p E (d E x) =
    hom E.actI.sigma (p E x) / p E x := by
  change p E (s E x / x) = _
  rw [map_div]
  exact congrArg (fun z => z / p E x) (E.princL_equiv x)

theorem fixed (x : E.LCarrier) : d E x = 1 ↔ s E x = x := div_eq_one

def uc (x : E.LCarrier) (hx : p E (d E x) = 1) : Cocycle (ua E) :=
  ⟨⟨d E x, hx⟩, Subtype.ext ((unitNorm E n ⟨d E x, hx⟩).trans (deltaCoc E.actL x))⟩

abbrev ck (a : E.IkCarrier) : ClK E := Quot.mk _ a
abbrev ch (u : Cocycle (ua E)) : H1 (ua E) := Quot.mk _ u

theorem extUnit {a : E.IkCarrier} {x : E.LCarrier} (hx : e E a = p E x) :
    p E (d E x) = 1 := by
  rw [pd, ← hx]
  exact div_eq_one.mpr (E.extI_inv a)

theorem classes {a b : E.IkCarrier} {x y : E.LCarrier}
    (hx : e E a = p E x) (hy : e E b = p E y) :
    ck E a = ck E b ↔ ch E (uc E x (extUnit E hx)) = ch E (uc E y (extUnit E hy)) := by
  have hxy : e E (a / b) = p E (x / y) := by simp only [map_div, hx, hy]
  constructor
  · intro h
    have hk : IsPrincipalK E (a / b) := qexact (K E) (x := a) (y := b) h
    obtain ⟨z, hz, hz'⟩ := hk
    have hp : p E (x / y / z) = 1 := by rw [map_div, ← hxy]; exact div_eq_one.mpr hz'
    apply Quot.sound
    refine ⟨⟨x / y / z, hp⟩, Subtype.ext ?_⟩
    change d E x / d E y = d E (x / y / z)
    rw [map_div, map_div, (fixed E z).mpr hz, div_one]
  · intro h
    have hh := hexact (ua E) h
    obtain ⟨z, hz⟩ := hh
    have hd : d E x / d E y = d E z.val := congrArg Subtype.val hz
    apply Quot.sound
    refine ⟨x / y / z.val, (fixed E _).mp ?_, ?_⟩
    · rw [map_div, map_div, hd, div_self']
    · change e E (a / b) = p E (x / y / z.val)
      rw [map_div (p E)]
      change e E (a / b) = p E (x / y) / p E z.val
      rw [z.property, div_one, hxy]

theorem extension (h90 : SatisfiesHilbert90 E) :
    ∃ (g : AbGrpStruct (UnitL E)) (t : CyclicAct n g)
      (hg : AbGrpStruct (H1 t)) (m : ClK E → ClK E → ClK E)
      (f : ClK E → ClL E) (R : ClK E → H1 t → Prop),
        (∀ x y : UnitL E, (g.mul x y).1 = E.Lmul.mul x.1 y.1) ∧
        g.one.1 = E.Lmul.one ∧
        (∀ x : UnitL E, (g.inv x).1 = E.Lmul.inv x.1) ∧
        (∀ x : UnitL E, (t.sigma.toFun x).1 = E.actL.sigma.toFun x.1) ∧
        (∀ a : E.IkCarrier, f (Quot.mk (ClKRel E) a) = Quot.mk (ClLRel E) (E.extI.toFun a)) ∧
        (∀ a b : E.IkCarrier, m (ck E a) (ck E b) = ck E (E.Ik.mul a b)) ∧
        (∀ c, (∃ h, R c h) ↔ f c = Quot.mk (ClLRel E) E.IL.one) ∧
        (∀ c h₁ h₂, R c h₁ → R c h₂ → h₁ = h₂) ∧
        (∀ c₁ c₂ h, R c₁ h → R c₂ h → c₁ = c₂) ∧
        (∀ h, ∃ c, R c h) ∧
        (∀ c₁ c₂ h₁ h₂, R c₁ h₁ → R c₂ h₂ → R (m c₁ c₂) (hg.mul h₁ h₂)) ∧
        R (ck E E.Ik.one) hg.one ∧
        (∀ u, IsCocycle t u → ¬ IsCoboundary t u →
          ∃ a, ¬ IsPrincipalK E a ∧ Capitulates E a) := by
  let f : ClK E → ClL E := Quot.map (e E) fun a b h => by
    obtain ⟨z, _, hz⟩ := h
    exact ⟨z, (map_div (e E) a b).symm.trans hz⟩
  let R := fun c h => ∃ (a : E.IkCarrier) (x : E.LCarrier) (hx : e E a = p E x),
    ck E a = c ∧ ch E (uc E x (extUnit E hx)) = h
  refine ⟨ab ((p E).ker), ua E, hgrp (ua E), qm (K E), f, R,
    fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · rintro ⟨h, a, x, hx, rfl, _⟩
      apply Quot.sound
      exact ⟨x, (div_one (e E a)).trans hx⟩
    · induction c using Quot.inductionOn with
      | _ a =>
        intro ha
        have hp : e E a / 1 ∈ P E := qexact (P E) (x := e E a) (y := 1) ha
        obtain ⟨x, hx⟩ := hp
        have hx' : e E a = p E x := (div_one (e E a)).symm.trans hx
        exact ⟨_, a, x, hx', rfl, rfl⟩
  · rintro c h₁ h₂ ⟨a, x, hx, rfl, rfl⟩ ⟨b, y, hy, hab, rfl⟩
    exact (classes E hx hy).mp hab.symm
  · rintro c₁ c₂ h ⟨a, x, hx, rfl, rfl⟩ ⟨b, y, hy, rfl, hab⟩
    exact (classes E hx hy).mpr hab.symm
  · intro h
    induction h using Quot.inductionOn with
    | _ u =>
      have hu : IsCocycle E.actL u.val.val :=
        (unitNorm E n u.val).symm.trans (congrArg Subtype.val u.property)
      obtain ⟨x, hx⟩ := h90 _ hu
      change u.val.val = d E x at hx
      have hp : p E (d E x) = 1 := (congrArg (p E) hx).symm.trans u.val.property
      obtain ⟨a, ha⟩ := E.unramified (p E x) (div_eq_one.mp ((pd E x).symm.trans hp))
      exact ⟨_, a, x, ha, rfl, congrArg (ch E) (Subtype.ext (Subtype.ext hx.symm))⟩
  · rintro c₁ c₂ h₁ h₂ ⟨a, x, hx, rfl, rfl⟩ ⟨b, y, hy, rfl, rfl⟩
    have hxy : e E (a * b) = p E (x * y) := by simp only [map_mul, hx, hy]
    exact ⟨a * b, x * y, hxy, rfl,
      congrArg (ch E) (Subtype.ext (Subtype.ext (map_mul (d E) x y)))⟩
  · have h1 : e E 1 = p E 1 := by simp
    exact ⟨1, 1, h1, rfl, congrArg (ch E) (Subtype.ext (Subtype.ext (map_one (d E))))⟩
  · intro u hu hn
    have hu' : IsCocycle E.actL u.val := (unitNorm E n u).symm.trans (congrArg Subtype.val hu)
    obtain ⟨x, hx⟩ := h90 _ hu'
    change u.val = d E x at hx
    have hp : p E (d E x) = 1 := (congrArg (p E) hx).symm.trans u.property
    obtain ⟨a, ha⟩ := E.unramified (p E x) (div_eq_one.mp ((pd E x).symm.trans hp))
    refine ⟨a, ?_, x, ha⟩
    rintro ⟨z, hz, hz'⟩
    have hp' : p E (x / z) = 1 := by rw [map_div, ← ha]; exact div_eq_one.mpr hz'
    exact hn ⟨⟨x / z, hp'⟩, Subtype.ext (show u.val = d E (x / z) by
      rw [map_div, (fixed E z).mpr hz, div_one]; exact hx)⟩

end Extension

def intCoc (x : Int) : Cocycle intSignAct :=
  ⟨x, show (0 + x) + -x = 0 by omega⟩

theorem parity (x y : Cocycle intSignAct) : H1Rel intSignAct x y ↔ x.val % 2 = y.val % 2 := by
  change (∃ z : Int, x.val + -y.val = -z + -z) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    omega
  · intro h
    exact ⟨(y.val - x.val) / 2, by omega⟩

end OMA.P_mo_286001

open OMA.P_mo_286001

theorem OMA.solution : type_of% @OMA.S_mo_286001.main := by
  refine ⟨?_, extension, ?_⟩
  · intro n G A t
    letI := cg A
    exact ⟨(norm t n).map_mul, fun a ⟨x, hx⟩ => hx ▸ deltaCoc t x,
      hgrp t, (1 : Z t), rfl, rfl, fun x y => ⟨(show Z t from x) * (show Z t from y), rfl, rfl⟩⟩
  · let f : H1 intSignAct → Bool := Quot.lift (fun u => decide (u.val % 2 = 1))
      (fun x y h => by rw [(parity x y).mp h])
    let g : Bool → H1 intSignAct := fun b => Quot.mk _ (intCoc (if b then 1 else 0))
    have hfg (b : Bool) : f (g b) = b := by cases b <;> rfl
    refine ⟨f, g, ?_, hfg, fun h => Bool.noConfusion ((hfg false).symm.trans ((congrArg f h).trans (hfg true)))⟩
    intro h
    induction h using Quot.inductionOn with
    | _ x =>
      apply Quot.sound
      apply (parity _ _).mpr
      change (if decide (x.val % 2 = 1) then (1 : Int) else 0) % 2 = x.val % 2
      split <;> simp_all <;> omega
