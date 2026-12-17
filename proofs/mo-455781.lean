import OMAStatements.S_mo_455781
import Mathlib.Tactic

open OMA.S_mo_455781

namespace OMA.P_mo_455781

theorem qlin_ext {V W : QVec} {a b : QLinMap V W} (h : a.toFun = b.toFun) : a = b := by
  cases a; cases b; cases h; rfl

theorem v_add_right_cancel (V : QVec) {a b c : V.Carrier} (h : V.add a c = V.add b c) : a = b := by
  have h2 := congrArg (fun t => V.add t (V.neg c)) h
  simp only [V.add_assoc, V.add_neg] at h2
  rw [V.add_comm a V.zero, V.add_comm b V.zero, V.zero_add, V.zero_add] at h2
  exact h2

theorem v_smul_zero (V : QVec) (c : Rat) : V.smul c V.zero = V.zero := by
  apply v_add_right_cancel V (c := V.smul c V.zero)
  rw [← V.smul_add, V.zero_add, V.zero_add]

theorem v_zero_smul (V : QVec) (x : V.Carrier) : V.smul 0 x = V.zero := by
  apply v_add_right_cancel V (c := V.smul 0 x)
  rw [← V.add_smul, V.zero_add, Rat.zero_add]

theorem lin_map_zero {V W : QVec} (g : QLinMap V W) : g.toFun V.zero = W.zero := by
  apply v_add_right_cancel W (c := g.toFun V.zero)
  rw [← g.map_add, V.zero_add, W.zero_add]

theorem v_smul_eq_self (V : QVec) (c : Rat) (v : V.Carrier) (h : V.smul c v = v)
    (hv : v ≠ V.zero) : c = 1 := by
  by_contra hc
  have hd : c - 1 ≠ 0 := fun h' => hc (by linarith)
  have h1 : V.add (V.smul (c - 1) v) v = V.add V.zero v := by
    rw [V.zero_add]
    conv_lhs => rhs; rw [← V.one_smul v]
    rw [← V.add_smul, sub_add_cancel, h]
  have h2 := v_add_right_cancel V h1
  apply hv
  rw [← V.one_smul v, ← inv_mul_cancel₀ hd, V.mul_smul, h2, v_smul_zero]


theorem fun_ext_rat {C : QLinearCat} (F G : QLinearFunctor catRat C) (h : F.obj () = G.obj ()) :
    F = G := by
  rcases F with ⟨o1, m1, i1, c1, a1, s1⟩
  rcases G with ⟨o2, m2, i2, c2, a2, s2⟩
  have ho : o1 = o2 := funext (fun u => by cases u; exact h)
  subst ho
  have hm : @m1 = @m2 := by
    funext X Y f
    show m1 (X := ()) (Y := ()) f = m2 (X := ()) (Y := ()) f
    have e1 : f = (catRat.Hom () ()).smul f (catRat.id ()) := (Rat.mul_one f).symm
    calc m1 (X := ()) (Y := ()) f = m1 ((catRat.Hom () ()).smul f (catRat.id ())) := congrArg _ e1
      _ = (C.Hom (o1 ()) (o1 ())).smul f (m1 (catRat.id ())) := s1 f _
      _ = (C.Hom (o1 ()) (o1 ())).smul f (m2 (catRat.id ())) := congrArg _ ((i1 ()).trans (i2 ()).symm)
      _ = m2 ((catRat.Hom () ()).smul f (catRat.id ())) := (s2 f _).symm
      _ = m2 (X := ()) (Y := ()) f := congrArg _ e1.symm
  subst hm
  rfl


theorem poly_ext (p q : PolyQ) (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q
  congr
  funext k
  exact h k

def divX (p : PolyQ) : PolyQ where
  coeff := fun k => p.coeff (k + 1)
  supportBound := by
    rcases p.supportBound with ⟨N, hN⟩
    exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩

theorem poly_decomp (p : PolyQ) :
    p = qVecPoly.add (qVecPoly.smul p.evalZero (PolyQ.const 1)) (PolyQ.mulX (divX p)) := by
  apply poly_ext
  intro k
  cases k with
  | zero =>
    show p.coeff 0 = p.coeff 0 * (if (0:Nat) = 0 then 1 else 0) + 0
    simp
  | succ m =>
    show p.coeff (m+1) = p.coeff 0 * (if m + 1 = 0 then 1 else 0) + p.coeff (m + 1)
    simp

theorem mulX_divX (r : PolyQ) (h0 : r.coeff 0 = 0) : PolyQ.mulX (divX r) = r := by
  apply poly_ext
  intro k
  cases k with
  | zero => exact h0.symm
  | succ m => rfl

theorem pmh_ext {M : ModPoly} {f g : PolyModHom M} (h : f.lin.toFun = g.lin.toFun) : f = g := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  have : f = g := qlin_ext h
  subst this
  rfl

theorem pmh_decomp (V : QVec) (f : PolyModHom (resMod V)) (p : PolyQ) :
    f.lin.toFun p = V.smul p.evalZero (f.lin.toFun (PolyQ.const 1)) := by
  have e3 : V.add (V.smul p.evalZero (f.lin.toFun (PolyQ.const 1))) V.zero =
      V.smul p.evalZero (f.lin.toFun (PolyQ.const 1)) := by rw [V.add_comm, V.zero_add]
  exact (congrArg f.lin.toFun (poly_decomp p)).trans ((f.lin.map_add _ _).trans
    ((congrArg₂ V.add (f.lin.map_smul _ _) (f.comm_X _)).trans e3))

theorem pmh_sub (V : QVec) (hV : ∀ a b : V.Carrier, a = b) (f g : PolyModHom (resMod V)) :
    f = g := pmh_ext (funext fun _ => hV _ _)

theorem U_sub (m : Int) (hm : m ≠ 0) : ∀ a b : (unitCochain.obj m).Carrier, a = b := by
  show ∀ a b : (if m = 0 then qVecRat else qVecZero).Carrier, a = b
  rw [if_neg hm]
  intro a b
  rfl

theorem K_sub (m : Int) (hm : ¬ (m = -1 ∨ m = 0)) : ∀ a b : (koszulBase.obj m).Carrier, a = b := by
  show ∀ a b : (if m = -1 ∨ m = 0 then qVecPoly else qVecZero).Carrier, a = b
  rw [if_neg hm]
  intro a b
  rfl

theorem cohom_all_eq (X : CochainQ) (n : Int) (h : ∀ a b : Cocycle X n, a.1 = b.1) :
    ∀ x y : Cohom X n, x = y := by
  intro x y
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
  exact congrArg _ (Subtype.ext (h a b))

theorem cohom_sub (X : CochainQ) (n : Int) (h : ∀ a b : (X.obj n).Carrier, a = b) :
    ∀ x y : Cohom X n, x = y := cohom_all_eq X n (fun a b => h _ _)

theorem bij_of_sub {A B : Type} (f : A → B) (hA : ∀ x y : A, x = y) (hB : ∀ x y : B, x = y)
    (a : A) : IsBijective f :=
  ⟨fun x y _ => hA x y, fun y => ⟨a, hB _ _⟩⟩


theorem part1 : ∀ (C : QLinearCat)
        (F0 : QLinearFunctor (spanDiagram .i0) C)
        (F1 : QLinearFunctor (spanDiagram .i1) C)
        (F2 : QLinearFunctor (spanDiagram .i2) C),
        F1.comp (spanTransition .i0 .i1 trivial) = F0 →
        F2.comp (spanTransition .i0 .i2 trivial) = F0 →
        ∃ H : QLinearFunctor catRat C,
          H.comp (QLinearFunctor.id catRat) = F1 ∧
          H.comp (QLinearFunctor.id catRat) = F2 ∧
          H.comp evalZeroFunctor = F0 ∧
          ∀ H' : QLinearFunctor catRat C,
            H'.comp (QLinearFunctor.id catRat) = F1 → H' = H := by
  intro C F0 F1 F2 h1 h2
  have e1 : F1.obj () = F0.obj () := congrArg (fun F => F.obj ()) h1
  have e2 : F2.obj () = F0.obj () := congrArg (fun F => F.obj ()) h2
  exact ⟨F1, rfl, fun_ext_rat F1 F2 (e1.trans e2.symm), h1, fun H' hH' => hH'⟩

theorem part2 : (∀ (V W : QVec), IsBijective (@modLimitDiagHom V W)) ∧
      (∀ X : ModLimitObj,
        ∃ (V : QVec) (α : ModLimitHom (modLimitDiagObj V) X)
          (β : ModLimitHom X (modLimitDiagObj V)),
          (∀ x, β.f1.toFun (α.f1.toFun x) = x) ∧
          (∀ x, β.f2.toFun (α.f2.toFun x) = x) ∧
          (∀ y, α.f1.toFun (β.f1.toFun y) = y) ∧
          (∀ y, α.f2.toFun (β.f2.toFun y) = y)) := by
  refine ⟨fun V W => ⟨fun f g h => congrArg ModLimitHom.f1 h, fun y => ?_⟩, fun X => ?_⟩
  · refine ⟨y.f1, ?_⟩
    rcases y with ⟨f1, f2, comm⟩
    have : f1 = f2 := qlin_ext (funext comm)
    subst this
    rfl
  · exact ⟨X.M1, ⟨QLinMap.id _, X.iso.toMap, fun _ => rfl⟩,
      ⟨QLinMap.id _, X.iso.invMap, fun x => (X.iso.left_inv x).symm⟩,
      fun _ => rfl, X.iso.left_inv, fun _ => rfl, X.iso.right_inv⟩


def rv (a : (unitCochain.obj 0).Carrier) : Rat := a

def lU : Cohom unitCochain 0 → Rat :=
  Quot.lift (fun a => rv a.1) (by
    intro x y ⟨w, hw⟩
    have h : (0 : Rat) = rv x.1 + -(rv y.1) := hw
    show rv x.1 = rv y.1
    linarith)

theorem koszul_qiso : IsQiso koszulAug := by
  intro n
  by_cases hm1 : n = -1
  · subst hm1
    apply bij_of_sub _ _ (cohom_sub _ _ (U_sub (-1) (by decide))) (cohomQVec _ _).zero
    apply cohom_all_eq
    intro a b
    have ha : PolyQ.mulX a.1 = PolyQ.zero := a.2
    have hb : PolyQ.mulX b.1 = PolyQ.zero := b.2
    have key : ∀ p : PolyQ, PolyQ.mulX p = PolyQ.zero → p = PolyQ.zero := by
      intro p hp
      apply poly_ext
      intro k
      exact congrArg (fun q => q.coeff (k + 1)) hp
    exact (key _ ha).trans (key _ hb).symm
  by_cases h0 : n = 0
  · subst h0
    constructor
    · intro x₁ x₂
      refine Quot.inductionOn x₁ (fun a => Quot.inductionOn x₂ (fun b => ?_))
      intro h
      have h' := congrArg lU h
      have hab : PolyQ.evalZero a.1 = PolyQ.evalZero b.1 := h'
      apply Quot.sound
      refine ⟨divX (PolyQ.add a.1 (PolyQ.neg b.1)), ?_⟩
      show PolyQ.mulX (divX (PolyQ.add a.1 (PolyQ.neg b.1))) = PolyQ.add a.1 (PolyQ.neg b.1)
      apply mulX_divX
      show PolyQ.evalZero a.1 + -(PolyQ.evalZero b.1) = 0
      rw [hab]
      exact Rat.add_neg_cancel _
    · intro y
      refine Quot.inductionOn y (fun r => ?_)
      refine ⟨Quot.mk _ ⟨PolyQ.const r.1, rfl⟩, ?_⟩
      exact congrArg _ (Subtype.ext rfl)
  · have hK : ¬ (n = -1 ∨ n = 0) := by omega
    exact bij_of_sub _ (cohom_sub _ _ (K_sub n hK)) (cohom_sub _ _ (U_sub n h0)) (cohomQVec _ _).zero

def pmhRat (q : Rat) : PolyModHom (resMod qVecRat) where
  lin :=
    { toFun := fun p => q * p.evalZero
      map_add := fun p r => Rat.mul_add q p.evalZero r.evalZero
      map_smul := fun c p => by
        show q * (c * p.evalZero) = c * (q * p.evalZero)
        ring }
  comm_X := fun p => by
    show q * 0 = 0
    exact Rat.mul_zero q

def lR0 : Cohom rHomPolyQ 0 → Rat :=
  Quot.lift (fun a => rv (a.1.1.lin.toFun (PolyQ.const 1))) (by
    intro x y ⟨w, hw⟩
    have h := congrArg (fun z => rv (z.1.lin.toFun (PolyQ.const 1))) hw
    have h' : (0 : Rat) = rv (x.1.1.lin.toFun (PolyQ.const 1)) +
        -(rv (y.1.1.lin.toFun (PolyQ.const 1))) := h
    show rv (x.1.1.lin.toFun (PolyQ.const 1)) = rv (y.1.1.lin.toFun (PolyQ.const 1))
    linarith)

def lR1 : Cohom rHomPolyQ 1 → Rat :=
  Quot.lift (fun a => rv (a.1.2.lin.toFun (PolyQ.const 1))) (by
    intro x y ⟨w, hw⟩
    have h := congrArg (fun z => rv (z.2.lin.toFun (PolyQ.const 1))) hw
    have h' : (0 : Rat) = rv (x.1.2.lin.toFun (PolyQ.const 1)) +
        -(rv (y.1.2.lin.toFun (PolyQ.const 1))) := h
    show rv (x.1.2.lin.toFun (PolyQ.const 1)) = rv (y.1.2.lin.toFun (PolyQ.const 1))
    linarith)

def isoR0 : QLinIso (cohomQVec rHomPolyQ 0) qVecRat where
  toMap :=
    { toFun := lR0
      map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => rfl))
      map_smul := fun c x => Quot.inductionOn x (fun a => rfl) }
  invMap :=
    { toFun := fun q => Quot.mk _ ⟨(pmhRat q, (qVecPolyModHom _).zero), rfl⟩
      map_add := fun q1 q2 => congrArg _ (Subtype.ext (Prod.ext
        (pmh_ext (funext fun p => Rat.add_mul q1 q2 _))
        (pmh_sub _ (U_sub (0 - 1) (by decide)) _ _)))
      map_smul := fun c q => congrArg _ (Subtype.ext (Prod.ext
        (pmh_ext (funext fun p => Rat.mul_assoc c q _))
        (pmh_sub _ (U_sub (0 - 1) (by decide)) _ _))) }
  left_inv := fun x => Quot.inductionOn x (fun a => congrArg _ (Subtype.ext (Prod.ext
        (pmh_ext (funext fun p => by
          have hd : rv (a.1.1.lin.toFun p) = PolyQ.evalZero p * rv (a.1.1.lin.toFun (PolyQ.const 1)) :=
            pmh_decomp _ a.1.1 p
          show rv (a.1.1.lin.toFun (PolyQ.const 1)) * PolyQ.evalZero p = rv (a.1.1.lin.toFun p)
          rw [hd]; ring))
        (pmh_sub _ (U_sub (0 - 1) (by decide)) _ _))))
  right_inv := fun q => Rat.mul_one q

def isoR1 : QLinIso (cohomQVec rHomPolyQ 1) qVecRat where
  toMap :=
    { toFun := lR1
      map_add := fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => rfl))
      map_smul := fun c x => Quot.inductionOn x (fun a => rfl) }
  invMap :=
    { toFun := fun q => Quot.mk _ ⟨((qVecPolyModHom _).zero, pmhRat q), rfl⟩
      map_add := fun q1 q2 => congrArg _ (Subtype.ext (Prod.ext
        (pmh_sub _ (U_sub 1 (by decide)) _ _)
        (pmh_ext (funext fun p => Rat.add_mul q1 q2 _))))
      map_smul := fun c q => congrArg _ (Subtype.ext (Prod.ext
        (pmh_sub _ (U_sub 1 (by decide)) _ _)
        (pmh_ext (funext fun p => Rat.mul_assoc c q _)))) }
  left_inv := fun x => Quot.inductionOn x (fun a => congrArg _ (Subtype.ext (Prod.ext
        (pmh_sub _ (U_sub 1 (by decide)) _ _)
        (pmh_ext (funext fun p => by
          have hd : rv (a.1.2.lin.toFun p) = PolyQ.evalZero p * rv (a.1.2.lin.toFun (PolyQ.const 1)) :=
            pmh_decomp _ a.1.2 p
          show rv (a.1.2.lin.toFun (PolyQ.const 1)) * PolyQ.evalZero p = rv (a.1.2.lin.toFun p)
          rw [hd]; ring)))))
  right_inv := fun q => Rat.mul_one q

theorem rhom_vanish (n : Int) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    ∀ x : Cohom rHomPolyQ n, x = (cohomQVec rHomPolyQ n).zero := fun x =>
  cohom_sub _ _ (fun a b => Prod.ext (pmh_sub _ (U_sub n h0) _ _)
    (pmh_sub _ (U_sub (n - 1) (by omega)) _ _)) _ _

theorem part3 : IsQiso koszulAug ∧
      Nonempty (QLinIso (cohomQVec rHomPolyQ 0) qVecRat) ∧
      Nonempty (QLinIso (cohomQVec rHomPolyQ 1) qVecRat) ∧
      (∀ n : Int, n ≠ 0 → n ≠ 1 → ∀ x : Cohom rHomPolyQ n, x = (cohomQVec rHomPolyQ n).zero) :=
  ⟨koszul_qiso, ⟨isoR0⟩, ⟨isoR1⟩, rhom_vanish⟩

def lH0 : Cohom holimRHom 0 → Rat :=
  Quot.lift (fun a => rv a.1.1.1) (by
    intro x y ⟨w, hw⟩
    have h := congrArg (fun z => rv z.1.1) hw
    have h' : (0 : Rat) = rv x.1.1.1 + -(rv y.1.1.1) := h
    show rv x.1.1.1 = rv y.1.1.1
    linarith)

def lH2 : Cohom holimRHom 2 → Rat :=
  Quot.lift (fun a => rv (a.1.2.2.lin.toFun (PolyQ.const 1))) (by
    intro x y ⟨w, hw⟩
    have h := congrArg (fun z => rv (z.2.2.lin.toFun (PolyQ.const 1))) hw
    have h' : (0 : Rat) + -0 = rv (x.1.2.2.lin.toFun (PolyQ.const 1)) +
        -(rv (y.1.2.2.lin.toFun (PolyQ.const 1))) := h
    show rv (x.1.2.2.lin.toFun (PolyQ.const 1)) = rv (y.1.2.2.lin.toFun (PolyQ.const 1))
    linarith)

theorem holim_cocycle0 (a : Cocycle holimRHom 0) : rv a.1.1.1 = rv a.1.1.2 := by
  have h := congrArg (fun z => rv (z.2.1.lin.toFun (PolyQ.const 1))) a.2
  have h' : (rv a.1.1.1 - rv a.1.1.2) * 1 + -0 = (0 : Rat) := h
  linarith

theorem holim_H1 : ∀ x : Cohom holimRHom 1, x = (cohomQVec holimRHom 1).zero := by
  intro x
  refine Quot.inductionOn x (fun a => ?_)
  apply Quot.sound
  let q : Rat := rv (a.1.2.1.lin.toFun (PolyQ.const 1))
  refine ⟨⟨⟨(q : Rat), (0 : Rat)⟩, (rHomPolyQ.obj (1 - 1 - 1)).zero⟩, ?_⟩
  apply Prod.ext
  · apply Prod.ext
    · exact U_sub _ (by decide) _ _
    · exact U_sub _ (by decide) _ _
  · apply Prod.ext
    · apply pmh_ext
      funext p
      have hd : rv (a.1.2.1.lin.toFun p) = PolyQ.evalZero p * q := pmh_decomp _ a.1.2.1 p
      show (q - 0) * PolyQ.evalZero p + -0 = rv (a.1.2.1.lin.toFun p) + -0
      rw [hd]; ring
    · exact pmh_sub _ (U_sub _ (by decide)) _ _

theorem holim_sub (n : Int) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    ∀ a b : (holimRHom.obj n).Carrier, a = b := fun a b =>
  Prod.ext (Prod.ext (U_sub n h0 _ _) (U_sub n h0 _ _))
    (Prod.ext (pmh_sub _ (U_sub (n - 1) (by omega)) _ _) (pmh_sub _ (U_sub (n - 1 - 1) (by omega)) _ _))

theorem part4 : (holimIdClass ≠ (cohomQVec holimRHom 0).zero ∧
        ∀ x : Cohom holimRHom 0, ∃ c : Rat, x = (cohomQVec holimRHom 0).smul c holimIdClass) ∧
      (∀ x : Cohom holimRHom 1, x = (cohomQVec holimRHom 1).zero) ∧
      (holimExt2Class ≠ (cohomQVec holimRHom 2).zero ∧
        ∀ x : Cohom holimRHom 2, ∃ c : Rat, x = (cohomQVec holimRHom 2).smul c holimExt2Class) ∧
      (∀ n : Int, n ≠ 0 → n ≠ 2 → ∀ x : Cohom holimRHom n, x = (cohomQVec holimRHom n).zero) ∧
      ¬ IsQiso comparisonMap := by
  refine ⟨⟨?_, ?_⟩, holim_H1, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have h' := congrArg lH0 h
    have h'' : (1 : Rat) = 0 := h'
    exact absurd h'' (by norm_num)
  · intro x
    refine Quot.inductionOn x (fun a => ⟨rv a.1.1.1, congrArg _ (Subtype.ext ?_)⟩)
    have hc := holim_cocycle0 a
    apply Prod.ext
    · apply Prod.ext
      · show rv a.1.1.1 = rv a.1.1.1 * 1
        ring
      · show rv a.1.1.2 = rv a.1.1.1 * 1
        rw [hc]; ring
    · exact Prod.ext (pmh_sub _ (U_sub _ (by decide)) _ _) (pmh_sub _ (U_sub _ (by decide)) _ _)
  · intro h
    have h' := congrArg lH2 h
    have h'' : (1 : Rat) = 0 := h'
    exact absurd h'' (by norm_num)
  · intro x
    refine Quot.inductionOn x (fun a => ⟨rv (a.1.2.2.lin.toFun (PolyQ.const 1)), congrArg _ (Subtype.ext ?_)⟩)
    apply Prod.ext
    · exact Prod.ext (U_sub _ (by decide) _ _) (U_sub _ (by decide) _ _)
    · apply Prod.ext
      · exact pmh_sub _ (U_sub _ (by decide)) _ _
      · apply pmh_ext
        funext p
        have hd : rv (a.1.2.2.lin.toFun p) =
            PolyQ.evalZero p * rv (a.1.2.2.lin.toFun (PolyQ.const 1)) := pmh_decomp _ a.1.2.2 p
        show rv (a.1.2.2.lin.toFun p) = rv (a.1.2.2.lin.toFun (PolyQ.const 1)) * PolyQ.evalZero p
        rw [hd]; ring
  · intro n h0 h2
    by_cases h1 : n = 1
    · subst h1; exact holim_H1
    · intro x
      exact cohom_sub _ _ (holim_sub n h0 h1 h2) _ _
  · intro h
    obtain ⟨x, hx⟩ := (h 2).2 holimExt2Class
    revert hx
    refine Quot.inductionOn x (fun a ha => ?_)
    have h' := congrArg lH2 ha
    have h'' : (0 : Rat) = 1 := h'
    exact absurd h'' (by norm_num)


theorem rec_heq {X : CochainQ} {a b : Int} (h : a = b) (u : (X.obj a).Carrier) :
    HEq (@Eq.rec Int a (fun x _ => (X.obj x).Carrier) u b h) u := by
  subst h; rfl

theorem shift_d_heq (Y : CochainQ) (n m : Int) (x : (Y.obj (m + n)).Carrier) :
    HEq (((shiftCochain Y n).d m).toFun x) ((Y.d (m + n)).toFun x) :=
  rec_heq (X := Y) _ _

theorem d_heq (Y : CochainQ) {p q : Int} (h : p = q) (w : (Y.obj p).Carrier) :
    HEq ((Y.d q).toFun (@Eq.rec Int p (fun x _ => (Y.obj x).Carrier) w q h)) ((Y.d p).toFun w) := by
  subst h; rfl

theorem zero_heq (Y : CochainQ) {p q : Int} (h : p = q) : HEq (Y.obj p).zero (Y.obj q).zero := by
  subst h; rfl

def toS (Y : CochainQ) (n j : Int) (a : Cocycle Y (j + n)) : Cocycle (shiftCochain Y n) j :=
  ⟨a.1, eq_of_heq ((shift_d_heq Y n j a.1).trans ((heq_of_eq a.2).trans
    (zero_heq Y (by omega : j + n + 1 = j + 1 + n))))⟩

def ofS (Y : CochainQ) (n j : Int) (a : Cocycle (shiftCochain Y n) j) : Cocycle Y (j + n) :=
  ⟨a.1, eq_of_heq ((shift_d_heq Y n j a.1).symm.trans ((heq_of_eq a.2).trans
    (zero_heq Y (by omega : j + 1 + n = j + n + 1))))⟩

theorem rel_transport (Y : CochainQ) (n j : Int) (x y : Cocycle Y (j + n))
    (h : CoboundaryRel Y (j + n) x y) :
    CoboundaryRel (shiftCochain Y n) j (toS Y n j x) (toS Y n j y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨@Eq.rec Int (j + n - 1) (fun x _ => (Y.obj x).Carrier) w (j - 1 + n) (by omega), ?_⟩
  apply eq_of_heq
  exact (shift_d_heq Y n (j - 1) _).trans ((d_heq Y (by omega) w).trans ((heq_of_eq hw).trans
    ((rec_heq (X := Y) _ _).trans (rec_heq (X := shiftCochain Y n) _ _).symm)))

def Psi (Y : CochainQ) (n j : Int) : Cohom Y (j + n) → Cohom (shiftCochain Y n) j :=
  Quot.lift (fun a => Quot.mk _ (toS Y n j a)) (fun x y h => Quot.sound (rel_transport Y n j x y h))

theorem shift_trivial (Y : CochainQ) (n j : Int)
    (hT : ∀ u : Cohom Y (j + n), u = (cohomQVec Y (j + n)).zero) :
    ∀ w : Cohom (shiftCochain Y n) j, w = (cohomQVec (shiftCochain Y n) j).zero := by
  intro w
  refine Quot.inductionOn w (fun a => ?_)
  have e1 : Quot.mk (CoboundaryRel (shiftCochain Y n) j) a = Psi Y n j (Quot.mk _ (ofS Y n j a)) :=
    congrArg _ (Subtype.ext rfl)
  rw [e1, hT (Quot.mk _ (ofS Y n j a))]
  exact congrArg _ (Subtype.ext rfl)

def projEnd (Y : CochainQ) (j : Int) : ∀ i : Int, QLinMap (cohomQVec Y i) (cohomQVec Y i) :=
  fun i => if i = j then QLinMap.id _ else QLinMap.zero _ _

theorem brick_T (Y : CochainQ) (hS : HasScalarEndQ Y) (j k : Int) (hjk : k ≠ j)
    (v : Cohom Y j) (hv : v ≠ (cohomQVec Y j).zero) :
    ∀ u : Cohom Y k, u = (cohomQVec Y k).zero := by
  obtain ⟨c, hc⟩ := hS (projEnd Y j)
  have hj := congrArg (fun F => QLinMap.toFun F v) (congrFun hc j)
  have h1 : (projEnd Y j j).toFun v = v := by
    unfold projEnd; rw [if_pos rfl]; rfl
  have e1 : (cohomQVec Y j).smul c v = v := (h1.symm.trans hj).symm
  have c1 : c = 1 := v_smul_eq_self (cohomQVec Y j) c v e1 hv
  intro u
  have hk := congrArg (fun F => QLinMap.toFun F u) (congrFun hc k)
  have h2 : (projEnd Y j k).toFun u = (cohomQVec Y k).zero := by
    unfold projEnd; rw [if_neg hjk]; rfl
  have h3 : (cohomQVec Y k).zero = (cohomQVec Y k).smul c u := h2.symm.trans hk
  rw [h3, c1]
  exact ((cohomQVec Y k).one_smul u).symm

theorem part5a : ∀ (Y : CochainQ) (n : Int),
        HasScalarEndQ Y → n ≠ 0 →
        ∀ f : (derivedHomQ Y (shiftCochain Y n)).Carrier,
          f = (derivedHomQ Y (shiftCochain Y n)).zero := by
  intro Y n hS hn f
  funext j
  apply qlin_ext
  funext v
  show (f j).toFun v = (cohomQVec (shiftCochain Y n) j).zero
  by_cases hv : v = (cohomQVec Y j).zero
  · rw [hv]; exact lin_map_zero (f j)
  · exact shift_trivial Y n j (brick_T Y hS j (j + n) (by omega) v hv) _

theorem part5b : ¬ ∃ (Y : CochainQ),
          Nonempty (QLinIso (derivedHomQ Y Y) (cohomQVec holimRHom 0)) ∧
          Nonempty (QLinIso (derivedHomQ Y (shiftCochain Y 2)) (cohomQVec holimRHom 2)) := by
  rintro ⟨Y, ⟨φ⟩, ⟨ψ⟩⟩
  have hspan := part4.1.2
  have hne := part4.2.2.1.1
  have hScalar : HasScalarEndQ Y := by
    intro f
    obtain ⟨d, hd⟩ := hspan (φ.toMap.toFun (derivedId Y))
    obtain ⟨c, hcf⟩ := hspan (φ.toMap.toFun f)
    by_cases hd0 : d = 0
    · have h0 : φ.toMap.toFun (derivedId Y) = (cohomQVec holimRHom 0).zero := by
        rw [hd, hd0]
        exact v_zero_smul (cohomQVec holimRHom 0) holimIdClass
      have hid : derivedId Y = (derivedHomQ Y Y).zero := by
        rw [← φ.left_inv (derivedId Y), h0, lin_map_zero]
      refine ⟨0, ?_⟩
      funext j
      apply qlin_ext
      funext v
      have hv : v = (cohomQVec Y j).zero := congrArg (fun F => QLinMap.toFun F v) (congrFun hid j)
      show (f j).toFun v = (cohomQVec Y j).smul 0 v
      rw [hv, lin_map_zero, v_smul_zero]
    · refine ⟨c / d, ?_⟩
      have e : (cohomQVec holimRHom 0).smul c holimIdClass = (cohomQVec holimRHom 0).smul (c / d)
          ((cohomQVec holimRHom 0).smul d holimIdClass) :=
        (congrArg (fun t => (cohomQVec holimRHom 0).smul t holimIdClass)
          (by field_simp : c = c / d * d)).trans ((cohomQVec holimRHom 0).mul_smul _ _ _)
      exact (φ.left_inv f).symm.trans ((congrArg φ.invMap.toFun
        (hcf.trans (e.trans (congrArg _ hd.symm)))).trans
        ((φ.invMap.map_smul _ _).trans (congrArg _ (φ.left_inv _))))
  have h5 := part5a Y 2 hScalar (by decide)
  apply hne
  exact (ψ.right_inv _).symm.trans ((congrArg ψ.toMap.toFun
    (h5 (ψ.invMap.toFun holimExt2Class))).trans (lin_map_zero _))

end OMA.P_mo_455781

theorem OMA.solution : type_of% @OMA.S_mo_455781.main :=
  ⟨OMA.P_mo_455781.part1, OMA.P_mo_455781.part2, OMA.P_mo_455781.part3, OMA.P_mo_455781.part4,
    OMA.P_mo_455781.part5a, OMA.P_mo_455781.part5b⟩
