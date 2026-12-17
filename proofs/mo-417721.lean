import OMAStatements.S_mo_417721
import Mathlib

open OMA.S_mo_417721

namespace OMA.P_mo_417721

instance instACG (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem addE (A : AbGrp) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem negE (A : AbGrp) (x : A.Carrier) : A.neg x = -x := rfl
theorem zeroE (A : AbGrp) : A.zero = 0 := rfl

def hm {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem hmE {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) : f.toFun x = hm f x := rfl

theorem lc {M : Type} [AddCommGroup M] {a b c d e f g h : M} (k l m : ℤ)
    (h1 : a = b) (h2 : c = d) (h3 : e = f)
    (hh : g - h = k • (a - b) + l • (c - d) + m • (e - f)) : g = h := by
  rw [h1, h2, h3, sub_self, sub_self, sub_self, smul_zero, smul_zero, smul_zero, add_zero,
    add_zero] at hh
  exact sub_eq_zero.mp hh

/-! ## Part 1 and 2 -/

theorem halfMul_add (U : AbGrp) (half : U.Carrier) (hhalf : U.add half half = U.zero)
    (m n : Int) : halfMul U half (m + n) = U.add (halfMul U half m) (halfMul U half n) := by
  dsimp only [halfMul]
  by_cases h1 : m % 2 = 0 <;> by_cases h2 : n % 2 = 0
  · have h12 : (m + n) % 2 = 0 := by omega
    rw [if_pos h1, if_pos h2, if_pos h12, U.zero_add]
  · have h12 : ¬ (m + n) % 2 = 0 := by omega
    rw [if_pos h1, if_neg h2, if_neg h12, U.zero_add]
  · have h12 : ¬ (m + n) % 2 = 0 := by omega
    rw [if_neg h1, if_pos h2, if_neg h12, U.add_comm _ U.zero, U.zero_add]
  · have h12 : (m + n) % 2 = 0 := by omega
    rw [if_neg h1, if_neg h2, if_pos h12, hhalf]

theorem halfMul_zero (U : AbGrp) (half : U.Carrier) : halfMul U half 0 = U.zero := by
  dsimp only [halfMul]; rw [if_pos (by decide)]

theorem U_add_zero (U : AbGrp) (a : U.Carrier) : U.add a U.zero = a :=
  (U.add_comm a U.zero).trans (U.zero_add a)

theorem prim_iff (Λ U : AbGrp) (half : U.Carrier) (hhalf : U.add half half = U.zero)
    (L : AHPair Λ U half) : IsPrimitive hhalf L ↔ InPic0 L := by
  constructor
  · intro h x y
    have h1 := h.1 (x, Λ.zero) (Λ.zero, y)
    change L.form.eval (Λ.add x Λ.zero) (Λ.add Λ.zero y) =
      L.form.eval x Λ.zero + L.form.eval Λ.zero y at h1
    rw [L.form.add_left, L.form.add_right, L.form.add_right, L.form.alt Λ.zero] at h1
    omega
  · intro h
    refine ⟨fun p p' => ?_, fun p => ?_⟩
    · change L.form.eval (Λ.add p.1 p.2) (Λ.add p'.1 p'.2) =
        L.form.eval p.1 p'.1 + L.form.eval p.2 p'.2
      rw [h, h, h]; rfl
    · change L.semi (Λ.add p.1 p.2) = U.add (L.semi p.1) (L.semi p.2)
      rw [L.semi_add, h, halfMul_zero, U_add_zero]

def zeroForm (Λ : AbGrp) : AltForm Λ :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

def polForm : AltForm z2Lattice :=
  ⟨fun (x y : Int × Int) => x.1 * y.2 - x.2 * y.1,
   fun (x y z : Int × Int) => show (x.1 + y.1) * z.2 - (x.2 + y.2) * z.1 =
      (x.1 * z.2 - x.2 * z.1) + (y.1 * z.2 - y.2 * z.1) by ring,
   fun (x y z : Int × Int) => show x.1 * (y.2 + z.2) - x.2 * (y.1 + z.1) =
      (x.1 * y.2 - x.2 * y.1) + (x.1 * z.2 - x.2 * z.1) by ring,
   fun (x : Int × Int) => show x.1 * x.2 - x.2 * x.1 = 0 by ring⟩

def polPair (U : AbGrp) (half : U.Carrier) (hhalf : U.add half half = U.zero) :
    AHPair z2Lattice U half where
  form := polForm
  semi := fun (x : Int × Int) => halfMul U half (x.1 * x.2)
  semi_add := fun (x y : Int × Int) => by
    show halfMul U half ((x.1 + y.1) * (x.2 + y.2)) =
      U.add (U.add (halfMul U half (x.1 * x.2)) (halfMul U half (y.1 * y.2)))
        (halfMul U half (x.1 * y.2 - x.2 * y.1))
    have e : (x.1 + y.1) * (x.2 + y.2) =
        x.1 * x.2 + y.1 * y.2 + (x.1 * y.2 - x.2 * y.1) + 2 * (x.2 * y.1) := by ring
    have h2 : halfMul U half (2 * (x.2 * y.1)) = U.zero := by
      dsimp only [halfMul]; rw [if_pos (by omega)]
    rw [e, halfMul_add U half hhalf, halfMul_add U half hhalf, halfMul_add U half hhalf, h2,
      U_add_zero]

/-! ## Cocycle generalities -/

theorem cob_congr {V G : AbGrp} (c c' : SymCocycle V G) (h : ∀ x y, c'.fn x y = c.fn x y) :
    IsCoboundary V G c → IsCoboundary V G c' := fun ⟨f, hf⟩ => ⟨f, fun x y => by
  rw [h]; exact hf x y⟩

theorem rel_cob_iff {V G : AbGrp} (c1 c2 : SymCocycle V G) (r : CocycleRel V G c1 c2) :
    IsCoboundary V G c1 ↔ IsCoboundary V G c2 := by
  obtain ⟨g, hg⟩ := r
  have hg' : ∀ x y, c1.fn x y + -c2.fn x y + g (x + y) = g x + g y := fun x y => hg x y
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun v => f v - g v, fun x y => ?_⟩
    have e1 : c1.fn x y + f (x + y) = f x + f y := hf x y
    have e2 := hg' x y
    show c2.fn x y + (f (x + y) - g (x + y)) = (f x - g x) + (f y - g y)
    exact lc 1 (-1) 0 e1 e2 rfl (by abel)
  · rintro ⟨f, hf⟩
    refine ⟨fun v => f v + g v, fun x y => ?_⟩
    have e1 : c2.fn x y + f (x + y) = f x + f y := hf x y
    have e2 := hg' x y
    show c1.fn x y + (f (x + y) + g (x + y)) = (f x + g x) + (f y + g y)
    exact lc 1 1 0 e1 e2 rfl (by abel)

theorem eq_zero_of_cob {V G : AbGrp} (c : SymCocycle V G) (h : IsCoboundary V G c) :
    (Quot.mk (CocycleRel V G) c : Ext1Carrier V G) = ext1Zero V G := by
  unfold ext1Zero
  exact Quot.sound (cob_congr _ _ (fun x y => by
    show G.add (c.fn x y) (G.neg G.zero) = c.fn x y
    simp only [addE, negE, zeroE, neg_zero, add_zero]) h)

theorem cob_of_eq_zero {V G : AbGrp} (c : SymCocycle V G)
    (h : (Quot.mk (CocycleRel V G) c : Ext1Carrier V G) = ext1Zero V G) :
    IsCoboundary V G c := by
  unfold ext1Zero at h
  have key := congrArg (Quot.lift (IsCoboundary V G) (fun a b r => propext (rel_cob_iff a b r))) h
  change IsCoboundary V G c = IsCoboundary V G _ at key
  rw [key]
  exact ⟨fun _ => G.zero, fun _ _ => rfl⟩

theorem cob_of_split {V G : AbGrp} (c : SymCocycle V G) (s : AbHom V (schreierExt c))
    (hs : ∀ v, (s.toFun v).2 = v) : IsCoboundary V G c := by
  refine ⟨fun v => G.neg (s.toFun v).1, fun x y => ?_⟩
  have h : (s.toFun (V.add x y)).1 = G.add (G.add (s.toFun x).1 (s.toFun y).1)
      (c.fn (s.toFun x).2 (s.toFun y).2) := congrArg (fun p : G.Carrier × V.Carrier => p.1)
        (s.map_add x y)
  rw [hs, hs] at h
  show G.add (c.fn x y) (G.neg (s.toFun (V.add x y)).1) =
    G.add (G.neg (s.toFun x).1) (G.neg (s.toFun y).1)
  rw [h]
  simp only [addE, negE]
  abel

theorem schreier_ses {V G : AbGrp} (c : SymCocycle V G) :
    ShortExactSeq (schreierIn c) (schreierProj c) := by
  refine ⟨fun x y h => congrArg (fun p : G.Carrier × V.Carrier => p.1) h,
    fun b => ⟨fun hb => ⟨b.1, ?_⟩, fun ⟨a, ha⟩ => ?_⟩, fun v => ⟨(G.zero, v), rfl⟩⟩
  · exact Prod.ext rfl hb.symm
  · rw [← ha]; rfl

theorem schreier_splits {V G : AbGrp} (c : SymCocycle V G) (h : IsCoboundary V G c) :
    Splits (schreierIn c) (schreierProj c) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨fun v => (G.neg (f v), v), fun x y => ?_⟩, fun v => rfl⟩
  refine Prod.ext ?_ rfl
  show G.neg (f (V.add x y)) = G.add (G.add (G.neg (f x)) (G.neg (f y))) (c.fn x y)
  have e : c.fn x y + f (x + y) = f x + f y := hf x y
  simp only [addE, negE]
  exact lc (-1) 0 0 e rfl rfl (by abel)

theorem c_zero_left {V G : AbGrp} (c : SymCocycle V G) (z : V.Carrier) : c.fn 0 z = 0 := by
  have h := c.cocycle V.zero V.zero z
  have n := c.norm_zero
  simp only [addE, zeroE, zero_add] at h n
  rw [n, zero_add] at h
  exact add_eq_right.mp h

/-! ## Free abelian groups -/

section Free

variable {Y : Type} [DecidableEq Y]

theorem evalList_append {X : Type} [DecidableEq X] (A B : List (X × Int)) (x : X) :
    evalList (A ++ B) x = evalList A x + evalList B x := by
  induction A with
  | nil => simp [evalList]
  | cons p t ih => simp only [List.cons_append, evalList, ih]; omega

theorem listDeg_append {X : Type} (A B : List (X × Int)) :
    listDeg (A ++ B) = listDeg A + listDeg B := by
  induction A with
  | nil => simp [listDeg]
  | cons p t ih => simp only [List.cons_append, listDeg, ih]; omega

noncomputable def toFs (L : List (Y × Int)) : Y →₀ ℤ := (L.map fun p => Finsupp.single p.1 p.2).sum

theorem toFs_apply (L : List (Y × Int)) (y : Y) : toFs L y = evalList L y := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show (Finsupp.single p.1 p.2 + toFs L) y = _
    rw [Finsupp.add_apply, Finsupp.single_apply, ih]
    rfl

theorem toFs_append (L1 L2 : List (Y × Int)) : toFs (L1 ++ L2) = toFs L1 + toFs L2 := by
  simp [toFs, List.map_append, List.sum_append]

def gen (y : Y) : (freeAbGrp Y).Carrier := Quot.mk _ [(y, 1)]

theorem zsmul_gen (y : Y) (n : ℤ) : n • gen y = (Quot.mk _ [(y, n)] : (freeAbGrp Y).Carrier) := by
  let H : ℤ →+ (freeAbGrp Y).Carrier := AddMonoidHom.mk'
    (fun n => (Quot.mk _ [(y, n)] : (freeAbGrp Y).Carrier)) (fun a b => by
      show Quot.mk _ [(y, a + b)] = Quot.mk _ [(y, a), (y, b)]
      exact Quot.sound (fun x => by
        simp only [evalList]
        split_ifs <;> omega))
  have : gen y = H 1 := rfl
  rw [this, ← map_zsmul, smul_eq_mul, mul_one]
  rfl

theorem free_section (E : AbGrp) (p : AbHom E (freeAbGrp Y)) (g : Y → E.Carrier)
    (hg : ∀ y, p.toFun (g y) = gen y) :
    ∃ s : AbHom (freeAbGrp Y) E, ∀ v, p.toFun (s.toFun v) = v := by
  let S : List (Y × Int) → E.Carrier := fun L =>
    Finsupp.liftAddHom (fun y => zmultiplesHom E.Carrier (g y)) (toFs L)
  have resp : ∀ L1 L2 : List (Y × Int), FreeAbRel L1 L2 → S L1 = S L2 := by
    intro L1 L2 h
    have : toFs L1 = toFs L2 := Finsupp.ext (fun y => by rw [toFs_apply, toFs_apply, h y])
    simp only [S, this]
  have Sapp : ∀ L1 L2, S (L1 ++ L2) = S L1 + S L2 := by
    intro L1 L2; simp only [S, toFs_append, map_add]
  refine ⟨⟨Quot.lift S resp, fun a b => ?_⟩, fun v => ?_⟩
  · induction a using Quot.ind with
    | _ L1 =>
    induction b using Quot.ind with
    | _ L2 =>
    exact Sapp L1 L2
  · induction v using Quot.ind with
    | _ L =>
    show p.toFun (S L) = Quot.mk _ L
    induction L with
    | nil =>
      have : S [] = 0 := by simp [S, toFs]
      rw [this, hmE, map_zero]; rfl
    | cons a L ih =>
      have hsplit : S (a :: L) = S [a] + S L := Sapp [a] L
      have h1 : S [a] = a.2 • g a.1 := by simp [S, toFs]
      rw [hsplit, hmE, map_add, ← hmE, ← hmE, ih, h1, hmE, map_zsmul, ← hmE, hg, zsmul_gen]
      rfl

theorem free_cob (G : AbGrp) (c : SymCocycle (freeAbGrp Y) G) :
    IsCoboundary (freeAbGrp Y) G c := by
  obtain ⟨s, hs⟩ := free_section (schreierExt c) (schreierProj c) (fun y => (G.zero, gen y))
    (fun y => rfl)
  exact cob_of_split c s hs

end Free

theorem iso_cob {V W G : AbGrp} (I : AbIso V W) (hW : ∀ c : SymCocycle W G, IsCoboundary W G c)
    (c : SymCocycle V G) : IsCoboundary V G c := by
  obtain ⟨f, hf⟩ := hW (ext1PullbackFun I.invHom c)
  refine ⟨fun v => f (I.toHom.toFun v), fun x y => ?_⟩
  have := hf (I.toHom.toFun x) (I.toHom.toFun y)
  change G.add (c.fn (I.invHom.toFun (I.toHom.toFun x)) (I.invHom.toFun (I.toHom.toFun y)))
    (f (W.add (I.toHom.toFun x) (I.toHom.toFun y))) = _ at this
  rw [I.left_inv, I.left_inv, ← I.toHom.map_add] at this
  exact this

/-! ## Div⁰ ≅ FreeAb -/

section Div

variable {X : Type} [DecidableEq X]

def fwdL (P0 : X) (L : List (X × Int)) : List ({P : X // P ≠ P0} × Int) :=
  L.filterMap (fun p => if h : p.1 = P0 then none else some (⟨p.1, h⟩, p.2))

theorem fwdL_cons_pos (P0 : X) (p : X × Int) (L : List (X × Int)) (h : p.1 = P0) :
    fwdL P0 (p :: L) = fwdL P0 L := by
  simp [fwdL, h]

theorem fwdL_cons_neg (P0 : X) (p : X × Int) (L : List (X × Int)) (h : ¬ p.1 = P0) :
    fwdL P0 (p :: L) = (⟨p.1, h⟩, p.2) :: fwdL P0 L := by
  simp [fwdL, h]

theorem eval_fwdL (P0 : X) (L : List (X × Int)) (y : {P : X // P ≠ P0}) :
    evalList (fwdL P0 L) y = evalList L y.1 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases h : p.1 = P0
    · rw [fwdL_cons_pos P0 p L h]
      simp only [evalList]
      rw [if_neg (fun e => y.2 (e.symm.trans h)), ih, Int.zero_add]
    · rw [fwdL_cons_neg P0 p L h]
      simp only [evalList]
      rw [ih]
      by_cases e : p.1 = y.1
      · rw [if_pos (Subtype.ext e), if_pos e]
      · rw [if_neg (fun h' => e (congrArg Subtype.val h')), if_neg e]

theorem listDeg_fwdL (P0 : X) (L : List (X × Int)) :
    listDeg L = listDeg (fwdL P0 L) + evalList L P0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases h : p.1 = P0
    · rw [fwdL_cons_pos P0 p L h]
      simp only [listDeg, evalList]
      rw [if_pos h, ih]; omega
    · rw [fwdL_cons_neg P0 p L h]
      simp only [listDeg, evalList]
      rw [if_neg h, ih]; omega

def mapL (P0 : X) (M : List ({P : X // P ≠ P0} × Int)) : List (X × Int) :=
  M.map (fun p => (p.1.1, p.2))

theorem eval_mapL_P0 (P0 : X) (M : List ({P : X // P ≠ P0} × Int)) :
    evalList (mapL P0 M) P0 = 0 := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    simp only [mapL, List.map_cons, evalList] at ih ⊢
    rw [if_neg p.1.2, ih]; rfl

theorem eval_mapL_ne (P0 : X) (M : List ({P : X // P ≠ P0} × Int)) (x : X) (hx : x ≠ P0) :
    evalList (mapL P0 M) x = evalList M ⟨x, hx⟩ := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    simp only [mapL, List.map_cons, evalList] at ih ⊢
    rw [ih]
    by_cases e : p.1.1 = x
    · rw [if_pos e, if_pos (Subtype.ext e)]
    · rw [if_neg e, if_neg (fun h' => e (congrArg Subtype.val h'))]

theorem listDeg_mapL (P0 : X) (M : List ({P : X // P ≠ P0} × Int)) :
    listDeg (mapL P0 M) = listDeg M := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    simp only [mapL, List.map_cons, listDeg] at ih ⊢
    rw [ih]

theorem mapL_append (P0 : X) (M1 M2 : List ({P : X // P ≠ P0} × Int)) :
    mapL P0 (M1 ++ M2) = mapL P0 M1 ++ mapL P0 M2 := by
  simp [mapL]

def invL (P0 : X) (M : List ({P : X // P ≠ P0} × Int)) : List (X × Int) :=
  mapL P0 M ++ [(P0, -listDeg M)]

theorem eval_invL (P0 : X) (M : List ({P : X // P ≠ P0} × Int)) (x : X) :
    evalList (invL P0 M) x = evalList (mapL P0 M) x + (if P0 = x then -listDeg M else 0) := by
  rw [invL, evalList_append]
  simp only [evalList, Int.add_zero]

theorem deg_invL (P0 : X) (M : List ({P : X // P ≠ P0} × Int)) : listDeg (invL P0 M) = 0 := by
  rw [invL, listDeg_append, listDeg_mapL]
  simp only [listDeg]; omega

theorem mapL_resp (P0 : X) (M1 M2 : List ({P : X // P ≠ P0} × Int)) (h : FreeAbRel M1 M2)
    (x : X) : evalList (mapL P0 M1) x = evalList (mapL P0 M2) x := by
  by_cases hx : x = P0
  · rw [hx, eval_mapL_P0, eval_mapL_P0]
  · rw [eval_mapL_ne P0 M1 x hx, eval_mapL_ne P0 M2 x hx, h]

theorem deg_resp {Z : Type} [DecidableEq Z] (M1 M2 : List (Z × Int)) (h : FreeAbRel M1 M2) :
    listDeg M1 = listDeg M2 := by
  have := congrArg (freeAbDeg (X := Z)).toFun
    (Quot.sound h : (Quot.mk FreeAbRel M1 : FreeAbCarrier Z) = Quot.mk FreeAbRel M2)
  exact this

def fwdHom (P0 : X) : AbHom (div0Grp X) (freeAbGrp {P : X // P ≠ P0}) where
  toFun d := Quot.lift (fun L => (Quot.mk FreeAbRel (fwdL P0 L) : FreeAbCarrier _))
    (fun L1 L2 h => Quot.sound (fun y => by rw [eval_fwdL, eval_fwdL, h])) d.1
  map_add := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Quot.ind with
    | _ L1 =>
    induction b using Quot.ind with
    | _ L2 =>
    show (Quot.mk FreeAbRel (fwdL P0 (L1 ++ L2)) : FreeAbCarrier _) =
      Quot.mk FreeAbRel (fwdL P0 L1 ++ fwdL P0 L2)
    simp only [fwdL, List.filterMap_append]

def invHom (P0 : X) : AbHom (freeAbGrp {P : X // P ≠ P0}) (div0Grp X) where
  toFun m := Quot.lift (fun M => (⟨Quot.mk FreeAbRel (invL P0 M), deg_invL P0 M⟩ :
      (div0Grp X).Carrier))
    (fun M1 M2 h => Subtype.ext (Quot.sound (fun x => by
      rw [eval_invL, eval_invL, deg_resp M1 M2 h, mapL_resp P0 M1 M2 h]))) m
  map_add := by
    intro a b
    induction a using Quot.ind with
    | _ M1 =>
    induction b using Quot.ind with
    | _ M2 =>
    apply Subtype.ext
    show (Quot.mk FreeAbRel (invL P0 (M1 ++ M2)) : FreeAbCarrier X) =
      Quot.mk FreeAbRel (invL P0 M1 ++ invL P0 M2)
    apply Quot.sound
    intro x
    rw [eval_invL, evalList_append, eval_invL, eval_invL, mapL_append, evalList_append,
      listDeg_append]
    split_ifs <;> omega

def div0Iso (P0 : X) : AbIso (div0Grp X) (freeAbGrp {P : X // P ≠ P0}) where
  toHom := fwdHom P0
  invHom := invHom P0
  left_inv := by
    rintro ⟨a, ha⟩
    induction a using Quot.ind with
    | _ L =>
    apply Subtype.ext
    show (Quot.mk FreeAbRel (invL P0 (fwdL P0 L)) : FreeAbCarrier X) = Quot.mk FreeAbRel L
    apply Quot.sound
    intro x
    have hL : listDeg L = 0 := ha
    rw [eval_invL]
    by_cases hx : x = P0
    · rw [hx, eval_mapL_P0, if_pos rfl]
      have := listDeg_fwdL P0 L
      omega
    · rw [eval_mapL_ne P0 _ x hx, eval_fwdL, if_neg (fun e => hx e.symm)]
      exact Int.add_zero _
  right_inv := by
    intro m
    induction m using Quot.ind with
    | _ M =>
    show (Quot.mk FreeAbRel (fwdL P0 (invL P0 M)) : FreeAbCarrier _) = Quot.mk FreeAbRel M
    apply Quot.sound
    intro y
    rw [eval_fwdL, eval_invL, eval_mapL_ne P0 _ y.1 y.2, if_neg (fun e => y.2 e.symm)]
    exact Int.add_zero _

theorem div0_cob (P0 : X) (G : AbGrp) (c : SymCocycle (div0Grp X) G) :
    IsCoboundary (div0Grp X) G c :=
  iso_cob (div0Iso P0) (free_cob G) c

theorem div0_ext_zero (P0 : X) (G : AbGrp) (e : Ext1Carrier (div0Grp X) G) :
    e = ext1Zero (div0Grp X) G := by
  induction e using Quot.ind with
  | _ c => exact eq_zero_of_cob c (div0_cob P0 G c)

end Div

/-! ## Part 4a -/

def dC {Prin J G D : AbGrp} (ι : AbHom Prin D) (hinj : IsInjective ι) (s : J.Carrier → D.Carrier)
    (r : J.Carrier → J.Carrier → Prin.Carrier)
    (hr : ∀ a b, ι.toFun (r a b) = s a + s b - s (a + b))
    (hs0 : s 0 = 0) (φ : AbHom Prin G) : SymCocycle J G where
  fn a b := φ.toFun (r a b)
  cocycle x y z := by
    have key : Prin.add (r y z) (r x (J.add y z)) = Prin.add (r x y) (r (J.add x y) z) :=
      hinj _ _ (by
        rw [ι.map_add, ι.map_add, hr, hr, hr, hr]
        simp only [addE]
        rw [add_assoc x y z]
        abel)
    rw [← φ.map_add, ← φ.map_add, key]
  symm x y := by
    have : r x y = r y x := hinj _ _ (by rw [hr, hr, add_comm y x]; abel)
    show φ.toFun (r x y) = φ.toFun (r y x)
    rw [this]
  norm_zero := by
    have : r 0 0 = 0 := hinj _ _ (by rw [hr]; simp [hs0, hmE])
    show φ.toFun (r 0 0) = 0
    rw [this, hmE, map_zero]

theorem part4a {Prin J G D : AbGrp} (hD : ∀ c : SymCocycle D G, IsCoboundary D G c)
    (ι : AbHom Prin D) (q : AbHom D J) (hex : ShortExactSeq ι q) (sec : J.Carrier → D.Carrier)
    (hsec : ∀ j : J.Carrier, q.toFun (sec j) = j) :
    ∃ δ : (homAbGrp Prin G).Carrier → Ext1Carrier J G,
      (∀ e : Ext1Carrier J G, ∃ φ : AbHom Prin G, δ φ = e) ∧
      (∀ φ : AbHom Prin G,
        δ φ = ext1Zero J G ↔
        ∃ ψ : AbHom D G, ∀ a : Prin.Carrier, ψ.toFun (ι.toFun a) = φ.toFun a) := by
  obtain ⟨hinj, hker, _⟩ := hex
  have hsec' : ∀ j, hm q (sec j) = j := hsec
  let s : J.Carrier → D.Carrier := fun j => sec j - sec 0
  have hs : ∀ j, hm q (s j) = j := by
    intro j; show hm q (sec j - sec 0) = j
    rw [map_sub, hsec', hsec', sub_zero]
  have hs0 : s 0 = 0 := sub_self _
  have hker' : ∀ b, hm q b = 0 → ∃ a, hm ι a = b := fun b h => (hker b).mp h
  have hqι : ∀ a, hm q (hm ι a) = 0 := fun a => (hker _).mpr ⟨a, rfl⟩
  have hr0 : ∀ a b : J.Carrier, ∃ r, ι.toFun r = s a + s b - s (a + b) := fun a b =>
    hker' _ (by rw [map_sub, map_add, hs, hs, hs, sub_self])
  choose r hr using hr0
  have hr' : ∀ a b, hm ι (r a b) = s a + s b - s (a + b) := hr
  have hinj' : ∀ x y, hm ι x = hm ι y → x = y := hinj
  refine ⟨fun φ => Quot.mk _ (dC ι hinj s r hr hs0 φ), ?_, ?_⟩
  · intro e
    induction e using Quot.ind with
    | _ c =>
    obtain ⟨f, hf⟩ := hD (ext1PullbackFun q c)
    have hf' : ∀ x y, c.fn (hm q x) (hm q y) + f (x + y) = f x + f y := hf
    let φ : AbHom Prin G := ⟨fun a => -(f (hm ι a)), fun a b => by
      have e := hf' (hm ι a) (hm ι b)
      rw [hqι, hqι, c_zero_left, zero_add, ← map_add] at e
      show -(f (hm ι (a + b))) = -(f (hm ι a)) + -(f (hm ι b))
      rw [e, neg_add]⟩
    refine ⟨φ, Quot.sound ?_⟩
    refine ⟨fun j => -(f (s j)), fun a b => ?_⟩
    show -(f (hm ι (r a b))) + -(c.fn a b) + -(f (s (a + b))) = -(f (s a)) + -(f (s b))
    rw [hr']
    have e1 := hf' (s a + s b - s (a + b)) (s (a + b))
    rw [map_sub, map_add, hs, hs, hs, sub_self, c_zero_left, zero_add, sub_add_cancel] at e1
    have e2 := hf' (s a) (s b)
    rw [hs, hs] at e2
    exact lc 1 (-1) 0 e1 e2 rfl (by abel)
  · intro φ
    constructor
    · intro h
      obtain ⟨h0, hh0⟩ := cob_of_eq_zero _ h
      have hh0' : ∀ a b, hm φ (r a b) + h0 (a + b) = h0 a + h0 b := hh0
      have tex : ∀ x : D.Carrier, ∃ t, hm ι t = x - s (hm q x) := fun x =>
        hker' _ (by rw [map_sub, hs, sub_self])
      choose t ht using tex
      have key : ∀ x y, t x + t y + r (hm q x) (hm q y) = t (x + y) := by
        intro x y
        apply hinj'
        rw [map_add, map_add, ht, ht, ht, hr', map_add]
        abel
      have n0 : hm φ (r 0 0) = 0 := (dC ι hinj s r hr hs0 φ).norm_zero
      have h00 : h0 0 = 0 := by
        have e := hh0' 0 0
        rw [n0, zero_add, add_zero] at e
        exact lc (-1) 0 0 e rfl rfl (by abel)
      refine ⟨⟨fun x => hm φ (t x) + h0 (hm q x), fun x y => ?_⟩, fun a => ?_⟩
      · show hm φ (t (x + y)) + h0 (hm q (x + y)) =
          (hm φ (t x) + h0 (hm q x)) + (hm φ (t y) + h0 (hm q y))
        rw [← key, map_add, map_add, map_add (hm q)]
        exact lc 1 0 0 (hh0' (hm q x) (hm q y)) rfl rfl (by abel)
      · show hm φ (t (hm ι a)) + h0 (hm q (hm ι a)) = hm φ a
        have ta : t (hm ι a) = a := hinj' _ _ (by rw [ht, hqι, hs0, sub_zero])
        rw [ta, hqι, h00, add_zero]
    · rintro ⟨ψ, hψ⟩
      have hψ' : ∀ a, hm ψ (hm ι a) = hm φ a := hψ
      apply eq_zero_of_cob
      refine ⟨fun j => hm ψ (s j), fun a b => ?_⟩
      show hm φ (r a b) + hm ψ (s (a + b)) = hm ψ (s a) + hm ψ (s b)
      rw [← hψ', hr', map_sub, map_add]
      abel

/-! ## Part 4b -/

theorem boolfact (a b a' b' u v : Bool) : a' = false → b' = false →
    ((a ^^ b) ^^ u) = (v ^^ v) → ((a' ^^ b') ^^ u) = (u ^^ u) → a = b := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases u <;> cases v <;> decide

def carry : SymCocycle z2AbGrp z2AbGrp :=
  ⟨fun (a b : Bool) => a && b,
   fun (x y z : Bool) => by cases x <;> cases y <;> cases z <;> rfl,
   fun (x y : Bool) => by cases x <;> cases y <;> rfl, rfl⟩

theorem z2_inv (c1 c2 : SymCocycle z2AbGrp z2AbGrp) (h : CocycleRel _ _ c1 c2) :
    c1.fn true true = c2.fn true true := by
  obtain ⟨f, hf⟩ := h
  have h1 := hf true true
  have h2 := hf false false
  have n1 : c1.fn false false = false := c1.norm_zero
  have n2 : c2.fn false false = false := c2.norm_zero
  change ((c1.fn true true ^^ c2.fn true true) ^^ f false) = (f true ^^ f true) at h1
  change ((c1.fn false false ^^ c2.fn false false) ^^ f false) = (f false ^^ f false) at h2
  exact boolfact _ _ _ _ _ _ n1 n2 h1 h2

def qBool : AbHom (div0Grp Bool) z2AbGrp where
  toFun d := Quot.lift (fun L => decide (evalList L true % 2 = 1))
    (fun L1 L2 h => congrArg (fun z : Int => decide (z % 2 = 1)) (h true)) d.1
  map_add := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    induction a using Quot.ind with
    | _ L1 =>
    induction b using Quot.ind with
    | _ L2 =>
    show decide (evalList (L1 ++ L2) true % 2 = 1) =
      xor (decide (evalList L1 true % 2 = 1)) (decide (evalList L2 true % 2 = 1))
    rw [evalList_append]
    generalize evalList L1 true = m
    generalize evalList L2 true = n
    by_cases hm : m % 2 = 1 <;> by_cases hn : n % 2 = 1 <;> simp [hm, hn] <;> omega

end OMA.P_mo_417721

open OMA.P_mo_417721 in
theorem OMA.solution : type_of% @OMA.S_mo_417721.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Λ U half hhalf
    refine ⟨prim_iff Λ U half hhalf, ?_, ?_⟩
    · intro L h
      exact ⟨⟨L.semi, fun x y => by rw [L.semi_add, h x y, halfMul_zero, U_add_zero]⟩,
        fun _ => rfl⟩
    · intro φ
      let L : AHPair Λ U half := ⟨zeroForm Λ, φ.toFun, fun x y => by
        show φ.toFun (Λ.add x y) = U.add (U.add (φ.toFun x) (φ.toFun y)) (halfMul U half 0)
        rw [halfMul_zero, U_add_zero, φ.map_add]⟩
      refine ⟨L, (prim_iff Λ U half hhalf L).mpr (fun _ _ => rfl), fun _ => rfl, ?_⟩
      intro L' hL' hs
      refine ⟨fun x y => ?_, hs⟩
      rw [(prim_iff Λ U half hhalf L').mp hL' x y]
      rfl
  · intro U half hhalf
    refine ⟨fun L hL => (prim_iff z2Lattice U half hhalf L).mp hL _ _, ?_⟩
    refine ⟨polPair U half hhalf, rfl, fun hp => ?_⟩
    have := (prim_iff z2Lattice U half hhalf _).mp hp ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))
    exact absurd this (by show ¬ ((1 : Int) * 1 - 0 * 0 = 0); decide)
  · intro X _ P0 G
    refine ⟨⟨div0Iso P0⟩, div0_ext_zero P0 G, fun c => ⟨schreier_ses c,
      schreier_splits c (div0_cob P0 G c)⟩, ?_⟩
    intro J q e
    induction e using Quot.ind with
    | _ c => exact eq_zero_of_cob _ (div0_cob P0 G _)
  · refine ⟨?_, ?_⟩
    · intro X _ P0 Prin J G ι q hex sec hsec
      exact part4a (div0_cob P0 G) ι q hex sec hsec
    · have he : (Quot.mk _ carry : Ext1Carrier z2AbGrp z2AbGrp) ≠ ext1Zero z2AbGrp z2AbGrp := by
        intro h
        have := congrArg (Quot.lift (fun c : SymCocycle z2AbGrp z2AbGrp => c.fn true true)
          (fun a b r => z2_inv a b r)) h
        change true = false at this
        exact Bool.noConfusion this
      refine ⟨qBool, Quot.mk _ carry, ?_, he, div0_ext_zero true _ _, ?_⟩
      · intro b
        cases b
        · exact ⟨⟨Quot.mk _ [], rfl⟩, rfl⟩
        · refine ⟨⟨Quot.mk _ [(true, 1), (false, -1)], by
            show listDeg [(true, (1 : Int)), (false, -1)] = 0; decide⟩, by
            show decide (evalList [(true, (1 : Int)), (false, -1)] true % 2 = 1) = true; decide⟩
      · rintro ⟨f, hf⟩
        obtain ⟨x, hx⟩ := hf (Quot.mk _ carry)
        obtain ⟨x', hx'⟩ := hf (ext1Zero z2AbGrp z2AbGrp)
        have hxx : x = x' := (div0_ext_zero true _ x).trans (div0_ext_zero true _ x').symm
        rw [hxx] at hx
        exact he (hx.symm.trans hx')
