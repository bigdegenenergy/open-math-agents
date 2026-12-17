import OMAStatements.S_mo_313189
import Mathlib

open OMA.S_mo_313189
open scoped TensorProduct

namespace OMA.P_mo_313189

instance instACG (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := (A.add_comm a A.zero).trans (A.zero_add a)
  neg_add_cancel := A.neg_add_cancel
  add_comm := A.add_comm
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

@[simp] theorem add_def (A : AbGrp) (a b : A.Carrier) : A.add a b = a + b := rfl
@[simp] theorem neg_def (A : AbGrp) (a : A.Carrier) : A.neg a = -a := rfl
@[simp] theorem zero_def (A : AbGrp) : A.zero = 0 := rfl

def toAMH {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

@[simp] theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := (toAMH f).map_zero
@[simp] theorem hom_add {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
@[simp] theorem hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (-x) = -f.toFun x := (toAMH f).map_neg x

theorem ah_ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem cm_ext {X Y : ChainCpx} {f g : ChainMap X Y}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f; cases g; congr; funext n; exact ah_ext (h n)

def zh (A B : AbGrp) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm⟩

@[simp] theorem zh_apply (A B : AbGrp) (x : A.Carrier) : (zh A B).toFun x = 0 := rfl
@[simp] theorem chainComp_apply {X Y Z : ChainCpx} (g : ChainMap Y Z) (f : ChainMap X Y) (n : Nat)
    (x : (X.obj n).Carrier) : ((chainComp g f).f n).toFun x = (g.f n).toFun ((f.f n).toFun x) := rfl
@[simp] theorem chainZero_apply (X Y : ChainCpx) (n : Nat) (x : (X.obj n).Carrier) :
    ((chainZero X Y).f n).toFun x = 0 := rfl
@[simp] theorem chainId_apply (X : ChainCpx) (n : Nat) (x : (X.obj n).Carrier) :
    ((chainId X).f n).toFun x = x := rfl

/-! ### Part 1 -/

section AC
variable (C : AddCat)

theorem comp_zero' {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) :
    C.comp g (0 : (C.Hom X Y).Carrier) = 0 := by
  have h := C.comp_add_right g (0 : (C.Hom X Y).Carrier) 0
  simpa using h

theorem zero_comp' {X Y Z : C.Obj} (f : (C.Hom X Y).Carrier) :
    C.comp (0 : (C.Hom Y Z).Carrier) f = 0 := by
  have h := C.comp_add_left (0 : (C.Hom Y Z).Carrier) 0 f
  simpa using h

theorem comp_neg' {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier) :
    C.comp g (-f) = -C.comp g f := by
  have h := C.comp_add_right g (-f) f
  rw [show (C.Hom X Y).add (-f) f = 0 from neg_add_cancel f, comp_zero'] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem neg_comp' {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier) :
    C.comp (-g) f = -C.comp g f := by
  have h := C.comp_add_left (-g) g f
  rw [show (C.Hom Y Z).add (-g) g = 0 from neg_add_cancel g, zero_comp'] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem cal {X Y Z : C.Obj} (g₁ g₂ : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier) :
    C.comp (g₁ + g₂) f = C.comp g₁ f + C.comp g₂ f := C.comp_add_left g₁ g₂ f

theorem car {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) (f₁ f₂ : (C.Hom X Y).Carrier) :
    C.comp g (f₁ + f₂) = C.comp g f₁ + C.comp g f₂ := C.comp_add_right g f₁ f₂

theorem fst_inl' (X Y : C.Obj) {W : C.Obj} (h : (C.Hom W X).Carrier) :
    C.comp (C.fst X Y) (C.comp (C.inl X Y) h) = h := by
  rw [← C.comp_assoc, C.fst_inl, C.id_comp]

theorem snd_inr' (X Y : C.Obj) {W : C.Obj} (h : (C.Hom W Y).Carrier) :
    C.comp (C.snd X Y) (C.comp (C.inr X Y) h) = h := by
  rw [← C.comp_assoc, C.snd_inr, C.id_comp]

theorem fst_inr' (X Y : C.Obj) {W : C.Obj} (h : (C.Hom W Y).Carrier) :
    C.comp (C.fst X Y) (C.comp (C.inr X Y) h) = 0 := by
  rw [← C.comp_assoc, C.fst_inr]; exact zero_comp' C h

theorem snd_inl' (X Y : C.Obj) {W : C.Obj} (h : (C.Hom W X).Carrier) :
    C.comp (C.snd X Y) (C.comp (C.inl X Y) h) = 0 := by
  rw [← C.comp_assoc, C.snd_inl]; exact zero_comp' C h

end AC

theorem fmap0 {C D : AddCat} (F : ReducedFunctor C D) {X Y : C.Obj} :
    F.map (0 : (C.Hom X Y).Carrier) = 0 := F.map_zero X Y

/-! ### Part 2 -/

def coneC : ChainCpx where
  obj
    | 0 => intAbGrp
    | 1 => intAbGrp
    | _ + 2 => zeroAbGrp
  d
    | 0 => ⟨fun (x : Int) => x + x, fun (x y : Int) => by
        change (x + y) + (x + y) = (x + x) + (y + y)
        omega⟩
    | 1 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

def jC : ChainMap Z0 coneC where
  f
    | 0 => ⟨fun (x : Int) => x, fun _ _ => rfl⟩
    | 1 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

def δC : ChainMap coneC (chSusp Z0) where
  f
    | 0 => ⟨fun _ => (), fun _ _ => rfl⟩
    | 1 => ⟨fun (x : Int) => x, fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

def hjH : ∀ n, AbHom (Z0.obj n) (coneC.obj (n + 1))
  | 0 => ⟨fun x => x, fun _ _ => rfl⟩
  | _ + 1 => zh _ _

theorem hj : ChainHomotopic (chainComp jC mulTwoZ0) (chainZero Z0 coneC) := by
  refine ⟨hjH, ?_, ?_⟩
  · show ∀ x : Int, (x + x) + -0 = x + x
    intro x; omega
  · intro n x
    rcases n with _ | n
    · rfl
    · rfl

theorem anyS (a b : ChainMap Z0 (chSusp Z0)) : ChainHomotopic a b := by
  refine ⟨fun n => zh _ _, fun _ => rfl, ?_⟩
  intro n x
  have hx : ∀ y : (Z0.obj (n + 1)).Carrier, y = 0 := fun _ => rfl
  rw [hx x]
  simp

theorem part2 : ¬ ∃ (Q : ChainCpx) (q : ChainMap Z0 Q), IsHoCokernel mulTwoZ0 q := by
  rintro ⟨Q, q, hq, univ⟩
  obtain ⟨k, hk0, -⟩ := hq
  obtain ⟨⟨u, H, H0, -⟩, -⟩ := univ coneC jC hj
  obtain ⟨G, -, Gs⟩ := (univ (chSusp Z0) (chainZero Z0 (chSusp Z0)) (anyS _ _)).2
    (chainComp δC u) (chainZero Q (chSusp Z0)) (anyS _ _) (anyS _ _)
  have hk : (q.f 0).toFun ((mulTwoZ0.f 0).toFun (1 : Int)) + -0 =
      (Q.d 0).toFun ((k 0).toFun (1 : Int)) := hk0 (1 : Int)
  rw [neg_zero, add_zero] at hk
  have hq2 : (q.f 0).toFun ((mulTwoZ0.f 0).toFun (1 : Int)) =
      (q.f 0).toFun (1 : Int) + (q.f 0).toFun (1 : Int) := (q.f 0).map_add (1 : Int) (1 : Int)
  have hdw : (Q.d 0).toFun ((k 0).toFun (1 : Int)) =
      (q.f 0).toFun (1 : Int) + (q.f 0).toFun (1 : Int) := hk.symm.trans hq2
  have huc := u.comm 0 ((k 0).toFun (1 : Int))
  rw [hdw, hom_add] at huc
  have hg := Gs 0 ((k 0).toFun (1 : Int))
  rw [hdw, hom_add] at hg
  have e1 := H0 (1 : Int)
  let w : (Q.obj 1).Carrier := (k 0).toFun (1 : Int)
  let U1 : Int := (u.f 1).toFun w
  let A : Int := (u.f 0).toFun ((q.f 0).toFun (1 : Int))
  let B : Int := (G 0).toFun ((q.f 0).toFun (1 : Int))
  let a : Int := (H 0).toFun (1 : Int)
  have E1 : U1 + U1 = A + A := huc
  have E2 : U1 + -0 = 0 + (B + B) := hg
  have E3 : A + -1 = a + a := e1
  omega

/-! ### Part 3a / 4 helpers -/

theorem iter_bij : ∀ (k : Nat) {X Y : ChainCpx} (f : ChainMap X Y),
    (∀ m, OMA.S_mo_313189.IsBijective (f.f m).toFun) →
    ∀ n, OMA.S_mo_313189.IsBijective ((iterLoopMap k f).f n).toFun
  | 0, _, _, _, h, n => h n
  | k + 1, _, _, f, h, n => iter_bij k (chLoopMap f) (fun m => h (m + 1)) n

theorem jm_id (F : ChFunctor) (X : ChainCpx) (n : Nat)
    (h : chCrossEffectIdem F X X = chainZero _ _) : JM1IsIdentityAt F X n := by
  intro w
  show ((F.map (chFold X)).f n).toFun (((chCrossEffectIdem F X X).f n).toFun w) = _
  rw [h]
  exact hom_zero _

def zeroAsm (F : ChFunctor) : GoodwillieAssembly F where
  α X := chainZero _ _
  nat f := cm_ext fun n x => by simp only [chainComp_apply, chainZero_apply, hom_zero]

theorem iterLoopMap_zero_apply : ∀ (k : Nat) (X Y : ChainCpx) (n : Nat)
    (y : ((iterLoop k X).obj n).Carrier),
    ((iterLoopMap k (chainZero X Y)).f n).toFun y = ((iterLoop k Y).obj n).zero
  | 0, _, _, _, _ => rfl
  | k + 1, X, Y, n, y => iterLoopMap_zero_apply k (chLoop X) (chLoop Y) n y

theorem G1zero (F : ChFunctor) (X : ChainCpx) (n : Nat) : G1VanishesAt F (zeroAsm F) X n := by
  intro k y
  exact ⟨1, iterLoopMap_zero_apply k (F.obj (iterSusp k X))
    (chLoop (F.obj (chSusp (iterSusp k X)))) n y⟩

def idF : ChFunctor where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_zero _ _ := rfl

theorem ce_id (X Y : ChainCpx) : chCrossEffectIdem idF X Y = chainZero _ _ := by
  refine cm_ext fun n x => ?_
  refine Prod.ext ?_ ?_
  · show (X.obj n).add x.1 ((X.obj n).neg ((X.obj n).add x.1 (X.obj n).zero)) = (X.obj n).zero
    simp
  · show (Y.obj n).add x.2 ((Y.obj n).neg ((Y.obj n).add (Y.obj n).zero x.2)) = (Y.obj n).zero
    simp

theorem part4c : ¬ JM1VanishesAt idF Z0 0 := by
  intro hv
  obtain ⟨w, hw⟩ := hv (1 : Int)
  have h2 := jm_id idF Z0 0 (ce_id Z0 Z0) w
  rw [hw] at h2
  exact Int.one_ne_zero h2

/-! ### Part 3b: tensor square -/

def ofACG (M : Type) [AddCommGroup M] : AbGrp where
  Carrier := M
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel

def Lh {A B : AbGrp} (f : AbHom A B) : A.Carrier →ₗ[ℤ] B.Carrier := (toAMH f).toIntLinearMap

@[simp] theorem Lh_apply {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) : Lh f x = f.toFun x := rfl

def TP (A : AbGrp) : AbGrp := ofACG (A.Carrier ⊗[ℤ] A.Carrier)

def TPh {A B : AbGrp} (f : AbHom A B) : AbHom (TP A) (TP B) :=
  ⟨fun t => TensorProduct.map (Lh f) (Lh f) t, fun x y => map_add (TensorProduct.map (Lh f) (Lh f)) x y⟩

def TC (X : ChainCpx) : ChainCpx where
  obj n := TP (X.obj n)
  d n := TPh (X.d n)
  d_sq := fun n (x : (X.obj (n + 2)).Carrier ⊗[ℤ] (X.obj (n + 2)).Carrier) => by
    change TensorProduct.map (Lh (X.d n)) (Lh (X.d n))
      (TensorProduct.map (Lh (X.d (n + 1))) (Lh (X.d (n + 1))) x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [X.d_sq]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]

def TCmap {X Y : ChainCpx} (f : ChainMap X Y) : ChainMap (TC X) (TC Y) where
  f n := TPh (f.f n)
  comm := fun n (x : (X.obj (n + 1)).Carrier ⊗[ℤ] (X.obj (n + 1)).Carrier) => by
    change TensorProduct.map (Lh (Y.d n)) (Lh (Y.d n))
      (TensorProduct.map (Lh (f.f (n + 1))) (Lh (f.f (n + 1))) x) =
      TensorProduct.map (Lh (f.f n)) (Lh (f.f n)) (TensorProduct.map (Lh (X.d n)) (Lh (X.d n)) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [f.comm]
    | add a b ha hb => simp only [map_add, ha, hb]

def T2 : ChFunctor where
  obj := TC
  map := TCmap
  map_id X := cm_ext fun n (x : (X.obj n).Carrier ⊗[ℤ] (X.obj n).Carrier) => by
    change TensorProduct.map (Lh ((chainId X).f n)) (Lh ((chainId X).f n)) x = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  map_comp g f := cm_ext fun n x => by
    change TensorProduct.map (Lh ((chainComp g f).f n)) (Lh ((chainComp g f).f n)) x =
      TensorProduct.map (Lh (g.f n)) (Lh (g.f n)) (TensorProduct.map (Lh (f.f n)) (Lh (f.f n)) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  map_zero X Y := cm_ext fun n (x : (X.obj n).Carrier ⊗[ℤ] (X.obj n).Carrier) => by
    change TensorProduct.map (Lh ((chainZero X Y).f n)) (Lh ((chainZero X Y).f n)) x = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]

def pairIn (X : ChainCpx) (n : Nat) (a b : (X.obj n).Carrier) : ((chBiprod X X).obj n).Carrier :=
  (a, b)

theorem inlfst_r (X : ChainCpx) (n : Nat) (b : (X.obj n).Carrier) :
    Lh ((chainComp (chInl X X) (chFst X X)).f n) (pairIn X n 0 b) = 0 := rfl

theorem inrsnd_l (X : ChainCpx) (n : Nat) (a : (X.obj n).Carrier) :
    Lh ((chainComp (chInr X X) (chSnd X X)).f n) (pairIn X n a 0) = 0 := rfl

theorem fold_l (X : ChainCpx) (n : Nat) (a : (X.obj n).Carrier) :
    Lh ((chFold X).f n) (pairIn X n a 0) = a := by
  show (X.obj n).add a (X.obj n).zero = a
  simp

theorem fold_r (X : ChainCpx) (n : Nat) (b : (X.obj n).Carrier) :
    Lh ((chFold X).f n) (pairIn X n 0 b) = b := by
  show (X.obj n).add (X.obj n).zero b = b
  simp

theorem ce_T2_apply (X Y : ChainCpx) (n : Nat)
    (t : ((chBiprod X Y).obj n).Carrier ⊗[ℤ] ((chBiprod X Y).obj n).Carrier) :
    @Eq (((chBiprod X Y).obj n).Carrier ⊗[ℤ] ((chBiprod X Y).obj n).Carrier)
      (((chCrossEffectIdem T2 X Y).f n).toFun t)
      (t + -(TensorProduct.map (Lh ((chainComp (chInl X Y) (chFst X Y)).f n))
              (Lh ((chainComp (chInl X Y) (chFst X Y)).f n)) t +
            TensorProduct.map (Lh ((chainComp (chInr X Y) (chSnd X Y)).f n))
              (Lh ((chainComp (chInr X Y) (chSnd X Y)).f n)) t)) := rfl

theorem jm_T2_apply (X : ChainCpx) (n : Nat)
    (t : ((chBiprod X X).obj n).Carrier ⊗[ℤ] ((chBiprod X X).obj n).Carrier) :
    @Eq ((X.obj n).Carrier ⊗[ℤ] (X.obj n).Carrier)
      (((jmCounit T2 X).f n).toFun t)
      (TensorProduct.map (Lh ((chFold X).f n)) (Lh ((chFold X).f n))
        (t + -(TensorProduct.map (Lh ((chainComp (chInl X X) (chFst X X)).f n))
              (Lh ((chainComp (chInl X X) (chFst X X)).f n)) t +
            TensorProduct.map (Lh ((chainComp (chInr X X) (chSnd X X)).f n))
              (Lh ((chainComp (chInr X X) (chSnd X X)).f n)) t))) := rfl

theorem T2_jm (X : ChainCpx) (n : Nat) : JM1VanishesAt T2 X n := by
  intro y
  let c : ((chBiprod X X).obj n).Carrier ⊗[ℤ] ((chBiprod X X).obj n).Carrier →+
      (X.obj n).Carrier ⊗[ℤ] (X.obj n).Carrier :=
    AddMonoidHom.mk' (fun w => ((jmCounit T2 X).f n).toFun w)
      (fun a b => ((jmCounit T2 X).f n).map_add a b)
  have key : ∀ t : (X.obj n).Carrier ⊗[ℤ] (X.obj n).Carrier, t ∈ c.range := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a b =>
      refine ⟨pairIn X n a 0 ⊗ₜ[ℤ] pairIn X n 0 b, ?_⟩
      show ((jmCounit T2 X).f n).toFun (pairIn X n a 0 ⊗ₜ[ℤ] pairIn X n 0 b) = a ⊗ₜ[ℤ] b
      rw [jm_T2_apply]
      simp only [ TensorProduct.map_tmul, inlfst_r, inrsnd_l, TensorProduct.tmul_zero,
        TensorProduct.zero_tmul, add_zero, neg_zero, fold_l, fold_r]
      rfl
    | add a b ha hb => exact add_mem ha hb
  obtain ⟨w, hw⟩ := key y
  exact ⟨w, hw⟩

def αZ : ((chBiprod Z0 Z0).obj 0).Carrier →ₗ[ℤ] Int :=
  (AddMonoidHom.mk' (fun p : ((chBiprod Z0 Z0).obj 0).Carrier => p.1)
    (fun _ _ => rfl) : ((chBiprod Z0 Z0).obj 0).Carrier →+ Int).toIntLinearMap

def βZ : ((chBiprod Z0 Z0).obj 0).Carrier →ₗ[ℤ] Int :=
  (AddMonoidHom.mk' (fun p : ((chBiprod Z0 Z0).obj 0).Carrier => p.2)
    (fun _ _ => rfl) : ((chBiprod Z0 Z0).obj 0).Carrier →+ Int).toIntLinearMap

def φZ :=
  TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ αZ βZ)

theorem ce_T2_tmul (X : ChainCpx) (n : Nat) (a b : (X.obj n).Carrier) :
    @Eq (((chBiprod X X).obj n).Carrier ⊗[ℤ] ((chBiprod X X).obj n).Carrier)
    (((chCrossEffectIdem T2 X X).f n).toFun (pairIn X n a 0 ⊗ₜ[ℤ] pairIn X n 0 b))
    (pairIn X n a 0 ⊗ₜ[ℤ] pairIn X n 0 b) := by
  rw [ce_T2_apply]
  simp only [TensorProduct.map_tmul, inlfst_r, inrsnd_l, TensorProduct.tmul_zero,
    TensorProduct.zero_tmul, add_zero, neg_zero]

theorem T2_ce : chCrossEffectIdem T2 Z0 Z0 ≠ chainZero _ _ := by
  intro h
  have h1 := ce_T2_tmul Z0 0 (1 : Int) (1 : Int)
  rw [h] at h1
  have h1' : (pairIn Z0 0 (1 : Int) 0 ⊗ₜ[ℤ] pairIn Z0 0 0 (1 : Int)) = 0 := h1.symm
  have h2 := congrArg φZ h1'
  rw [map_zero, φZ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at h2
  have ha : αZ (pairIn Z0 0 (1 : Int) 0) = 1 := rfl
  have hb : βZ (pairIn Z0 0 0 (1 : Int)) = 1 := rfl
  rw [ha, hb] at h2
  norm_num at h2

end OMA.P_mo_313189

open OMA.P_mo_313189 in
theorem OMA.solution : type_of% @OMA.S_mo_313189.main := by
  refine ⟨fun C D F => ⟨fun X Y => ?_, ?_⟩, part2, ?_,
    ⟨T2, zeroAsm T2, T2_ce, fun X n => ⟨T2_jm X n, G1zero T2 X n⟩⟩,
    ⟨idF, zeroAsm idF, ce_id, fun X n => jm_id idF X n (ce_id X X), part4c, G1zero idF Z0 0⟩⟩
  · intro e p₁ p₂
    have h11 : D.comp p₁ p₁ = p₁ := by
      simp only [p₁, ← F.map_comp, C.comp_assoc, fst_inl']
    have h12 : D.comp p₁ p₂ = 0 := by
      simp only [p₁, p₂, ← F.map_comp, C.comp_assoc, fst_inr', comp_zero', fmap0]
    have h21 : D.comp p₂ p₁ = 0 := by
      simp only [p₁, p₂, ← F.map_comp, C.comp_assoc, snd_inl', comp_zero', fmap0]
    have h22 : D.comp p₂ p₂ = p₂ := by
      simp only [p₂, ← F.map_comp, C.comp_assoc, snd_inr']
    have he : e = D.id _ + -(p₁ + p₂) := rfl
    rw [he]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [cal, car, comp_neg', neg_comp', D.id_comp, D.comp_id, h11, h12, h21, h22,
        zero_def] <;> abel
  · constructor
    · intro hadd X Y
      have h := hadd (C.comp (C.inl X Y) (C.fst X Y)) (C.comp (C.inr X Y) (C.snd X Y))
      rw [C.biprod_id, F.map_id] at h
      simp only [crossEffectIdem]
      rw [← h]
      simp
    · intro he
      show ∀ {X Y : C.Obj} (f g : (C.Hom X Y).Carrier), _
      intro X Y f g
      have h0 := he Y Y
      simp only [crossEffectIdem, add_def, neg_def, zero_def] at h0
      have hs := (add_neg_eq_zero.mp h0).symm
      have hA : F.map (C.fst Y Y + C.snd Y Y) = F.map (C.fst Y Y) + F.map (C.snd Y Y) := by
        rw [← D.comp_id (F.map (C.fst Y Y + C.snd Y Y)), ← hs, car, ← F.map_comp, ← F.map_comp]
        simp only [cal, fst_inl', fst_inr', snd_inl', snd_inr', add_zero, zero_add]
      have hB : F.map (C.comp (C.inl Y Y) f + C.comp (C.inr Y Y) g) =
          F.map (C.comp (C.inl Y Y) f) + F.map (C.comp (C.inr Y Y) g) := by
        rw [← D.id_comp (F.map (C.comp (C.inl Y Y) f + C.comp (C.inr Y Y) g)), ← hs, cal,
          ← F.map_comp, ← F.map_comp]
        simp only [C.comp_assoc, car, fst_inl', fst_inr', snd_inl', snd_inr', add_zero, zero_add,
          comp_zero', zero_comp']
      have hC : f + g = C.comp (C.fst Y Y + C.snd Y Y)
          (C.comp (C.inl Y Y) f + C.comp (C.inr Y Y) g) := by
        simp only [cal, car, fst_inl', fst_inr', snd_inl', snd_inr', add_zero, zero_add]
      show F.map ((C.Hom X Y).add f g) = (D.Hom (F.obj X) (F.obj Y)).add (F.map f) (F.map g)
      rw [add_def, add_def, hC, F.map_comp, hA, hB]
      simp only [cal, car, ← F.map_comp, C.comp_assoc, fst_inl', fst_inr', snd_inl', snd_inr',
        fmap0, add_zero, zero_add]
  · intro F A hce hb X n
    exact ⟨jm_id F X n (hce X X), fun k => iter_bij k _ (hb _) n⟩
