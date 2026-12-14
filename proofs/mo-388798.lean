import OMAStatements.S_mo_388798

open OMA.S_mo_388798

namespace OMA.P_mo_388798

section AlgHelpers

lemma mod_add_left_cancel {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A)
    {x y z : M.carrier} (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg x) x, M.add_neg_cancel,
      M.zero_add, M.zero_add] at h1
  exact h1

lemma mod_add_right_cancel {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A)
    {x y z : M.carrier} (h : M.add x z = M.add y z) : x = y := by
  rw [M.add_comm x z, M.add_comm y z] at h
  exact mod_add_left_cancel M h

lemma mod_eq_neg_of_add_eq_zero {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A)
    {x y : M.carrier} (h : M.add x y = M.zero) : y = M.neg x := by
  exact mod_add_left_cancel M (h.trans (M.add_neg_cancel x).symm)

lemma mod_neg_zero {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A) :
    M.neg M.zero = M.zero :=
  (mod_eq_neg_of_add_eq_zero M (M.zero_add M.zero)).symm

lemma mod_neg_neg {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A) (x : M.carrier) :
    M.neg (M.neg x) = x := by
  have h : M.add (M.neg x) x = M.zero := by rw [M.add_comm, M.add_neg_cancel]
  exact (mod_eq_neg_of_add_eq_zero M h).symm

lemma mod_neg_add {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc y, M.add_comm y, M.add_assoc (M.neg x),
        M.add_neg_cancel, M.add_zero, M.add_neg_cancel]
  exact (mod_eq_neg_of_add_eq_zero M h).symm

lemma mod_smul_zero {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A) (c : k) :
    M.smul c M.zero = M.zero := by
  have h := M.smul_add c M.zero M.zero
  rw [M.add_zero] at h
  exact mod_add_left_cancel M (h.symm.trans (M.add_zero _).symm)

lemma mod_act_zero_left {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A) (r : A.carrier) :
    M.act M.zero r = M.zero := by
  have h := M.act_add M.zero M.zero r
  rw [M.add_zero] at h
  exact mod_add_left_cancel M (h.symm.trans (M.add_zero _).symm)

lemma mod_sub_eq_zero_iff {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A)
    (x y : M.carrier) : M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => M.add z y) h
    rw [M.add_assoc, M.add_comm (M.neg y) y, M.add_neg_cancel, M.add_zero, M.zero_add] at h1
    exact h1
  · intro h
    rw [h, M.add_neg_cancel]

lemma mod_add_add_swap {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A)
    (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

lemma mod_add_add_neg_cancel {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A)
    (a b c : M.carrier) :
    M.add (M.add a (M.neg b)) (M.add b c) = M.add a c := by
  rw [M.add_assoc, ← M.add_assoc (M.neg b) b c, M.add_comm (M.neg b) b,
      M.add_neg_cancel, M.zero_add]

lemma mod_add_neg_cancel_right {k : Type} [CommRing k] {A : KAlg k} (M : RightMod k A)
    (a b : M.carrier) :
    M.add (M.add a b) (M.neg b) = a := by
  rw [M.add_assoc, M.add_neg_cancel, M.add_zero]

lemma hom_ext {k : Type} [CommRing k] {A : KAlg k} {M N : RightMod k A}
    {f g : RightModHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr 1
  funext x
  exact h x

lemma hom_map_zero {k : Type} [CommRing k] {A : KAlg k} {M N : RightMod k A}
    (f : RightModHom M N) : f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.add_zero] at h
  exact mod_add_left_cancel N (h.symm.trans (N.add_zero _).symm)

lemma hom_map_neg {k : Type} [CommRing k] {A : KAlg k} {M N : RightMod k A}
    (f : RightModHom M N) (x : M.carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h := f.map_add x (M.neg x)
  rw [M.add_neg_cancel, hom_map_zero] at h
  exact mod_eq_neg_of_add_eq_zero N h.symm

lemma alg_add_left_cancel {k : Type} [CommRing k] (A : KAlg k)
    {x y z : A.carrier} (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_comm (A.neg x) x, A.add_neg_cancel,
      A.zero_add, A.zero_add] at h1
  exact h1

lemma alg_smul_zero {k : Type} [CommRing k] (A : KAlg k) (c : k) :
    A.smul c A.zero = A.zero := by
  have h := A.smul_add c A.zero A.zero
  rw [A.add_zero] at h
  exact alg_add_left_cancel A (h.symm.trans (A.add_zero _).symm)

lemma alg_neg_smul {k : Type} [CommRing k] (A : KAlg k) (c : k) (r : A.carrier) :
    A.smul (-c) r = A.neg (A.smul c r) := by
  have h0 : A.smul (0 : k) r = A.zero := by
    have h1 := A.add_smul (0 : k) 0 r
    rw [_root_.add_zero] at h1
    exact alg_add_left_cancel A (h1.symm.trans (A.add_zero _).symm)
  have h := A.add_smul c (-c) r
  rw [_root_.add_neg_cancel, h0] at h
  exact alg_add_left_cancel A (h.symm.trans (A.add_neg_cancel _).symm)

lemma aug_map_neg {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (r : A.carrier) : aug.eps (A.neg r) = -aug.eps r := by
  have h : aug.eps r + aug.eps (A.neg r) = 0 := by
    rw [← aug.map_add, A.add_neg_cancel, aug.map_zero]
  have h1 := congrArg (fun z => (-aug.eps r) + z) h
  rw [← _root_.add_assoc, _root_.add_comm (-aug.eps r) (aug.eps r),
      _root_.add_neg_cancel, _root_.zero_add, _root_.add_zero] at h1
  exact h1

end AlgHelpers

section Part1

def preTensorPsi {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    PreTensor k (homFromSimple aug M).carrier → (homFromSimple aug M).carrier
  | .zero => (homFromSimple aug M).zero
  | .pure v c => (homFromSimple aug M).smul c v
  | .add x y => (homFromSimple aug M).add (preTensorPsi aug M x) (preTensorPsi aug M y)
  | .neg x => (homFromSimple aug M).neg (preTensorPsi aug M x)

def psiModHom {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    RightModHom (tensorSimpleMod aug M) (homFromSimple aug M) where
  toFun := Quot.lift (preTensorPsi aug M) (fun _ _ h => by
    let H := homFromSimple aug M
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 => exact congrArg₂ H.add ih1 ih2
    | neg_congr _ ih => exact congrArg H.neg ih
    | add_assoc _ _ _ => exact H.add_assoc _ _ _
    | zero_add _ => exact H.zero_add _
    | add_zero _ => exact H.add_zero _
    | add_comm _ _ => exact H.add_comm _ _
    | add_neg_cancel _ => exact H.add_neg_cancel _
    | pure_add_left v1 v2 c => exact H.smul_add c v1 v2
    | pure_add_right v c1 c2 => exact H.add_smul c1 c2 v
    | pure_smul c v d =>
      change H.smul d (H.smul c v) = H.smul (c * d) v
      rw [← H.mul_smul, _root_.mul_comm d c])
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    rfl
  map_smul := fun c x => by
    let H := homFromSimple aug M
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => exact (mod_smul_zero H c).symm
    | pure v d =>
      change H.smul (c * d) v = H.smul c (H.smul d v)
      exact H.mul_smul c d v
    | add u w ihu ihw =>
      exact (congrArg₂ H.add ihu ihw).trans (H.smul_add c _ _).symm
    | neg u ihu =>
      refine (congrArg H.neg ihu).trans ?_
      have h0 : H.add (H.smul c (preTensorPsi aug M u)) (H.smul c (H.neg (preTensorPsi aug M u))) = H.zero := by
        rw [← H.smul_add, H.add_neg_cancel, mod_smul_zero]
      exact (mod_eq_neg_of_add_eq_zero H h0).symm
  map_act := fun x r => by
    let H := homFromSimple aug M
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => exact (mod_act_zero_left H r).symm
    | pure v d =>
      apply hom_ext
      intro (y : k)
      change M.smul (d * aug.eps r) (v.toFun y) = M.smul d (v.toFun (aug.eps r * y))
      have hsm : v.toFun (aug.eps r * y) = M.smul (aug.eps r) (v.toFun y) := v.map_smul (aug.eps r) y
      rw [hsm, ← M.mul_smul]
    | add u w ihu ihw =>
      exact (congrArg₂ H.add ihu ihw).trans (H.act_add _ _ r).symm
    | neg u ihu =>
      refine (congrArg H.neg ihu).trans ?_
      have h0 : H.add (H.act (preTensorPsi aug M u) r) (H.act (H.neg (preTensorPsi aug M u)) r) = H.zero := by
        rw [← H.act_add, H.add_neg_cancel, mod_act_zero_left]
      exact (mod_eq_neg_of_add_eq_zero H h0).symm

def psiInvModHom {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    RightModHom (homFromSimple aug M) (tensorSimpleMod aug M) where
  toFun := fun v => Quot.mk _ (.pure v 1)
  map_add := fun v1 v2 => Quot.sound (.pure_add_left v1 v2 1)
  map_smul := fun c v => Quot.sound (.pure_smul c v 1)
  map_act := fun v r => by
    have hv : (homFromSimple aug M).act v r = (homFromSimple aug M).smul (aug.eps r) v := by
      apply hom_ext
      intro x
      exact v.map_smul (aug.eps r) x
    change Quot.mk (TensorRel aug M) (.pure ((homFromSimple aug M).act v r) 1) =
      Quot.mk (TensorRel aug M) (.pure v (1 * aug.eps r))
    rw [hv, _root_.one_mul]
    have h1 := Quot.sound (TensorRel.pure_smul (aug := aug) (M := M) (aug.eps r) v 1)
    rw [_root_.mul_one] at h1
    exact h1

lemma psi_left_inv {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) (q : (tensorSimpleMod aug M).carrier) :
    (psiInvModHom aug M).toFun ((psiModHom aug M).toFun q) = q := by
  let T := tensorSimpleMod aug M
  induction q using Quot.ind with | _ a =>
  induction a with
  | zero =>
    have hadd := (psiInvModHom aug M).map_add (homFromSimple aug M).zero (homFromSimple aug M).zero
    rw [(homFromSimple aug M).add_zero] at hadd
    exact mod_add_left_cancel T (hadd.symm.trans (T.add_zero _).symm)
  | pure v d =>
    change Quot.mk (TensorRel aug M) (.pure ((homFromSimple aug M).smul d v) 1) =
      Quot.mk (TensorRel aug M) (.pure v d)
    have h := Quot.sound (TensorRel.pure_smul (aug := aug) (M := M) d v 1)
    rw [_root_.mul_one] at h
    exact h
  | add u w ihu ihw =>
    change (psiInvModHom aug M).toFun ((homFromSimple aug M).add
        ((psiModHom aug M).toFun (Quot.mk _ u)) ((psiModHom aug M).toFun (Quot.mk _ w))) =
      T.add (Quot.mk _ u) (Quot.mk _ w)
    rw [(psiInvModHom aug M).map_add, ihu, ihw]
  | neg u ihu =>
    change (psiInvModHom aug M).toFun ((homFromSimple aug M).neg
        ((psiModHom aug M).toFun (Quot.mk _ u))) =
      T.neg (Quot.mk _ u)
    rw [hom_map_neg (psiInvModHom aug M), ihu]

lemma psi_right_inv {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) (v : (homFromSimple aug M).carrier) :
    (psiModHom aug M).toFun ((psiInvModHom aug M).toFun v) = v :=
  (homFromSimple aug M).one_smul v

def psiIso {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainIso (tensorSimpleComplex aug F) (homSimpleComplex aug F) where
  toMap :=
    { f := fun n => psiModHom aug (F.obj n)
      comm := fun n q => by
        let H := homFromSimple aug (F.obj (n + 1))
        induction q using Quot.ind with | _ a =>
        induction a with
        | zero =>
          exact (hom_map_zero (homFromSimpleMap aug (F.d n))).symm
        | pure v d =>
          apply hom_ext
          intro (x : k)
          change (F.obj (n + 1)).smul d ((F.d n).toFun (v.toFun x)) =
            (F.d n).toFun ((F.obj n).smul d (v.toFun x))
          exact ((F.d n).map_smul d (v.toFun x)).symm
        | add u w ihu ihw =>
          let qu : (tensorSimpleMod aug (F.obj n)).carrier := Quot.mk _ u
          let qw : (tensorSimpleMod aug (F.obj n)).carrier := Quot.mk _ w
          have ihu' : (psiModHom aug (F.obj (n + 1))).toFun ((tensorSimpleMap aug (F.d n)).toFun qu) =
              (homFromSimpleMap aug (F.d n)).toFun ((psiModHom aug (F.obj n)).toFun qu) := ihu
          have ihw' : (psiModHom aug (F.obj (n + 1))).toFun ((tensorSimpleMap aug (F.d n)).toFun qw) =
              (homFromSimpleMap aug (F.d n)).toFun ((psiModHom aug (F.obj n)).toFun qw) := ihw
          change (psiModHom aug (F.obj (n + 1))).toFun
              ((tensorSimpleMap aug (F.d n)).toFun ((tensorSimpleMod aug (F.obj n)).add qu qw)) =
            (homFromSimpleMap aug (F.d n)).toFun
              ((psiModHom aug (F.obj n)).toFun ((tensorSimpleMod aug (F.obj n)).add qu qw))
          rw [(tensorSimpleMap aug (F.d n)).map_add, (psiModHom aug (F.obj (n + 1))).map_add,
              (psiModHom aug (F.obj n)).map_add, (homFromSimpleMap aug (F.d n)).map_add, ihu', ihw']
        | neg u ihu =>
          let qu : (tensorSimpleMod aug (F.obj n)).carrier := Quot.mk _ u
          have ihu' : (psiModHom aug (F.obj (n + 1))).toFun ((tensorSimpleMap aug (F.d n)).toFun qu) =
              (homFromSimpleMap aug (F.d n)).toFun ((psiModHom aug (F.obj n)).toFun qu) := ihu
          change (psiModHom aug (F.obj (n + 1))).toFun
              ((tensorSimpleMap aug (F.d n)).toFun ((tensorSimpleMod aug (F.obj n)).neg qu)) =
            (homFromSimpleMap aug (F.d n)).toFun
              ((psiModHom aug (F.obj n)).toFun ((tensorSimpleMod aug (F.obj n)).neg qu))
          rw [hom_map_neg (tensorSimpleMap aug (F.d n)) qu,
              hom_map_neg (psiModHom aug (F.obj (n + 1))),
              hom_map_neg (psiModHom aug (F.obj n)) qu,
              hom_map_neg (homFromSimpleMap aug (F.d n)), ihu'] }
  invMap :=
    { f := fun n => psiInvModHom aug (F.obj n)
      comm := fun _ _ => rfl }
  left_inv := fun n q => psi_left_inv aug (F.obj n) q
  right_inv := fun n v => psi_right_inv aug (F.obj n) v

def alphaModHom {k : Type} [CommRing k] (A : KAlg k) (M : RightMod k A) :
    RightModHom (homFromReg A M) M where
  toFun := fun φ => φ.toFun A.one
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun φ r => by
    change φ.toFun (A.mul r A.one) = M.act (φ.toFun A.one) r
    rw [A.mul_one]
    have h := φ.map_act A.one r
    change φ.toFun (A.mul A.one r) = M.act (φ.toFun A.one) r at h
    rw [A.one_mul] at h
    exact h

def alphaInvModHom {k : Type} [CommRing k] (A : KAlg k) (M : RightMod k A) :
    RightModHom M (homFromReg A M) where
  toFun := fun m =>
    { toFun := fun r => M.act m r
      map_add := M.add_act m
      map_smul := fun c r => M.act_smul_right c m r
      map_act := M.act_mul m }
  map_add := fun m1 m2 => by apply hom_ext; intro r; exact M.act_add m1 m2 r
  map_smul := fun c m => by apply hom_ext; intro r; exact M.act_smul_left c m r
  map_act := fun m r => by apply hom_ext; intro x; exact (M.act_mul m r x).symm

def alphaIso {k : Type} [CommRing k] (A : KAlg k) (F : CochainComplex k A) :
    CochainIso (homRegComplex A F) F where
  toMap :=
    { f := fun n => alphaModHom A (F.obj n)
      comm := fun _ _ => rfl }
  invMap :=
    { f := fun n => alphaInvModHom A (F.obj n)
      comm := fun n m => by
        apply hom_ext
        intro r
        exact ((F.d n).map_act m r).symm }
  left_inv := fun n (φ : RightModHom (regRightMod A) (F.obj n)) => by
    apply hom_ext
    intro (r : A.carrier)
    change (F.obj n).act (φ.toFun A.one) r = φ.toFun r
    have h := φ.map_act A.one r
    change φ.toFun (A.mul A.one r) = (F.obj n).act (φ.toFun A.one) r at h
    rw [A.one_mul] at h
    exact h.symm
  right_inv := fun n m => (F.obj n).act_one m

lemma alpha_eps_psi_eq_eval {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A)
    (n : Int) (q : (tensorSimpleMod aug (F.obj n)).carrier) :
    ((alphaIso A F).toMap.f n).toFun
      (((epsPullComplexMap aug F).f n).toFun (((psiIso aug F).toMap.f n).toFun q)) =
    ((evalComplexMap aug F).f n).toFun q := by
  induction q using Quot.ind with | _ a =>
  induction a with
  | zero => rfl
  | pure v d =>
    let v' : RightModHom (augSimpleMod aug) (F.obj n) := v
    change (F.obj n).smul d (v'.toFun (aug.eps A.one)) = v'.toFun d
    rw [aug.map_one]
    have h := v'.map_smul d (1 : k)
    change v'.toFun (d * (1 : k)) = (F.obj n).smul d (v'.toFun (1 : k)) at h
    rw [_root_.mul_one] at h
    exact h.symm
  | add u w ihu ihw =>
    exact congrArg₂ (F.obj n).add ihu ihw
  | neg u ihu =>
    exact congrArg (F.obj n).neg ihu

def coneIsoOfSquare {k : Type} [CommRing k] {A : KAlg k}
    {C C' D D' : CochainComplex k A}
    {f : CochainMap C D} {f' : CochainMap C' D'}
    (ψ : CochainIso C C') (α : CochainIso D' D)
    (hsq : ∀ (n : Int) (q : (C.obj n).carrier),
      ((α.toMap.f n).toFun (((f'.f n).toFun ((ψ.toMap.f n).toFun q))) = (f.f n).toFun q)) :
    CochainIso (mappingCone f) (mappingCone f') where
  toMap :=
    { f := fun n =>
        { toFun := fun p => ((ψ.toMap.f (n + 1)).toFun p.1, (α.invMap.f n).toFun p.2)
          map_add := fun p q => Prod.ext
            ((ψ.toMap.f (n + 1)).map_add p.1 q.1) ((α.invMap.f n).map_add p.2 q.2)
          map_smul := fun c p => Prod.ext
            ((ψ.toMap.f (n + 1)).map_smul c p.1) ((α.invMap.f n).map_smul c p.2)
          map_act := fun p r => Prod.ext
            ((ψ.toMap.f (n + 1)).map_act p.1 r) ((α.invMap.f n).map_act p.2 r) }
      comm := fun n p => by
        apply Prod.ext
        · change (ψ.toMap.f (n + 1 + 1)).toFun ((C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun p.1)) =
            (C'.obj (n + 1 + 1)).neg ((C'.d (n + 1)).toFun ((ψ.toMap.f (n + 1)).toFun p.1))
          rw [hom_map_neg (ψ.toMap.f (n + 1 + 1)), ψ.toMap.comm (n + 1) p.1]
        · change (α.invMap.f (n + 1)).toFun ((D.obj (n + 1)).add ((f.f (n + 1)).toFun p.1) ((D.d n).toFun p.2)) =
            (D'.obj (n + 1)).add ((f'.f (n + 1)).toFun ((ψ.toMap.f (n + 1)).toFun p.1))
              ((D'.d n).toFun ((α.invMap.f n).toFun p.2))
          rw [(α.invMap.f (n + 1)).map_add, ← hsq (n + 1) p.1, α.left_inv, α.invMap.comm] }
  invMap :=
    { f := fun n =>
        { toFun := fun p => ((ψ.invMap.f (n + 1)).toFun p.1, (α.toMap.f n).toFun p.2)
          map_add := fun p q => Prod.ext
            ((ψ.invMap.f (n + 1)).map_add p.1 q.1) ((α.toMap.f n).map_add p.2 q.2)
          map_smul := fun c p => Prod.ext
            ((ψ.invMap.f (n + 1)).map_smul c p.1) ((α.toMap.f n).map_smul c p.2)
          map_act := fun p r => Prod.ext
            ((ψ.invMap.f (n + 1)).map_act p.1 r) ((α.toMap.f n).map_act p.2 r) }
      comm := fun n p => by
        apply Prod.ext
        · change (ψ.invMap.f (n + 1 + 1)).toFun ((C'.obj (n + 1 + 1)).neg ((C'.d (n + 1)).toFun p.1)) =
            (C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun ((ψ.invMap.f (n + 1)).toFun p.1))
          rw [hom_map_neg (ψ.invMap.f (n + 1 + 1)), ψ.invMap.comm (n + 1) p.1]
        · change (α.toMap.f (n + 1)).toFun ((D'.obj (n + 1)).add ((f'.f (n + 1)).toFun p.1) ((D'.d n).toFun p.2)) =
            (D.obj (n + 1)).add ((f.f (n + 1)).toFun ((ψ.invMap.f (n + 1)).toFun p.1))
              ((D.d n).toFun ((α.toMap.f n).toFun p.2))
          rw [(α.toMap.f (n + 1)).map_add, ← hsq (n + 1) ((ψ.invMap.f (n + 1)).toFun p.1),
              ψ.right_inv, α.toMap.comm] }
  left_inv := fun n p => Prod.ext (ψ.left_inv (n + 1) p.1) (α.right_inv n p.2)
  right_inv := fun n p => Prod.ext (ψ.right_inv (n + 1) p.1) (α.left_inv n p.2)

def gammaIso {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainIso (sphericalTwist aug F) (mappingCone (epsPullComplexMap aug F)) :=
  coneIsoOfSquare (psiIso aug F) (alphaIso A F) (alpha_eps_psi_eq_eval aug F)

lemma gamma_coneIn2 {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) (n : Int) (b : (F.obj n).carrier) :
    ((gammaIso aug F).toMap.f n).toFun (((coneIn2 (evalComplexMap aug F)).f n).toFun b) =
    ((coneIn2 (epsPullComplexMap aug F)).f n).toFun (((alphaIso A F).invMap.f n).toFun b) := by
  apply Prod.ext
  · exact hom_map_zero ((psiIso aug F).toMap.f (n + 1))
  · rfl

end Part1

section Part2And3

def thetaMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainMap (sphericalTwist aug F) (homIdealComplex aug F) where
  f := fun n =>
    { toFun := fun p => ((iotaPullHom aug (F.obj n)).toFun (((alphaIso A F).invMap.f n).toFun p.2))
      map_add := fun p q => by
        apply hom_ext; intro x; exact (F.obj n).act_add p.2 q.2 x.val
      map_smul := fun c p => by
        apply hom_ext; intro x; exact (F.obj n).act_smul_left c p.2 x.val
      map_act := fun p r => by
        apply hom_ext; intro x; exact ((F.obj n).act_mul p.2 r x.val).symm }
  comm := fun n p => by
    apply hom_ext
    intro x
    change (F.obj (n + 1)).act
        ((F.obj (n + 1)).add (((evalComplexMap aug F).f (n + 1)).toFun p.1) ((F.d n).toFun p.2)) x.val =
      (F.d n).toFun ((F.obj n).act p.2 x.val)
    have hev : (F.obj (n + 1)).act (((evalComplexMap aug F).f (n + 1)).toFun p.1) x.val =
        (F.obj (n + 1)).zero := by
      have hev0 := ((evalComplexMap aug F).f (n + 1)).map_act p.1 x.val
      rw [← hev0]
      have hact : (tensorSimpleMod aug (F.obj (n + 1))).act p.1 x.val =
          (tensorSimpleMod aug (F.obj (n + 1))).zero := by
        induction p.1 using Quot.ind with | _ a =>
        induction a with
        | zero => rfl
        | pure v d =>
          change Quot.mk (TensorRel aug (F.obj (n + 1))) (.pure v (d * aug.eps x.val)) =
            Quot.mk (TensorRel aug (F.obj (n + 1))) .zero
          rw [x.property, MulZeroClass.mul_zero]
          let T := tensorSimpleMod aug (F.obj (n + 1))
          have hadd := Quot.sound (TensorRel.pure_add_right (aug := aug) (M := F.obj (n + 1)) v (0 : k) 0)
          rw [_root_.add_zero] at hadd
          have hadd' : T.add (Quot.mk (TensorRel aug (F.obj (n + 1))) (.pure v (0 : k)))
              (Quot.mk (TensorRel aug (F.obj (n + 1))) (.pure v (0 : k))) =
              T.add (Quot.mk (TensorRel aug (F.obj (n + 1))) (.pure v (0 : k))) T.zero :=
            hadd.symm.trans (T.add_zero _).symm
          exact mod_add_left_cancel T hadd'
        | add u w ihu ihw =>
          exact (congrArg₂ (tensorSimpleMod aug (F.obj (n + 1))).add ihu ihw).trans
            ((tensorSimpleMod aug (F.obj (n + 1))).add_zero _)
        | neg u ihu =>
          exact (congrArg (tensorSimpleMod aug (F.obj (n + 1))).neg ihu).trans
            (mod_neg_zero (tensorSimpleMod aug (F.obj (n + 1))))
      change ((evalComplexMap aug F).f (n + 1)).toFun ((tensorSimpleMod aug (F.obj (n + 1))).act p.1 x.val) =
        (F.obj (n + 1)).zero
      rw [hact]
      exact hom_map_zero ((evalComplexMap aug F).f (n + 1))
    rw [(F.obj (n + 1)).act_add, hev, (F.obj (n + 1)).zero_add, (F.d n).map_act]

lemma theta_natural {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F G : CochainComplex k A) (g : CochainMap F G)
    (n : Int) (p : ((sphericalTwist aug F).obj n).carrier) :
    ((thetaMap aug G).f n).toFun (((sphericalTwistMap aug g).f n).toFun p) =
    ((homIdealComplexMap aug g).f n).toFun (((thetaMap aug F).f n).toFun p) := by
  apply hom_ext
  intro x
  exact ((g.f n).map_act p.2 x.val).symm

end Part2And3

section CohomologyHelpers

lemma cohomRel_refl {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (x : Cocycle C n) :
    CohomRel C n x x := by
  refine ⟨(C.obj (n - 1)).zero, ?_⟩
  rw [(C.obj n).add_neg_cancel, hom_map_zero (C.d (n - 1))]
  have hgen : ∀ (m : Int) (heq : m = n),
      (C.obj n).zero = cast (congrArg (fun j => (C.obj j).carrier) heq) (C.obj m).zero := by
    intro m heq; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1)

lemma cohomRel_symm {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) {x y : Cocycle C n}
    (h : CohomRel C n x y) : CohomRel C n y x := by
  rcases h with ⟨z, hz⟩
  refine ⟨(C.obj (n - 1)).neg z, ?_⟩
  have hneg : (C.obj n).add y.val ((C.obj n).neg x.val) =
      (C.obj n).neg ((C.obj n).add x.val ((C.obj n).neg y.val)) := by
    rw [mod_neg_add, mod_neg_neg, (C.obj n).add_comm]
  rw [hneg, hz, hom_map_neg (C.d (n - 1))]
  have hgen : ∀ (m : Int) (heq : m = n) (w : (C.obj m).carrier),
      (C.obj n).neg (cast (congrArg (fun j => (C.obj j).carrier) heq) w) =
        cast (congrArg (fun j => (C.obj j).carrier) heq) ((C.obj m).neg w) := by
    intro m heq w; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1) ((C.d (n - 1)).toFun z)

lemma cohomRel_trans {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) {x y z : Cocycle C n}
    (h1 : CohomRel C n x y) (h2 : CohomRel C n y z) : CohomRel C n x z := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨(C.obj (n - 1)).add u v, ?_⟩
  have hsum : (C.obj n).add x.val ((C.obj n).neg z.val) =
      (C.obj n).add ((C.obj n).add x.val ((C.obj n).neg y.val))
        ((C.obj n).add y.val ((C.obj n).neg z.val)) :=
    (mod_add_add_neg_cancel (C.obj n) x.val y.val ((C.obj n).neg z.val)).symm
  rw [hsum, hu, hv, (C.d (n - 1)).map_add]
  have hgen : ∀ (m : Int) (heq : m = n) (w1 w2 : (C.obj m).carrier),
      (C.obj n).add (cast (congrArg (fun j => (C.obj j).carrier) heq) w1)
        (cast (congrArg (fun j => (C.obj j).carrier) heq) w2) =
      cast (congrArg (fun j => (C.obj j).carrier) heq) ((C.obj m).add w1 w2) := by
    intro m heq w1 w2; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1) ((C.d (n - 1)).toFun u) ((C.d (n - 1)).toFun v)

lemma cohomRel_exact {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) {x y : Cocycle C n}
    (h : (Quot.mk (CohomRel C n) x : Cohomology C n) = Quot.mk (CohomRel C n) y) :
    CohomRel C n x y := by
  let P : Cohomology C n → Prop := Quot.lift (fun w => CohomRel C n x w)
    (fun a b hab => propext ⟨fun ha => cohomRel_trans C n ha hab,
      fun hb => cohomRel_trans C n hb (cohomRel_symm C n hab)⟩)
  have px : P (Quot.mk (CohomRel C n) x) := cohomRel_refl C n x
  rw [h] at px
  exact px

lemma cohomologyMap_comp {k : Type} [CommRing k] {A : KAlg k}
    {C D E : CochainComplex k A} (g : CochainMap D E) (f : CochainMap C D) (n : Int)
    (x : Cohomology C n) :
    cohomologyMap g n (cohomologyMap f n x) =
    cohomologyMap
      { f := fun m =>
          { toFun := fun a => (g.f m).toFun ((f.f m).toFun a)
            map_add := fun a b => by rw [(f.f m).map_add, (g.f m).map_add]
            map_smul := fun c a => by rw [(f.f m).map_smul, (g.f m).map_smul]
            map_act := fun a r => by rw [(f.f m).map_act, (g.f m).map_act] }
        comm := fun m a => by
          change (g.f (m + 1)).toFun ((f.f (m + 1)).toFun ((C.d m).toFun a)) =
            (E.d m).toFun ((g.f m).toFun ((f.f m).toFun a))
          rw [f.comm, g.comm] } n x := by
  induction x using Quot.ind with | _ a =>
  rfl

lemma cohomologyMap_id_eq {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f g : CochainMap C D)
    (hfg : ∀ (n : Int) (a : (C.obj n).carrier), (f.f n).toFun a = (g.f n).toFun a)
    (n : Int) (x : Cohomology C n) :
    cohomologyMap f n x = cohomologyMap g n x := by
  induction x using Quot.ind with | _ a =>
  change Quot.mk (CohomRel D n) ⟨(f.f n).toFun a.val, _⟩ =
    Quot.mk (CohomRel D n) ⟨(g.f n).toFun a.val, _⟩
  congr 1
  apply Subtype.ext
  exact hfg n a.val

lemma cohom_iso_bijective {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (iso : CochainIso C D) (n : Int) :
    Function.Injective (cohomologyMap iso.toMap n) ∧
    Function.Surjective (cohomologyMap iso.toMap n) := by
  have hleft : ∀ x : Cohomology C n,
      cohomologyMap iso.invMap n (cohomologyMap iso.toMap n x) = x := by
    intro x
    induction x using Quot.ind with | _ a =>
    change Quot.mk (CohomRel C n) ⟨(iso.invMap.f n).toFun ((iso.toMap.f n).toFun a.val), _⟩ =
      Quot.mk (CohomRel C n) a
    congr 1; apply Subtype.ext; exact iso.left_inv n a.val
  have hright : ∀ y : Cohomology D n,
      cohomologyMap iso.toMap n (cohomologyMap iso.invMap n y) = y := by
    intro y
    induction y using Quot.ind with | _ b =>
    change Quot.mk (CohomRel D n) ⟨(iso.toMap.f n).toFun ((iso.invMap.f n).toFun b.val), _⟩ =
      Quot.mk (CohomRel D n) b
    congr 1; apply Subtype.ext; exact iso.right_inv n b.val
  exact ⟨fun x1 x2 hx => by rw [← hleft x1, ← hleft x2, hx],
         fun y => ⟨cohomologyMap iso.invMap n y, hright y⟩⟩

lemma cast_d_sq {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) {m n : Int} (heq : m + 1 = n) (z : (C.obj m).carrier) :
    (C.d n).toFun (cast (congrArg (fun j => (C.obj j).carrier) heq) ((C.d m).toFun z)) =
    (C.obj (n + 1)).zero := by
  cases heq
  exact C.d_sq m z

lemma cast_obj_zero {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) {m n : Int} (heq : m = n) :
    cast (congrArg (fun j => (C.obj j).carrier) heq) (C.obj m).zero = (C.obj n).zero := by
  cases heq; rfl

lemma cast_obj_neg {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) {m n : Int} (heq : m = n) (x : (C.obj m).carrier) :
    cast (congrArg (fun j => (C.obj j).carrier) heq) ((C.obj m).neg x) =
    (C.obj n).neg (cast (congrArg (fun j => (C.obj j).carrier) heq) x) := by
  cases heq; rfl

lemma cone_d_transport {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D)
    {m n : Int} (heq : m + 1 = n)
    (a : (C.obj n).carrier) (b : (D.obj m).carrier) :
    let a' : (C.obj (m + 1)).carrier := cast (congrArg (fun j => (C.obj j).carrier) heq.symm) a
    cast (congrArg (fun j => ((mappingCone f).obj j).carrier) heq)
      (((mappingCone f).d m).toFun (a', b)) =
    ((C.obj (n + 1)).neg ((C.d n).toFun a),
     (D.obj n).add ((f.f n).toFun a)
       (cast (congrArg (fun j => (D.obj j).carrier) heq) ((D.d m).toFun b))) := by
  cases heq
  rfl

lemma cone_d_extract {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D)
    {m n : Int} (heq : m + 1 = n)
    (z : ((mappingCone f).obj m).carrier) :
    let a : (C.obj n).carrier := cast (congrArg (fun j => (C.obj j).carrier) heq) z.1
    cast (congrArg (fun j => ((mappingCone f).obj j).carrier) heq)
      (((mappingCone f).d m).toFun z) =
    ((C.obj (n + 1)).neg ((C.d n).toFun a),
     (D.obj n).add ((f.f n).toFun a)
       (cast (congrArg (fun j => (D.obj j).carrier) heq) ((D.d m).toFun z.2))) := by
  cases heq
  rfl

lemma shift_d_extract {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) {m n : Int} (heq : m + 1 = n)
    (z : ((shiftComplex C).obj m).carrier) :
    let a : (C.obj n).carrier := cast (congrArg (fun j => (C.obj j).carrier) heq) z
    cast (congrArg (fun j => ((shiftComplex C).obj j).carrier) heq)
      (((shiftComplex C).d m).toFun z) =
    (C.obj (n + 1)).neg ((C.d n).toFun a) := by
  cases heq
  rfl

end CohomologyHelpers

section ShortExactConeQuasiIso

def coneProjMap {k : Type} [CommRing k] {A : KAlg k}
    {C D E : CochainComplex k A}
    (f : CochainMap C D) (p : CochainMap D E)
    (hpf : ∀ (n : Int) (x : (C.obj n).carrier), (p.f n).toFun ((f.f n).toFun x) = (E.obj n).zero) :
    CochainMap (mappingCone f) E where
  f := fun n =>
    { toFun := fun q => (p.f n).toFun q.2
      map_add := fun x y => (p.f n).map_add x.2 y.2
      map_smul := fun c x => (p.f n).map_smul c x.2
      map_act := fun x r => (p.f n).map_act x.2 r }
  comm := fun n q => by
    change (p.f (n + 1)).toFun ((D.obj (n + 1)).add ((f.f (n + 1)).toFun q.1) ((D.d n).toFun q.2)) =
      (E.d n).toFun ((p.f n).toFun q.2)
    rw [(p.f (n + 1)).map_add, hpf (n + 1) q.1, (E.obj (n + 1)).zero_add, p.comm]

lemma coneProj_isQuasiIso {k : Type} [CommRing k] {A : KAlg k}
    {C D E : CochainComplex k A}
    (f : CochainMap C D) (p : CochainMap D E)
    (hf_inj : ∀ n : Int, Function.Injective (f.f n).toFun)
    (hp_surj : ∀ n : Int, Function.Surjective (p.f n).toFun)
    (hpf : ∀ (n : Int) (x : (C.obj n).carrier), (p.f n).toFun ((f.f n).toFun x) = (E.obj n).zero)
    (hexact : ∀ (n : Int) (y : (D.obj n).carrier),
      (p.f n).toFun y = (E.obj n).zero → ∃ x : (C.obj n).carrier, (f.f n).toFun x = y) :
    IsQuasiIso (coneProjMap f p hpf) := by
  intro n
  constructor
  · intro z1 z2 hz
    induction z1 using Quot.ind with | _ c1 =>
    induction z2 using Quot.ind with | _ c2 =>
    have hrel := cohomRel_exact E n hz
    rcases hrel with ⟨e', he'⟩
    rcases hp_surj (n - 1) e' with ⟨v', hv'⟩
    have hpdiff : (p.f n).toFun ((D.obj n).add
        ((D.obj n).add c1.val.2 ((D.obj n).neg c2.val.2))
        ((D.obj n).neg (cast (congrArg (fun j => (D.obj j).carrier) (Int.sub_add_cancel n 1))
          ((D.d (n - 1)).toFun v')))) = (E.obj n).zero := by
      have hcomm : (p.f n).toFun (cast (congrArg (fun j => (D.obj j).carrier) (Int.sub_add_cancel n 1))
          ((D.d (n - 1)).toFun v')) =
          cast (congrArg (fun j => (E.obj j).carrier) (Int.sub_add_cancel n 1))
            ((E.d (n - 1)).toFun e') := by
        have hgen : ∀ (m : Int) (heq : m = n) (w : (D.obj m).carrier),
            (p.f n).toFun (cast (congrArg (fun j => (D.obj j).carrier) heq) w) =
              cast (congrArg (fun j => (E.obj j).carrier) heq) ((p.f m).toFun w) := by
          intro m heq w; cases heq; rfl
        rw [hgen (n - 1 + 1) (Int.sub_add_cancel n 1) ((D.d (n - 1)).toFun v'), p.comm, hv']
      change (E.obj n).add ((p.f n).toFun c1.val.2) ((E.obj n).neg ((p.f n).toFun c2.val.2)) =
        cast (congrArg (fun j => (E.obj j).carrier) (Int.sub_add_cancel n 1)) ((E.d (n - 1)).toFun e') at he'
      rw [(p.f n).map_add, (p.f n).map_add, hom_map_neg (p.f n), hom_map_neg (p.f n),
          hcomm, ← he', (E.obj n).add_neg_cancel]
    rcases hexact n _ hpdiff with ⟨u', hu'⟩
    have hcoc1 := c1.property
    have hcoc2 := c2.property
    have hc1d : (D.obj (n + 1)).add ((f.f (n + 1)).toFun c1.val.1) ((D.d n).toFun c1.val.2) =
        (D.obj (n + 1)).zero := by
      exact congrArg Prod.snd hcoc1
    have hc2d : (D.obj (n + 1)).add ((f.f (n + 1)).toFun c2.val.1) ((D.d n).toFun c2.val.2) =
        (D.obj (n + 1)).zero := by
      exact congrArg Prod.snd hcoc2
    have hd_sub : (D.d n).toFun ((D.obj n).add c1.val.2 ((D.obj n).neg c2.val.2)) =
        (D.obj (n + 1)).neg ((f.f (n + 1)).toFun ((C.obj (n + 1)).add c1.val.1 ((C.obj (n + 1)).neg c2.val.1))) := by
      rw [(D.d n).map_add, hom_map_neg (D.d n), (f.f (n + 1)).map_add, hom_map_neg (f.f (n + 1)),
          mod_neg_add]
      have h1 : (D.d n).toFun c1.val.2 = (D.obj (n + 1)).neg ((f.f (n + 1)).toFun c1.val.1) := by
        have h := mod_eq_neg_of_add_eq_zero (D.obj (n + 1)) hc1d
        exact h
      have h2 : (D.d n).toFun c2.val.2 = (D.obj (n + 1)).neg ((f.f (n + 1)).toFun c2.val.1) := by
        exact mod_eq_neg_of_add_eq_zero (D.obj (n + 1)) hc2d
      rw [h1, h2]
    have hfu : (f.f (n + 1)).toFun ((C.obj (n + 1)).neg ((C.d n).toFun u')) =
        (f.f (n + 1)).toFun ((C.obj (n + 1)).add c1.val.1 ((C.obj (n + 1)).neg c2.val.1)) := by
      rw [hom_map_neg (f.f (n + 1)), f.comm, hu', (D.d n).map_add,
          hom_map_neg (D.d n), cast_d_sq D (Int.sub_add_cancel n 1) v',
          mod_neg_zero, (D.obj (n + 1)).add_zero, hd_sub, mod_neg_neg]
    have hu_first : (C.obj (n + 1)).neg ((C.d n).toFun u') =
        (C.obj (n + 1)).add c1.val.1 ((C.obj (n + 1)).neg c2.val.1) :=
      hf_inj (n + 1) hfu
    apply Quot.sound
    refine ⟨(cast (congrArg (fun j => (C.obj j).carrier) (Int.sub_add_cancel n 1).symm) u', v'), ?_⟩
    rw [cone_d_transport f (Int.sub_add_cancel n 1) u' v']
    apply Prod.ext
    · exact hu_first.symm
    · have h2 := congrArg (fun w => (D.obj n).add w
          (cast (congrArg (fun j => (D.obj j).carrier) (Int.sub_add_cancel n 1)) ((D.d (n - 1)).toFun v'))) hu'
      rw [(D.obj n).add_assoc, (D.obj n).add_comm ((D.obj n).neg _),
          (D.obj n).add_neg_cancel, (D.obj n).add_zero] at h2
      exact h2.symm
  · intro y
    induction y using Quot.ind with | _ e =>
    rcases hp_surj n e.val with ⟨v, hv⟩
    have hp_dv : (p.f (n + 1)).toFun ((D.d n).toFun v) = (E.obj (n + 1)).zero := by
      rw [p.comm, hv, e.property]
    rcases hexact (n + 1) ((D.d n).toFun v) hp_dv with ⟨u0, hu0⟩
    let u := (C.obj (n + 1)).neg u0
    have hfu : (f.f (n + 1)).toFun u = (D.obj (n + 1)).neg ((D.d n).toFun v) := by
      rw [hom_map_neg (f.f (n + 1)), hu0]
    have hdu : (C.d (n + 1)).toFun u = (C.obj (n + 1 + 1)).zero := by
      apply hf_inj (n + 1 + 1)
      rw [f.comm, hfu, hom_map_neg (D.d (n + 1)), D.d_sq, mod_neg_zero,
          hom_map_zero (f.f (n + 1 + 1))]
    have hcoc : ((mappingCone f).d n).toFun (u, v) = ((mappingCone f).obj (n + 1)).zero := by
      apply Prod.ext
      · change (C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun u) = (C.obj (n + 1 + 1)).zero
        rw [hdu, mod_neg_zero]
      · change (D.obj (n + 1)).add ((f.f (n + 1)).toFun u) ((D.d n).toFun v) = (D.obj (n + 1)).zero
        rw [hfu, (D.obj (n + 1)).add_comm, (D.obj (n + 1)).add_neg_cancel]
    refine ⟨Quot.mk _ ⟨(u, v), hcoc⟩, ?_⟩
    change Quot.mk (CohomRel E n) ⟨(p.f n).toFun v, _⟩ = Quot.mk (CohomRel E n) e
    congr 1
    apply Subtype.ext
    exact hv

lemma inj_mod_exact_sequence {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) (hM : IsInjectiveMod M) :
    Function.Injective (epsPullHom aug M).toFun ∧
    Function.Surjective (iotaPullHom aug M).toFun ∧
    (∀ φ, (iotaPullHom aug M).toFun ((epsPullHom aug M).toFun φ) = (homFromIdeal aug M).zero) ∧
    (∀ ψ : (homFromReg A M).carrier,
      (iotaPullHom aug M).toFun ψ = (homFromIdeal aug M).zero →
      ∃ φ : (homFromSimple aug M).carrier, (epsPullHom aug M).toFun φ = ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro (φ1 : RightModHom (augSimpleMod aug) M) (φ2 : RightModHom (augSimpleMod aug) M) h
    apply hom_ext
    intro (c : k)
    have h1 : φ1.toFun (aug.eps (A.smul c A.one)) = φ2.toFun (aug.eps (A.smul c A.one)) :=
      congrArg (fun (ξ : RightModHom (regRightMod A) M) => ξ.toFun (A.smul c A.one)) h
    rw [aug.map_smul, aug.map_one, _root_.mul_one] at h1
    exact h1
  · intro ψ
    let j : RightModHom (idealRightMod aug) (regRightMod A) :=
      { toFun := Subtype.val
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        map_act := fun _ _ => rfl }
    have hj : Function.Injective j.toFun := fun _ _ h => Subtype.ext h
    rcases hM (idealRightMod aug) (regRightMod A) j hj ψ with ⟨φ, hφ⟩
    exact ⟨φ, hom_ext hφ⟩
  · intro φ
    apply hom_ext
    intro x
    change φ.toFun (aug.eps x.val) = M.zero
    rw [x.property]
    exact hom_map_zero φ
  · intro (ψ : RightModHom (regRightMod A) M) hψ
    have hvan : ∀ (t : A.carrier), aug.eps t = 0 → ψ.toFun t = M.zero := by
      intro t ht
      have h1 := congrArg (fun (ξ : RightModHom (idealRightMod aug) M) => ξ.toFun ⟨t, ht⟩) hψ
      exact h1
    let φ : RightModHom (augSimpleMod aug) M :=
      { toFun := fun (c : k) => ψ.toFun (A.smul c A.one)
        map_add := fun (c1 c2 : k) => by
          change ψ.toFun (A.smul (c1 + c2) A.one) = _
          rw [A.add_smul]; exact ψ.map_add _ _
        map_smul := fun c (d : k) => by
          change ψ.toFun (A.smul (c * d) A.one) = _
          rw [A.mul_smul]; exact ψ.map_smul c _
        map_act := fun (c : k) r => by
          change ψ.toFun (A.smul (c * aug.eps r) A.one) = M.act (ψ.toFun (A.smul c A.one)) r
          have hact : M.act (ψ.toFun (A.smul c A.one)) r = ψ.toFun (A.smul c r) := by
            have hact1 : M.act (ψ.toFun (A.smul c A.one)) r = ψ.toFun (A.mul (A.smul c A.one) r) :=
              (ψ.map_act (A.smul c A.one) r).symm
            rw [hact1, ← A.smul_mul_left, A.one_mul]
          rw [hact]
          have hker : aug.eps (A.add (A.smul c r) (A.neg (A.smul (c * aug.eps r) A.one))) = 0 := by
            rw [aug.map_add, aug_map_neg, aug.map_smul, aug.map_smul, aug.map_one,
                _root_.mul_one, _root_.add_neg_cancel]
          have hv : M.add (ψ.toFun (A.smul c r)) (M.neg (ψ.toFun (A.smul (c * aug.eps r) A.one))) = M.zero := by
            have hadd : ψ.toFun (A.add (A.smul c r) (A.neg (A.smul (c * aug.eps r) A.one))) =
                M.add (ψ.toFun (A.smul c r)) (ψ.toFun (A.neg (A.smul (c * aug.eps r) A.one))) :=
              ψ.map_add (A.smul c r) (A.neg (A.smul (c * aug.eps r) A.one))
            have hneg : ψ.toFun (A.neg (A.smul (c * aug.eps r) A.one)) =
                M.neg (ψ.toFun (A.smul (c * aug.eps r) A.one)) :=
              hom_map_neg ψ (A.smul (c * aug.eps r) A.one)
            rw [← hneg, ← hadd]
            exact hvan _ hker
          exact ((mod_sub_eq_zero_iff M _ _).mp hv).symm }
    refine ⟨φ, hom_ext (fun (r : A.carrier) => ?_)⟩
    change ψ.toFun (A.smul (aug.eps r) A.one) = ψ.toFun r
    have hker : aug.eps (A.add (A.smul (aug.eps r) A.one) (A.neg r)) = 0 := by
      rw [aug.map_add, aug_map_neg, aug.map_smul, aug.map_one, _root_.mul_one, _root_.add_neg_cancel]
    have hv : M.add (ψ.toFun (A.smul (aug.eps r) A.one)) (M.neg (ψ.toFun r)) = M.zero := by
      have hadd : ψ.toFun (A.add (A.smul (aug.eps r) A.one) (A.neg r)) =
          M.add (ψ.toFun (A.smul (aug.eps r) A.one)) (ψ.toFun (A.neg r)) :=
        ψ.map_add (A.smul (aug.eps r) A.one) (A.neg r)
      have hneg : ψ.toFun (A.neg r) = M.neg (ψ.toFun r) := hom_map_neg ψ r
      rw [← hneg, ← hadd]
      exact hvan _ hker
    exact (mod_sub_eq_zero_iff M _ _).mp hv

lemma theta_isQuasiIso {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A)
    (hF : ∀ n : Int, IsInjectiveMod (F.obj n)) :
    IsQuasiIso (thetaMap aug F) := by
  have hpf : ∀ (n : Int) (x : (homFromSimple aug (F.obj n)).carrier),
      ((iotaPullComplexMap aug F).f n).toFun (((epsPullComplexMap aug F).f n).toFun x) =
      (homFromIdeal aug (F.obj n)).zero :=
    fun n x => (inj_mod_exact_sequence aug (F.obj n) (hF n)).2.2.1 x
  have hproj_qiso := coneProj_isQuasiIso (epsPullComplexMap aug F) (iotaPullComplexMap aug F)
    (fun n => (inj_mod_exact_sequence aug (F.obj n) (hF n)).1)
    (fun n => (inj_mod_exact_sequence aug (F.obj n) (hF n)).2.1)
    hpf
    (fun n => (inj_mod_exact_sequence aug (F.obj n) (hF n)).2.2.2)
  intro n
  have hcomp : ∀ x : Cohomology (sphericalTwist aug F) n,
      cohomologyMap (thetaMap aug F) n x =
      cohomologyMap (coneProjMap (epsPullComplexMap aug F) (iotaPullComplexMap aug F) hpf) n
        (cohomologyMap ((gammaIso aug F).toMap) n x) := by
    intro x
    rw [cohomologyMap_comp (coneProjMap (epsPullComplexMap aug F) (iotaPullComplexMap aug F) hpf)
          ((gammaIso aug F).toMap)]
    exact cohomologyMap_id_eq _ _ (fun _ _ => rfl) n x
  have hgam := cohom_iso_bijective (gammaIso aug F) n
  have hproj := hproj_qiso n
  constructor
  · intro x1 x2 hx
    rw [hcomp x1, hcomp x2] at hx
    exact hgam.1 (hproj.1 hx)
  · intro y
    rcases hproj.2 y with ⟨w, hw⟩
    rcases hgam.2 w with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [hcomp x, hx, hw]

end ShortExactConeQuasiIso

section Part4

lemma cone_exact_at_D {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) (n : Int) :
    ∀ x : Cohomology D n,
      cohomologyMap (coneIn2 f) n x = cohomZero (mappingCone f) n ↔
      ∃ y : Cohomology C n, cohomologyMap f n y = x := by
  intro x
  induction x using Quot.ind with | _ b =>
  constructor
  · intro h
    have hrel := cohomRel_exact (mappingCone f) n h
    rcases hrel with ⟨z, hz⟩
    rw [cone_d_extract f (Int.sub_add_cancel n 1) z] at hz
    let a : (C.obj n).carrier := cast (congrArg (fun j => (C.obj j).carrier) (Int.sub_add_cancel n 1)) z.1
    have ha_coc : (C.d n).toFun a = (C.obj (n + 1)).zero := by
      have h1 : (C.obj (n + 1)).zero = (C.obj (n + 1)).neg ((C.d n).toFun a) := by
        have h0 := congrArg Prod.fst hz
        change (C.obj (n + 1)).add (C.obj (n + 1)).zero ((C.obj (n + 1)).neg (C.obj (n + 1)).zero) =
          (C.obj (n + 1)).neg ((C.d n).toFun a) at h0
        rw [(C.obj (n + 1)).zero_add, mod_neg_zero] at h0
        exact h0
      have h2 := congrArg (C.obj (n + 1)).neg h1
      rw [mod_neg_zero, mod_neg_neg] at h2
      exact h2.symm
    refine ⟨Quot.mk _ ⟨a, ha_coc⟩, Quot.sound ?_⟩
    refine ⟨(D.obj (n - 1)).neg z.2, ?_⟩
    have h2 : b.val = (D.obj n).add ((f.f n).toFun a)
        (cast (congrArg (fun j => (D.obj j).carrier) (Int.sub_add_cancel n 1)) ((D.d (n - 1)).toFun z.2)) := by
      have h0 := congrArg Prod.snd hz
      change (D.obj n).add b.val ((D.obj n).neg (D.obj n).zero) =
        (D.obj n).add ((f.f n).toFun a)
          (cast (congrArg (fun j => (D.obj j).carrier) (Int.sub_add_cancel n 1)) ((D.d (n - 1)).toFun z.2)) at h0
      rw [mod_neg_zero, (D.obj n).add_zero] at h0
      exact h0
    change (D.obj n).add ((f.f n).toFun a) ((D.obj n).neg b.val) = _
    rw [h2, mod_neg_add, ← (D.obj n).add_assoc, (D.obj n).add_neg_cancel, (D.obj n).zero_add,
        hom_map_neg (D.d (n - 1)), cast_obj_neg D (Int.sub_add_cancel n 1)]
  · rintro ⟨y, hy⟩
    rw [← hy]
    induction y using Quot.ind with | _ c =>
    apply Quot.sound
    refine ⟨(cast (congrArg (fun j => (C.obj j).carrier) (Int.sub_add_cancel n 1).symm) c.val,
             (D.obj (n - 1)).zero), ?_⟩
    have hlhs : ((mappingCone f).obj n).add
        (((coneIn2 f).f n).toFun ((f.f n).toFun c.val))
        (((mappingCone f).obj n).neg ((mappingCone f).obj n).zero) =
        ((C.obj (n + 1)).zero, (f.f n).toFun c.val) := by
      apply Prod.ext
      · change (C.obj (n + 1)).add (C.obj (n + 1)).zero ((C.obj (n + 1)).neg (C.obj (n + 1)).zero) = _
        rw [(C.obj (n + 1)).add_neg_cancel]
      · change (D.obj n).add ((f.f n).toFun c.val) ((D.obj n).neg (D.obj n).zero) = _
        rw [mod_neg_zero, (D.obj n).add_zero]
    have hrhs : cast (congrArg (fun j => ((mappingCone f).obj j).carrier) (Int.sub_add_cancel n 1))
        (((mappingCone f).d (n - 1)).toFun
          (cast (congrArg (fun j => (C.obj j).carrier) (Int.sub_add_cancel n 1).symm) c.val,
           (D.obj (n - 1)).zero)) =
        ((C.obj (n + 1)).zero, (f.f n).toFun c.val) := by
      rw [cone_d_transport f (Int.sub_add_cancel n 1) c.val (D.obj (n - 1)).zero,
          c.property, mod_neg_zero, hom_map_zero (D.d (n - 1)),
          cast_obj_zero D (Int.sub_add_cancel n 1), (D.obj n).add_zero]
    exact hlhs.trans hrhs.symm

lemma cone_exact_at_cone {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) (n : Int) :
    ∀ z : Cohomology (mappingCone f) n,
      cohomologyMap (conePr1 f) n z = cohomZero (shiftComplex C) n ↔
      ∃ x : Cohomology D n, cohomologyMap (coneIn2 f) n x = z := by
  intro z
  induction z using Quot.ind with | _ p =>
  rcases p with ⟨⟨a, b⟩, hp⟩
  have hpa : (C.d (n + 1)).toFun a = (C.obj (n + 1 + 1)).zero := by
    have h0 := congrArg Prod.fst hp
    change (C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun a) = (C.obj (n + 1 + 1)).zero at h0
    have h1 := congrArg (C.obj (n + 1 + 1)).neg h0
    rw [mod_neg_neg, mod_neg_zero] at h1
    exact h1
  have hpb : (D.obj (n + 1)).add ((f.f (n + 1)).toFun a) ((D.d n).toFun b) = (D.obj (n + 1)).zero :=
    congrArg Prod.snd hp
  constructor
  · intro h
    have hrel := cohomRel_exact (shiftComplex C) n h
    rcases hrel with ⟨w, hw⟩
    rw [shift_d_extract C (Int.sub_add_cancel n 1) w] at hw
    let c : (C.obj n).carrier := cast (congrArg (fun j => (C.obj j).carrier) (Int.sub_add_cancel n 1)) w
    have ha_eq : a = (C.obj (n + 1)).neg ((C.d n).toFun c) := by
      change (C.obj (n + 1)).add a ((C.obj (n + 1)).neg (C.obj (n + 1)).zero) =
        (C.obj (n + 1)).neg ((C.d n).toFun c) at hw
      rw [mod_neg_zero, (C.obj (n + 1)).add_zero] at hw
      exact hw
    let b' : (D.obj n).carrier := (D.obj n).add b ((D.obj n).neg ((f.f n).toFun c))
    have hb'_coc : (D.d n).toFun b' = (D.obj (n + 1)).zero := by
      change (D.d n).toFun ((D.obj n).add b ((D.obj n).neg ((f.f n).toFun c))) = (D.obj (n + 1)).zero
      rw [(D.d n).map_add, hom_map_neg (D.d n), ← f.comm,
          ← hom_map_neg (f.f (n + 1)), ← ha_eq, (D.obj (n + 1)).add_comm, hpb]
    refine ⟨Quot.mk _ ⟨b', hb'_coc⟩, Quot.sound ?_⟩
    refine ⟨(cast (congrArg (fun j => (C.obj j).carrier) (Int.sub_add_cancel n 1).symm) ((C.obj n).neg c),
             (D.obj (n - 1)).zero), ?_⟩
    have hlhs : ((mappingCone f).obj n).add (((coneIn2 f).f n).toFun b') (((mappingCone f).obj n).neg (a, b)) =
        ((C.obj (n + 1)).neg a, (D.obj n).neg ((f.f n).toFun c)) := by
      apply Prod.ext
      · change (C.obj (n + 1)).add (C.obj (n + 1)).zero ((C.obj (n + 1)).neg a) = (C.obj (n + 1)).neg a
        exact (C.obj (n + 1)).zero_add _
      · change (D.obj n).add ((D.obj n).add b ((D.obj n).neg ((f.f n).toFun c))) ((D.obj n).neg b) =
          (D.obj n).neg ((f.f n).toFun c)
        rw [(D.obj n).add_assoc, (D.obj n).add_comm ((D.obj n).neg ((f.f n).toFun c)),
            ← (D.obj n).add_assoc, (D.obj n).add_neg_cancel, (D.obj n).zero_add]
    have hrhs : cast (congrArg (fun j => ((mappingCone f).obj j).carrier) (Int.sub_add_cancel n 1))
        (((mappingCone f).d (n - 1)).toFun
          (cast (congrArg (fun j => (C.obj j).carrier) (Int.sub_add_cancel n 1).symm) ((C.obj n).neg c),
           (D.obj (n - 1)).zero)) =
        ((C.obj (n + 1)).neg a, (D.obj n).neg ((f.f n).toFun c)) := by
      rw [cone_d_transport f (Int.sub_add_cancel n 1) ((C.obj n).neg c) (D.obj (n - 1)).zero,
          hom_map_neg (C.d n), mod_neg_neg, hom_map_zero (D.d (n - 1)),
          cast_obj_zero D (Int.sub_add_cancel n 1), (D.obj n).add_zero, hom_map_neg (f.f n)]
      apply Prod.ext
      · rw [ha_eq, mod_neg_neg]
      · rfl
    exact hlhs.trans hrhs.symm
  · rintro ⟨x, hx⟩
    rw [← hx]
    induction x using Quot.ind with | _ d =>
    congr 1

end Part4

section Part5

def prePathEval (k : Type) [CommRing k] (G : FinGraph) (i : Fin G.V) : PrePathExpr k G → k
  | .zero => 0
  | .one => 1
  | .basis (.nil v) => if v = i then 1 else 0
  | .basis (.cons _ _) => 0
  | .add x y => prePathEval k G i x + prePathEval k G i y
  | .neg x => -prePathEval k G i x
  | .mul x y => prePathEval k G i x * prePathEval k G i y
  | .smul c x => c * prePathEval k G i x

lemma prePathEval_finSum_zero (k : Type) [CommRing k] (G : FinGraph) (i : Fin G.V) :
    ∀ (n : Nat) (f : Fin n → PrePathExpr k G),
      (∀ m : Fin n, prePathEval k G i (f m) = 0) →
      prePathEval k G i (finSumExpr n f) = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    change prePathEval k G i (finSumExpr n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) +
        prePathEval k G i (f ⟨n, Nat.lt_succ_self n⟩) = 0
    rw [prePathEval_finSum_zero k G i n _ (fun j => hf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩),
        hf ⟨n, Nat.lt_succ_self n⟩, _root_.add_zero]

lemma prePathEval_finSum_nil (k : Type) [CommRing k] (G : FinGraph) (i : Fin G.V) :
    ∀ (m : Nat) (hm : m ≤ G.V),
      prePathEval k G i (finSumExpr m (fun v => .basis (.nil ⟨v.val, Nat.lt_of_lt_of_le v.isLt hm⟩))) =
      if i.val < m then 1 else 0
  | 0, _ => by
    change (0 : k) = if i.val < 0 then 1 else 0
    rw [if_neg (Nat.not_lt_zero i.val)]
  | m + 1, hm => by
    change prePathEval k G i (finSumExpr m (fun v => .basis (.nil ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_of_lt hm)⟩))) +
        prePathEval k G i (.basis (.nil ⟨m, hm⟩)) = if i.val < m + 1 then 1 else 0
    rw [prePathEval_finSum_nil k G i m (Nat.le_of_lt hm)]
    change (if i.val < m then (1 : k) else 0) +
        (if (⟨m, hm⟩ : Fin G.V) = i then (1 : k) else 0) = if i.val < m + 1 then 1 else 0
    rcases Nat.lt_trichotomy i.val m with hlt | heq | hgt
    · have hne : (⟨m, hm⟩ : Fin G.V) ≠ i := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h).symm
      rw [if_pos hlt, if_neg hne, if_pos (Nat.lt_succ_of_lt hlt), _root_.add_zero]
    · have hfeq : (⟨m, hm⟩ : Fin G.V) = i := Fin.ext heq.symm
      have hnlt : ¬(i.val < m) := heq ▸ Nat.lt_irrefl m
      have hlt1 : i.val < m + 1 := heq ▸ Nat.lt_succ_self m
      rw [if_neg hnlt, if_pos hfeq, if_pos hlt1, _root_.zero_add]
    · have hne : (⟨m, hm⟩ : Fin G.V) ≠ i := fun h => Nat.ne_of_lt hgt (congrArg Fin.val h)
      have hnlt : ¬(i.val < m) := Nat.not_lt_of_ge (Nat.le_of_lt hgt)
      have hnlt1 : ¬(i.val < m + 1) := Nat.not_lt_of_ge hgt
      rw [if_neg hnlt, if_neg hne, if_neg hnlt1, _root_.add_zero]

lemma prePathEval_sound (k : Type) [CommRing k] (G : FinGraph) (i : Fin G.V)
    {x y : PrePathExpr k G} (h : PreprojRel k G x y) :
    prePathEval k G i x = prePathEval k G i y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | neg_congr _ ih => exact congrArg (- ·) ih
  | mul_congr _ _ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
  | smul_congr c _ ih => exact congrArg (c * ·) ih
  | add_assoc _ _ _ => exact _root_.add_assoc _ _ _
  | zero_add _ => exact _root_.zero_add _
  | add_zero _ => exact _root_.add_zero _
  | add_comm _ _ => exact _root_.add_comm _ _
  | add_neg_cancel _ => exact _root_.add_neg_cancel _
  | mul_assoc _ _ _ => exact _root_.mul_assoc _ _ _
  | one_mul _ => exact _root_.one_mul _
  | mul_one _ => exact _root_.mul_one _
  | zero_mul _ => exact MulZeroClass.zero_mul _
  | mul_zero _ => exact MulZeroClass.mul_zero _
  | left_distrib _ _ _ => exact _root_.mul_add _ _ _
  | right_distrib _ _ _ => exact _root_.add_mul _ _ _
  | smul_add _ _ _ => exact _root_.mul_add _ _ _
  | add_smul _ _ _ => exact _root_.add_mul _ _ _
  | mul_smul _ _ _ => exact _root_.mul_assoc _ _ _
  | one_smul _ => exact _root_.one_mul _
  | smul_mul_left _ _ _ => exact (_root_.mul_assoc _ _ _).symm
  | smul_mul_right c x y =>
    change c * (prePathEval k G i x * prePathEval k G i y) =
      prePathEval k G i x * (c * prePathEval k G i y)
    rw [← _root_.mul_assoc, _root_.mul_comm c _, _root_.mul_assoc]
  | invalid_path p hp =>
    cases p with
    | nil v => exact absurd trivial hp
    | cons a p' => rfl
  | mul_path_match p q _ _ hmatch =>
    cases p with
    | cons a p' =>
      change (0 : k) * prePathEval k G i (.basis q) = prePathEval k G i (.basis (.cons a (pathConcat p' q)))
      rw [MulZeroClass.zero_mul]
      rfl
    | nil v =>
      cases q with
      | cons b q' =>
        change prePathEval k G i (.basis (.nil v)) * 0 = 0
        rw [MulZeroClass.mul_zero]
      | nil w =>
        have hvw : v = w := hmatch
        subst hvw
        change (if v = i then (1 : k) else 0) * (if v = i then 1 else 0) = if v = i then 1 else 0
        split
        · exact _root_.one_mul 1
        · exact MulZeroClass.zero_mul 0
  | mul_path_mismatch p q hmismatch =>
    cases p with
    | cons a p' =>
      change (0 : k) * prePathEval k G i (.basis q) = 0
      exact MulZeroClass.zero_mul _
    | nil v =>
      cases q with
      | cons b q' =>
        change prePathEval k G i (.basis (.nil v)) * 0 = 0
        exact MulZeroClass.mul_zero _
      | nil w =>
        have hne : v ≠ w := hmismatch
        change (if v = i then (1 : k) else 0) * (if w = i then 1 else 0) = 0
        by_cases hvi : v = i
        · have hwi : w ≠ i := fun h => hne (hvi.trans h.symm)
          rw [if_pos hvi, if_neg hwi, MulZeroClass.mul_zero]
        · rw [if_neg hvi, MulZeroClass.zero_mul]
  | one_eq_sum =>
    change (1 : k) = prePathEval k G i (finSumExpr G.V (fun v => .basis (.nil v)))
    have h := prePathEval_finSum_nil k G i G.V (Nat.le_refl G.V)
    rw [if_pos i.isLt] at h
    exact h.symm
  | preproj_rel v =>
    apply prePathEval_finSum_zero
    intro e
    change (prePathEval k G i (if G.tgt e = v then .basis (.cons (e, false) (.cons (e, true) (.nil (G.tgt e)))) else .zero)) +
        (-prePathEval k G i (if G.src e = v then .basis (.cons (e, true) (.cons (e, false) (.nil (G.src e)))) else .zero)) = 0
    have h1 : prePathEval k G i (if G.tgt e = v then .basis (.cons (e, false) (.cons (e, true) (.nil (G.tgt e)))) else .zero) = 0 := by
      split <;> rfl
    have h2 : prePathEval k G i (if G.src e = v then .basis (.cons (e, true) (.cons (e, false) (.nil (G.src e)))) else .zero) = 0 := by
      split <;> rfl
    rw [h1, h2]
    have hneg0 : -(0 : k) = 0 := by
      have h := _root_.zero_add (-(0 : k))
      rw [_root_.add_neg_cancel] at h
      exact h.symm
    rw [hneg0, _root_.add_zero]

def preprojAug (k : Type) [CommRing k] (G : FinGraph) (i : Fin G.V) :
    Augmentation k (preprojAlg k G) where
  eps := Quot.lift (prePathEval k G i) (fun _ _ h => prePathEval_sound k G i h)
  map_zero := rfl
  map_one := rfl
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b => rfl
  map_mul := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b => rfl
  map_smul := fun c x => by
    induction x using Quot.ind with | _ a => rfl

end Part5

end OMA.P_mo_388798

theorem OMA.solution : type_of% @OMA.S_mo_388798.main := by
  intro k _
  constructor
  · intro A aug
    refine ⟨OMA.P_mo_388798.psiIso aug, OMA.P_mo_388798.alphaIso A,
            OMA.P_mo_388798.gammaIso aug, OMA.P_mo_388798.thetaMap aug,
            ?_, ?_, ?_, ?_, ?_⟩
    · exact fun F n q => OMA.P_mo_388798.alpha_eps_psi_eq_eval aug F n q
    · exact fun F n b => OMA.P_mo_388798.gamma_coneIn2 aug F n b
    · intro F hF
      exact ⟨OMA.P_mo_388798.theta_isQuasiIso aug F hF, fun _ _ => rfl⟩
    · exact fun F G g n p => OMA.P_mo_388798.theta_natural aug F G g n p
    · intro F n
      exact ⟨OMA.P_mo_388798.cone_exact_at_D (evalComplexMap aug F) n,
             OMA.P_mo_388798.cone_exact_at_cone (evalComplexMap aug F) n⟩
  · intro G i
    refine ⟨OMA.P_mo_388798.preprojAug k G i, ?_, ?_, ?_⟩
    · change (if i = i then (1 : k) else 0) = 1
      rw [if_pos rfl]
    · intro j hj
      change (if j = i then (1 : k) else 0) = 0
      rw [if_neg hj]
    · intro _ _
      rfl
