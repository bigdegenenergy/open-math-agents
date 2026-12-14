import OMAStatements.S_mo_104447

open OMA.S_mo_104447

namespace OMA.P_mo_104447

lemma rmod_add_zero {R : CommRing} (M : RMod R) (a : M.carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

lemma rmod_neg_zero {R : CommRing} (M : RMod R) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [rmod_add_zero] at h
  exact h

lemma rmod_add_right_neg {R : CommRing} (M : RMod R) (a : M.carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

lemma rmod_neg_neg {R : CommRing} (M : RMod R) (a : M.carrier) :
    M.neg (M.neg a) = a := by
  have h := congrArg (fun z => M.add z a) (M.add_left_neg (M.neg a))
  rw [M.add_assoc, M.add_left_neg, rmod_add_zero, M.zero_add] at h
  exact h

lemma rmod_neg_add {R : CommRing} (M : RMod R) (a b : M.carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have hs : M.add (M.add (M.neg a) (M.neg b)) (M.add a b) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc (M.neg b), M.add_comm (M.neg b) a,
        M.add_assoc a, M.add_left_neg, rmod_add_zero, M.add_left_neg]
  have h1 := congrArg (fun z => M.add (M.neg (M.add a b)) z) hs
  rw [M.add_comm (M.neg (M.add a b)) (M.add _ _), M.add_assoc,
      M.add_comm (M.add a b), M.add_left_neg, rmod_add_zero, rmod_add_zero] at h1
  exact h1.symm

lemma rmod_smul_zero {R : CommRing} (M : RMod R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
    rw [← M.smul_add, M.zero_add]
  have h1 := congrArg (fun z => M.add (M.neg (M.smul r M.zero)) z) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1

lemma rmod_smul_neg {R : CommRing} (M : RMod R) (r : R.carrier) (a : M.carrier) :
    M.smul r (M.neg a) = M.neg (M.smul r a) := by
  have hsum : M.add (M.smul r (M.neg a)) (M.smul r a) = M.zero := by
    rw [← M.smul_add, M.add_left_neg, rmod_smul_zero]
  have h1 := congrArg (fun z => M.add z (M.neg (M.smul r a))) hsum
  rw [M.add_assoc, rmod_add_right_neg, rmod_add_zero, M.zero_add] at h1
  exact h1

lemma rmod_eq_neg_of_add_eq_zero {R : CommRing} (M : RMod R) {a b : M.carrier}
    (h : M.add a b = M.zero) : b = M.neg a := by
  have h1 := congrArg (fun z => M.add (M.neg a) z) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, rmod_add_zero] at h1
  exact h1

lemma rmod_eq_zero_of_neg_eq_zero {R : CommRing} (M : RMod R) {a : M.carrier}
    (h : M.neg a = M.zero) : a = M.zero := by
  have h1 := congrArg M.neg h
  rw [rmod_neg_neg, rmod_neg_zero] at h1
  exact h1

lemma hom_map_zero {R : CommRing} {M N : RMod R} (φ : RModHom M N) :
    φ.toFun M.zero = N.zero := by
  have h : N.add (φ.toFun M.zero) (φ.toFun M.zero) = φ.toFun M.zero := by
    rw [← φ.map_add, M.zero_add]
  have h1 := congrArg (fun z => N.add (N.neg (φ.toFun M.zero)) z) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h1
  exact h1

lemma hom_map_neg {R : CommRing} {M N : RMod R} (φ : RModHom M N) (a : M.carrier) :
    φ.toFun (M.neg a) = N.neg (φ.toFun a) := by
  have hsum : N.add (φ.toFun (M.neg a)) (φ.toFun a) = N.zero := by
    rw [← φ.map_add, M.add_left_neg, hom_map_zero]
  have h1 := congrArg (fun z => N.add z (N.neg (φ.toFun a))) hsum
  rw [N.add_assoc, rmod_add_right_neg, rmod_add_zero, N.zero_add] at h1
  exact h1

lemma ring_add_zero (R : CommRing) (a : R.carrier) : R.add a R.zero = a :=
  rmod_add_zero (ringRMod R) a

lemma ring_mul_zero (R : CommRing) (r : R.carrier) : R.mul r R.zero = R.zero :=
  rmod_smul_zero (ringRMod R) r

lemma ring_zero_mul (R : CommRing) (r : R.carrier) : R.mul R.zero r = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

lemma inIdealMul_add {R : CommRing} (I : Ideal R) (M : RMod R) {x y : M.carrier}
    (hx : InIdealMul I M x) (hy : InIdealMul I M y) : InIdealMul I M (M.add x y) := by
  induction hx with
  | zero =>
    rw [M.zero_add]
    exact hy
  | smul_add r hr m z _ ih =>
    rw [M.add_assoc]
    exact .smul_add r hr m (M.add z y) ih

lemma inIdealMul_smul {R : CommRing} (I : Ideal R) (M : RMod R) (r : R.carrier)
    (hr : I.mem r) (m : M.carrier) : InIdealMul I M (M.smul r m) := by
  rw [← rmod_add_zero M (M.smul r m)]
  exact .smul_add r hr m M.zero .zero

lemma inIdealMul_neg {R : CommRing} (I : Ideal R) (M : RMod R) {x : M.carrier}
    (hx : InIdealMul I M x) : InIdealMul I M (M.neg x) := by
  induction hx with
  | zero =>
    rw [rmod_neg_zero]
    exact .zero
  | smul_add r hr m y _ ih =>
    rw [rmod_neg_add, ← rmod_smul_neg]
    exact .smul_add r hr (M.neg m) (M.neg y) ih

lemma inIdealMul_prod_left {R : CommRing} (I : Ideal R) (M N : RMod R) {x : M.carrier}
    (hx : InIdealMul I M x) : InIdealMul I (prodRMod M N) (x, N.zero) := by
  induction hx with
  | zero => exact .zero
  | smul_add r hr m y _ ih =>
    have hstep : (M.add (M.smul r m) y, N.zero) =
        (prodRMod M N).add ((prodRMod M N).smul r (m, N.zero)) (y, N.zero) := by
      apply Prod.ext
      · rfl
      · dsimp only [prodRMod]
        rw [rmod_smul_zero, N.zero_add]
    rw [hstep]
    exact @InIdealMul.smul_add R I (prodRMod M N) r hr (m, N.zero) (y, N.zero) ih

lemma inIdealMul_prod_right {R : CommRing} (I : Ideal R) (M N : RMod R) {y : N.carrier}
    (hy : InIdealMul I N y) : InIdealMul I (prodRMod M N) (M.zero, y) := by
  induction hy with
  | zero => exact .zero
  | smul_add r hr n z _ ih =>
    have hstep : (M.zero, N.add (N.smul r n) z) =
        (prodRMod M N).add ((prodRMod M N).smul r (M.zero, n)) (M.zero, z) := by
      apply Prod.ext
      · dsimp only [prodRMod]
        rw [rmod_smul_zero, M.zero_add]
      · rfl
    rw [hstep]
    exact @InIdealMul.smul_add R I (prodRMod M N) r hr (M.zero, n) (M.zero, z) ih

lemma inIdealMul_prod {R : CommRing} (I : Ideal R) (M N : RMod R) {x : M.carrier} {y : N.carrier}
    (hx : InIdealMul I M x) (hy : InIdealMul I N y) : InIdealMul I (prodRMod M N) (x, y) := by
  have heq : (x, y) = (prodRMod M N).add (x, N.zero) (M.zero, y) := by
    apply Prod.ext
    · dsimp only [prodRMod]
      rw [rmod_add_zero]
    · dsimp only [prodRMod]
      rw [N.zero_add]
  rw [heq]
  exact inIdealMul_add I (prodRMod M N) (inIdealMul_prod_left I M N hx) (inIdealMul_prod_right I M N hy)

lemma inIdealMul_transport_ring {R : CommRing} (I : Ideal R) (M : RMod R)
    (h0 : M = ringRMod R) (z : M.carrier) (hz : InIdealMul I M z) :
    I.mem (Eq.mp (congrArg RMod.carrier h0) z) := by
  induction hz with
  | zero =>
    cases h0
    exact I.zero_mem
  | smul_add r hr m y _ ih =>
    cases h0
    dsimp only [ringRMod]
    apply I.add_mem _ ih
    let m' : R.carrier := m
    change I.mem (R.mul r m')
    rw [R.mul_comm]
    exact I.mul_mem m' hr

abbrev finInit {R : CommRing} {r : Nat} (f : Fin (r + 1) → R.carrier) : Fin r → R.carrier :=
  fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

lemma idealGen_add {R : CommRing} {r : Nat} (f : Fin r → R.carrier) {x y : R.carrier}
    (hx : IdealGen f x) (hy : IdealGen f y) : IdealGen f (R.add x y) := by
  induction hx with
  | zero =>
    rw [R.zero_add]
    exact hy
  | smul_add i c z _ ih =>
    rw [R.add_assoc]
    exact .smul_add i c (R.add z y) ih

lemma idealGen_smul {R : CommRing} {r : Nat} (f : Fin r → R.carrier) (d : R.carrier)
    {x : R.carrier} (hx : IdealGen f x) : IdealGen f (R.mul d x) := by
  induction hx with
  | zero =>
    rw [ring_mul_zero]
    exact .zero
  | smul_add i c z _ ih =>
    rw [R.left_distrib, ← R.mul_assoc]
    exact .smul_add i (R.mul d c) (R.mul d z) ih

lemma idealGen_mem {R : CommRing} {r : Nat} (f : Fin r → R.carrier) (i : Fin r) :
    IdealGen f (f i) := by
  have h : f i = R.add (R.mul R.one (f i)) R.zero := by
    rw [R.one_mul, ring_add_zero]
  rw [h]
  exact .smul_add i R.one R.zero .zero

lemma idealGen_fin0 {R : CommRing} (f : Fin 0 → R.carrier) (x : R.carrier) :
    IdealGen f x ↔ x = R.zero := by
  constructor
  · intro hx
    cases hx with
    | zero => rfl
    | smul_add i => exact Fin.elim0 i
  · rintro rfl
    exact .zero

lemma idealGen_finInit_lift {R : CommRing} {r : Nat} (f : Fin (r + 1) → R.carrier)
    {a : R.carrier} (ha : IdealGen (finInit f) a) : IdealGen f a := by
  induction ha with
  | zero => exact .zero
  | smul_add i c y _ ih => exact .smul_add ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ c y ih

lemma idealGen_succ_iff {R : CommRing} {r : Nat} (f : Fin (r + 1) → R.carrier) (x : R.carrier) :
    IdealGen f x ↔ ∃ (a c : R.carrier), IdealGen (finInit f) a ∧
      x = R.add a (R.mul c (f ⟨r, Nat.lt_succ_self r⟩)) := by
  constructor
  · intro hx
    induction hx with
    | zero =>
      refine ⟨R.zero, R.zero, .zero, ?_⟩
      rw [ring_zero_mul, R.zero_add]
    | smul_add i d y _ ih =>
      rcases ih with ⟨a, c, ha, rfl⟩
      by_cases hi : i.val < r
      · refine ⟨R.add (R.mul d (finInit f ⟨i.val, hi⟩)) a, c, .smul_add ⟨i.val, hi⟩ d a ha, ?_⟩
        dsimp only [finInit]
        rw [R.add_assoc]
      · have hir : i = ⟨r, Nat.lt_succ_self r⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi))
        subst hir
        refine ⟨a, R.add d c, ha, ?_⟩
        rw [R.mul_comm (R.add d c), R.left_distrib, R.mul_comm _ d, R.mul_comm _ c,
            R.add_comm a (R.add _ _), R.add_assoc, R.add_comm (R.mul c _) a]
  · rintro ⟨a, c, ha, rfl⟩
    apply idealGen_add f (idealGen_finInit_lift f ha)
    exact idealGen_smul f c (idealGen_mem f ⟨r, Nat.lt_succ_self r⟩)

lemma koszulToRing_zero {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier),
    koszulToRing f ((koszulComplex f).deg 0).zero = R.zero
  | 0, _ => rfl
  | _ + 1, f => koszulToRing_zero (finInit f)

lemma koszulToRing_add {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    (x y : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (((koszulComplex f).deg 0).add x y) = R.add (koszulToRing f x) (koszulToRing f y)
  | 0, _, _, _ => rfl
  | _ + 1, f, x, y => koszulToRing_add (finInit f) x y

lemma koszulToRing_smul {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    (c : R.carrier) (x : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (((koszulComplex f).deg 0).smul c x) = R.mul c (koszulToRing f x)
  | 0, _, _, _ => rfl
  | _ + 1, f, c, x => koszulToRing_smul (finInit f) c x

lemma koszulToRing_surj {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier) (a : R.carrier),
    ∃ x : ((koszulComplex f).deg 0).carrier, koszulToRing f x = a
  | 0, _, a => ⟨a, rfl⟩
  | _ + 1, f, a => koszulToRing_surj (finInit f) a

lemma koszulToRing_inj {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier)
    {x y : ((koszulComplex f).deg 0).carrier},
    koszulToRing f x = koszulToRing f y → x = y
  | 0, _, _, _, h => h
  | _ + 1, f, _, _, h => koszulToRing_inj (finInit f) h

lemma koszul_im_d0 {R : CommRing} : ∀ (r : Nat) (f : Fin r → R.carrier) (x : R.carrier),
    (∃ y : ((koszulComplex f).deg 1).carrier,
      koszulToRing f (((koszulComplex f).d 0).toFun y) = x) ↔
    IdealGen f x
  | 0, f, x => by
    rw [idealGen_fin0]
    constructor
    · rintro ⟨_, hy⟩
      exact hy.symm
    · rintro rfl
      exact ⟨(), rfl⟩
  | r + 1, f, x => by
    rw [idealGen_succ_iff]
    have ih := koszul_im_d0 r (finInit f)
    constructor
    · rintro ⟨⟨y₁, y₀⟩, hy⟩
      dsimp only [koszulComplex, koszulStep, koszulToRing] at hy
      rw [koszulToRing_add, koszulToRing_smul] at hy
      refine ⟨koszulToRing (finInit f) (((koszulComplex (finInit f)).d 0).toFun y₁),
              koszulToRing (finInit f) y₀, (ih _).mp ⟨y₁, rfl⟩, ?_⟩
      rw [← hy, R.mul_comm]
    · rintro ⟨a, c, ha, rfl⟩
      rcases (ih a).mpr ha with ⟨y₁, hy₁⟩
      rcases koszulToRing_surj (finInit f) c with ⟨y₀, hy₀⟩
      refine ⟨(y₁, y₀), ?_⟩
      dsimp only [koszulComplex, koszulStep, koszulToRing]
      rw [koszulToRing_add, koszulToRing_smul, hy₁, hy₀, R.mul_comm]

lemma isAcyclicPositive_base (R : CommRing) : IsAcyclicPositive (baseComplex R) := by
  intro n x _
  cases n with
  | zero => exact ⟨(), rfl⟩
  | succ _ => exact ⟨(), rfl⟩

lemma isAcyclicPositive_koszulStep {R : CommRing} (C : ChainComplex R) (f : R.carrier)
    (hC : IsAcyclicPositive C)
    (hnzd : ∀ x : (C.deg 0).carrier,
      (∃ y : (C.deg 1).carrier, (C.d 0).toFun y = (C.deg 0).smul f x) →
      ∃ y : (C.deg 1).carrier, (C.d 0).toFun y = x) :
    IsAcyclicPositive (koszulStep C f) := by
  intro n x hx
  cases n with
  | zero =>
    rcases x with ⟨x₁, x₀⟩
    dsimp only [koszulStep] at hx
    have hfx₀ : (C.d 0).toFun ((C.deg 1).neg x₁) = (C.deg 0).smul f x₀ := by
      rw [hom_map_neg]
      exact (rmod_eq_neg_of_add_eq_zero (C.deg 0) hx).symm
    rcases hnzd x₀ ⟨(C.deg 1).neg x₁, hfx₀⟩ with ⟨y₁, hy₁⟩
    let z₁ := (C.deg 1).add x₁ ((C.deg 1).smul f y₁)
    have hz₁ : (C.d 0).toFun z₁ = (C.deg 0).zero := by
      dsimp only [z₁]
      rw [(C.d 0).map_add, (C.d 0).map_smul, hy₁]
      exact hx
    rcases hC 0 z₁ hz₁ with ⟨y₂, hy₂⟩
    refine ⟨(y₂, (C.deg 1).neg y₁), ?_⟩
    dsimp only [koszulStep]
    apply Prod.ext
    · dsimp only
      rw [hy₂, rmod_smul_neg]
      dsimp only [z₁]
      rw [(C.deg 1).add_assoc, rmod_add_right_neg, rmod_add_zero]
    · dsimp only
      rw [hom_map_neg, rmod_neg_neg, hy₁]
  | succ k =>
    rcases x with ⟨x₁, x₀⟩
    dsimp only [koszulStep] at hx
    have hx₁ : (C.deg (k + 1)).add ((C.d (k + 1)).toFun x₁) ((C.deg (k + 1)).smul f x₀) =
        (C.deg (k + 1)).zero :=
      congrArg Prod.fst hx
    have hx₀ : (C.d k).toFun x₀ = (C.deg k).zero :=
      rmod_eq_zero_of_neg_eq_zero (C.deg k) (congrArg Prod.snd hx)
    rcases hC k x₀ hx₀ with ⟨y₂, hy₂⟩
    let z₁ := (C.deg (k + 2)).add x₁ ((C.deg (k + 2)).smul f y₂)
    have hz₁ : (C.d (k + 1)).toFun z₁ = (C.deg (k + 1)).zero := by
      dsimp only [z₁]
      rw [(C.d (k + 1)).map_add, (C.d (k + 1)).map_smul, hy₂]
      exact hx₁
    rcases hC (k + 1) z₁ hz₁ with ⟨y₃, hy₃⟩
    refine ⟨(y₃, (C.deg (k + 2)).neg y₂), ?_⟩
    dsimp only [koszulStep]
    apply Prod.ext
    · dsimp only
      rw [hy₃, rmod_smul_neg]
      dsimp only [z₁]
      rw [(C.deg (k + 2)).add_assoc, rmod_add_right_neg, rmod_add_zero]
    · dsimp only
      rw [hom_map_neg, rmod_neg_neg, hy₂]

lemma isAcyclicPositive_koszul {R : CommRing} : ∀ {r : Nat} (f : Fin r → R.carrier),
    IsRegularSeq f → IsAcyclicPositive (koszulComplex f)
  | 0, _, _ => isAcyclicPositive_base R
  | r + 1, f, hreg => by
    have hreg_init : IsRegularSeq (finInit f) := fun k x hx =>
      hreg ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ x hx
    have ih := isAcyclicPositive_koszul (finInit f) hreg_init
    apply isAcyclicPositive_koszulStep (koszulComplex (finInit f)) (f ⟨r, Nat.lt_succ_self r⟩) ih
    intro x ⟨y, hy⟩
    have hy' : koszulToRing (finInit f) (((koszulComplex (finInit f)).d 0).toFun y) =
        R.mul (f ⟨r, Nat.lt_succ_self r⟩) (koszulToRing (finInit f) x) := by
      rw [hy, koszulToRing_smul]
    have him : IdealGen (finInit f) (R.mul (f ⟨r, Nat.lt_succ_self r⟩) (koszulToRing (finInit f) x)) :=
      (koszul_im_d0 r (finInit f) _).mp ⟨y, hy'⟩
    have hmem : IdealGen (finInit f) (koszulToRing (finInit f) x) :=
      hreg ⟨r, Nat.lt_succ_self r⟩ (koszulToRing (finInit f) x) him
    rcases (koszul_im_d0 r (finInit f) _).mpr hmem with ⟨y', hy''⟩
    exact ⟨y', koszulToRing_inj (finInit f) hy''⟩

lemma inIdealMul_koszulToRing {R : CommRing} (m : Ideal R) :
    ∀ {r : Nat} (f : Fin r → R.carrier) {x : ((koszulComplex f).deg 0).carrier},
    InIdealMul m ((koszulComplex f).deg 0) x → m.mem (koszulToRing f x) := by
  intro r f x hx
  induction hx with
  | zero =>
    rw [koszulToRing_zero]
    exact m.zero_mem
  | smul_add c hc u y _ ih =>
    rw [koszulToRing_add, koszulToRing_smul]
    apply m.add_mem _ ih
    rw [R.mul_comm]
    exact m.mul_mem _ hc

lemma isMinimalComplex_base {R : CommRing} (m : Ideal R) :
    IsMinimalComplex m (baseComplex R) := by
  intro n x
  cases n with
  | zero => exact .zero
  | succ _ => exact .zero

lemma isMinimalComplex_koszulStep {R : CommRing} (m : Ideal R) (C : ChainComplex R) (g : R.carrier)
    (hC : IsMinimalComplex m C) (hg : m.mem g) :
    IsMinimalComplex m (koszulStep C g) := by
  intro n x
  cases n with
  | zero =>
    dsimp only [koszulStep]
    apply inIdealMul_add
    · exact hC 0 x.1
    · exact inIdealMul_smul m (C.deg 0) g hg x.2
  | succ k =>
    dsimp only [koszulStep]
    apply inIdealMul_prod
    · apply inIdealMul_add
      · exact hC (k + 1) x.1
      · exact inIdealMul_smul m (C.deg (k + 1)) g hg x.2
    · exact inIdealMul_neg m (C.deg k) (hC k x.2)

lemma isMinimalComplex_koszul_of_mem {R : CommRing} (m : Ideal R) :
    ∀ {r : Nat} (f : Fin r → R.carrier),
    (∀ i : Fin r, m.mem (f i)) → IsMinimalComplex m (koszulComplex f)
  | 0, _, _ => isMinimalComplex_base m
  | r + 1, f, hf =>
    isMinimalComplex_koszulStep m (koszulComplex (finInit f)) (f ⟨r, Nat.lt_succ_self r⟩)
      (isMinimalComplex_koszul_of_mem m (finInit f) fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (hf ⟨r, Nat.lt_succ_self r⟩)

lemma isMinimalComplex_koszul_iff {R : CommRing} (m : Ideal R) (r : Nat) (f : Fin r → R.carrier) :
    IsMinimalComplex m (koszulComplex f) ↔ ∀ i : Fin r, m.mem (f i) := by
  constructor
  · intro hmin i
    rcases (koszul_im_d0 r f (f i)).mpr (idealGen_mem f i) with ⟨y, hy⟩
    rw [← hy]
    exact inIdealMul_koszulToRing m f (hmin 0 y)
  · exact isMinimalComplex_koszul_of_mem m f

lemma dga_d_zero {R : CommRing} (A : DGAlgebra R) : A.d A.mod.zero = A.mod.zero := by
  have h : A.mod.add (A.d A.mod.zero) (A.d A.mod.zero) = A.d A.mod.zero := by
    rw [← A.d_add, A.mod.zero_add]
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.d A.mod.zero)) u) h
  rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1

lemma dga_d_one {R : CommRing} (A : DGAlgebra R) : A.d A.one = A.mod.zero := by
  have h := A.d_mul A.one A.one
  rw [A.mul_one, A.mul_one, A.parity_one, A.one_mul] at h
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.d A.one)) u) h
  rw [A.mod.add_left_neg, ← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1.symm

lemma dga_mul_zero_l {R : CommRing} (A : DGAlgebra R) (b : A.mod.carrier) :
    A.mul A.mod.zero b = A.mod.zero := by
  have h : A.mod.add (A.mul A.mod.zero b) (A.mul A.mod.zero b) = A.mul A.mod.zero b := by
    rw [← A.right_distrib, A.mod.zero_add]
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.mul A.mod.zero b)) u) h
  rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1

lemma dga_mul_zero_r {R : CommRing} (A : DGAlgebra R) (a : A.mod.carrier) :
    A.mul a A.mod.zero = A.mod.zero := by
  have h : A.mod.add (A.mul a A.mod.zero) (A.mul a A.mod.zero) = A.mul a A.mod.zero := by
    rw [← A.left_distrib, A.mod.zero_add]
  have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.mul a A.mod.zero)) u) h
  rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
  exact h1

lemma dga_mul_neg_l {R : CommRing} (A : DGAlgebra R) (a b : A.mod.carrier) :
    A.mul (A.mod.neg a) b = A.mod.neg (A.mul a b) := by
  have hsum : A.mod.add (A.mul (A.mod.neg a) b) (A.mul a b) = A.mod.zero := by
    rw [← A.right_distrib, A.mod.add_left_neg, dga_mul_zero_l]
  have h1 := congrArg (fun u => A.mod.add u (A.mod.neg (A.mul a b))) hsum
  rw [A.mod.add_assoc, rmod_add_right_neg, rmod_add_zero, A.mod.zero_add] at h1
  exact h1

lemma dga_mul_neg_r {R : CommRing} (A : DGAlgebra R) (a b : A.mod.carrier) :
    A.mul a (A.mod.neg b) = A.mod.neg (A.mul a b) := by
  have hsum : A.mod.add (A.mul a (A.mod.neg b)) (A.mul a b) = A.mod.zero := by
    rw [← A.left_distrib, A.mod.add_left_neg, dga_mul_zero_r]
  have h1 := congrArg (fun u => A.mod.add u (A.mod.neg (A.mul a b))) hsum
  rw [A.mod.add_assoc, rmod_add_right_neg, rmod_add_zero, A.mod.zero_add] at h1
  exact h1

lemma inIdealMul_dga_mul_right {R : CommRing} (I : Ideal R) (A : DGAlgebra R)
    (b : A.mod.carrier) {z : A.mod.carrier} (hz : InIdealMul I A.mod z) :
    InIdealMul I A.mod (A.mul b z) := by
  induction hz with
  | zero =>
    rw [dga_mul_zero_r]
    exact .zero
  | smul_add r hr m y _ ih =>
    rw [A.left_distrib, A.mul_smul]
    exact .smul_add r hr (A.mul b m) (A.mul b y) ih

lemma tateAdjoinOdd_kill_and_minimal {R : CommRing} (m : Ideal R) (A : DGAlgebra R)
    (z : A.mod.carrier) (hz_d : A.d z = A.mod.zero) (hz_even : A.parity z = z)
    (hz_comm : ∀ a, A.mul z a = A.mul a z) :
    (∃ t : (tateAdjoinOdd A z hz_d hz_even hz_comm).mod.carrier,
      (tateAdjoinOdd A z hz_d hz_even hz_comm).d t = (z, A.mod.zero)) ∧
    (IsMinimalDGA m A → InIdealMul m A.mod z →
      IsMinimalDGA m (tateAdjoinOdd A z hz_d hz_even hz_comm)) := by
  constructor
  · refine ⟨(A.mod.zero, A.one), ?_⟩
    apply Prod.ext
    · dsimp only [tateAdjoinOdd]
      rw [dga_d_zero, A.parity_one, A.one_mul, A.mod.zero_add]
    · dsimp only [tateAdjoinOdd]
      exact dga_d_one A
  · intro hmin hz x
    dsimp only [tateAdjoinOdd]
    apply inIdealMul_prod
    · apply inIdealMul_add
      · exact hmin x.1
      · exact inIdealMul_dga_mul_right m A (A.parity x.2) hz
    · exact hmin x.2

lemma tateDivPowerDiff_sq_zero {R : CommRing} (A : DGAlgebra R) (z : A.mod.carrier)
    (hz_d : A.d z = A.mod.zero) (hz_odd : A.parity z = A.mod.neg z)
    (hz_sq : A.mul z z = A.mod.zero) (f : DivPowerCarrier A) :
    tateDivPowerDiff A z (tateDivPowerDiff A z f) = (divPowerMod A).zero := by
  apply Subtype.ext
  funext m
  dsimp only [tateDivPowerDiff, divPowerMod]
  rw [A.d_add, A.d_d, A.mod.zero_add, A.d_mul, hz_d, dga_mul_zero_r, rmod_add_zero,
      A.d_parity, dga_mul_neg_l, A.parity_add, A.parity_mul, A.parity_inv, hz_odd,
      dga_mul_neg_r, A.right_distrib, dga_mul_neg_l, A.mul_assoc, hz_sq, dga_mul_zero_r,
      rmod_neg_zero, rmod_add_zero, A.mod.add_left_neg]

lemma tateDivPowerDiff_kills {R : CommRing} (A : DGAlgebra R) (z : A.mod.carrier) :
    ∃ t : DivPowerCarrier A, tateDivPowerDiff A z t = divPowerEmbed A z := by
  refine ⟨⟨fun m => match m with | 0 => A.mod.zero | 1 => A.one | _ + 2 => A.mod.zero, ⟨1, fun m hm => by
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ _ => rfl⟩⟩, ?_⟩
  apply Subtype.ext
  funext m
  dsimp only [tateDivPowerDiff, divPowerEmbed]
  cases m with
  | zero =>
    dsimp only
    rw [dga_d_zero, A.parity_one, A.one_mul, A.mod.zero_add]
  | succ k =>
    have hp0 : A.parity A.mod.zero = A.mod.zero := by
      have h : A.mod.add (A.parity A.mod.zero) (A.parity A.mod.zero) = A.parity A.mod.zero := by
        rw [← A.parity_add, A.mod.zero_add]
      have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.parity A.mod.zero)) u) h
      rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
      exact h1
    cases k with
    | zero =>
      dsimp only
      rw [dga_d_one, hp0, dga_mul_zero_l, A.mod.zero_add]
    | succ _ =>
      dsimp only
      rw [dga_d_zero, hp0, dga_mul_zero_l, A.mod.zero_add]

def divPowerBasis {R : CommRing} (A : DGAlgebra R) (k : Nat) (a : A.mod.carrier) :
    DivPowerCarrier A :=
  ⟨fun m => if m = k then a else A.mod.zero, ⟨k, fun m hm => by
    have hne : m ≠ k := by omega
    dsimp only
    rw [if_neg hne]⟩⟩

lemma inIdealMul_divPowerBasis {R : CommRing} (I : Ideal R) (A : DGAlgebra R) (k : Nat)
    {a : A.mod.carrier} (ha : InIdealMul I A.mod a) :
    InIdealMul I (divPowerMod A) (divPowerBasis A k a) := by
  induction ha with
  | zero =>
    have h0 : divPowerBasis A k A.mod.zero = (divPowerMod A).zero := by
      apply Subtype.ext
      funext m
      dsimp only [divPowerBasis, divPowerMod]
      split <;> rfl
    rw [h0]
    exact .zero
  | smul_add r hr m y _ ih =>
    have hstep : divPowerBasis A k (A.mod.add (A.mod.smul r m) y) =
        (divPowerMod A).add ((divPowerMod A).smul r (divPowerBasis A k m)) (divPowerBasis A k y) := by
      apply Subtype.ext
      funext j
      dsimp only [divPowerBasis, divPowerMod]
      by_cases hj : j = k
      · rw [if_pos hj, if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj, if_neg hj, rmod_smul_zero, A.mod.zero_add]
    rw [hstep]
    exact @InIdealMul.smul_add R I (divPowerMod A) r hr (divPowerBasis A k m) (divPowerBasis A k y) ih

lemma inIdealMul_divPower_of_bound {R : CommRing} (I : Ideal R) (A : DGAlgebra R) :
    ∀ (N : Nat) (g : DivPowerCarrier A),
      (∀ m : Nat, N < m → g.1 m = A.mod.zero) →
      (∀ m : Nat, m ≤ N → InIdealMul I A.mod (g.1 m)) →
      InIdealMul I (divPowerMod A) g
  | 0, g, hbound, hmem => by
    have heq : g = divPowerBasis A 0 (g.1 0) := by
      apply Subtype.ext
      funext m
      dsimp only [divPowerBasis]
      cases m with
      | zero => rw [if_pos rfl]
      | succ k =>
        rw [if_neg (Nat.succ_ne_zero k)]
        exact hbound (k + 1) (Nat.succ_pos k)
    rw [heq]
    exact inIdealMul_divPowerBasis I A 0 (hmem 0 (Nat.le_refl 0))
  | N + 1, g, hbound, hmem => by
    let g' : DivPowerCarrier A :=
      ⟨fun m => if m = N + 1 then A.mod.zero else g.1 m, ⟨N, fun m hm => by
        dsimp only
        by_cases hm1 : m = N + 1
        · rw [if_pos hm1]
        · rw [if_neg hm1]
          exact hbound m (by omega)⟩⟩
    have hg'_bound : ∀ m : Nat, N < m → g'.1 m = A.mod.zero := fun m hm => by
      dsimp only [g']
      by_cases hm1 : m = N + 1
      · rw [if_pos hm1]
      · rw [if_neg hm1]
        exact hbound m (by omega)
    have hg'_mem : ∀ m : Nat, m ≤ N → InIdealMul I A.mod (g'.1 m) := fun m hm => by
      dsimp only [g']
      rw [if_neg (by omega)]
      exact hmem m (by omega)
    have ih := inIdealMul_divPower_of_bound I A N g' hg'_bound hg'_mem
    have hsplit : g = (divPowerMod A).add g' (divPowerBasis A (N + 1) (g.1 (N + 1))) := by
      apply Subtype.ext
      funext m
      dsimp only [g', divPowerBasis, divPowerMod]
      by_cases hm1 : m = N + 1
      · rw [if_pos hm1, if_pos hm1, A.mod.zero_add, hm1]
      · rw [if_neg hm1, if_neg hm1, rmod_add_zero]
    rw [hsplit]
    exact inIdealMul_add I (divPowerMod A) ih
      (inIdealMul_divPowerBasis I A (N + 1) (hmem (N + 1) (Nat.le_refl (N + 1))))

lemma tateDivPowerDiff_minimal {R : CommRing} (m : Ideal R) (A : DGAlgebra R) (z : A.mod.carrier)
    (hmin : IsMinimalDGA m A) (hz : InIdealMul m A.mod z) (f : DivPowerCarrier A) :
    InIdealMul m (divPowerMod A) (tateDivPowerDiff A z f) := by
  rcases f.2 with ⟨N, hN⟩
  apply inIdealMul_divPower_of_bound m A N (tateDivPowerDiff A z f)
  · intro k hk
    dsimp only [tateDivPowerDiff]
    have hp0 : A.parity A.mod.zero = A.mod.zero := by
      have h : A.mod.add (A.parity A.mod.zero) (A.parity A.mod.zero) = A.parity A.mod.zero := by
        rw [← A.parity_add, A.mod.zero_add]
      have h1 := congrArg (fun u => A.mod.add (A.mod.neg (A.parity A.mod.zero)) u) h
      rw [← A.mod.add_assoc, A.mod.add_left_neg, A.mod.zero_add] at h1
      exact h1
    rw [hN k hk, hN (k + 1) (by omega), dga_d_zero, hp0, dga_mul_zero_l, A.mod.zero_add]
  · intro k _
    dsimp only [tateDivPowerDiff]
    exact inIdealMul_add m A.mod (hmin (f.1 k)) (inIdealMul_dga_mul_right m A (A.parity (f.1 (k + 1))) hz)

lemma ideal_subset_of_minimal_resolution (R : CommRing) (m I : Ideal R) (C : ChainComplex R)
    (h0 : C.deg 0 = ringRMod R)
    (him : ∀ x : R.carrier,
      (∃ y : (C.deg 1).carrier, Eq.mp (congrArg RMod.carrier h0) ((C.d 0).toFun y) = x) ↔
      I.mem x)
    (hmin : IsMinimalComplex m C) : ∀ x, I.mem x → m.mem x := by
  intro x hx
  rcases (him x).mpr hx with ⟨y, hy⟩
  rw [← hy]
  exact inIdealMul_transport_ring m (C.deg 0) h0 ((C.d 0).toFun y) (hmin 0 y)

end OMA.P_mo_104447

theorem OMA.solution : type_of% @OMA.S_mo_104447.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R r f
    exact ⟨OMA.P_mo_104447.koszul_im_d0 r f, OMA.P_mo_104447.isAcyclicPositive_koszul f⟩
  · intro L r f
    exact OMA.P_mo_104447.isMinimalComplex_koszul_iff L.maxIdeal r f
  · intro L A z hz_d hz_even hz_comm
    exact OMA.P_mo_104447.tateAdjoinOdd_kill_and_minimal L.maxIdeal A z hz_d hz_even hz_comm
  · intro L A z hz_d hz_odd hz_sq
    refine ⟨?_, ?_, ?_⟩
    · exact OMA.P_mo_104447.tateDivPowerDiff_sq_zero A z hz_d hz_odd hz_sq
    · exact OMA.P_mo_104447.tateDivPowerDiff_kills A z
    · intro hmin hz f
      exact OMA.P_mo_104447.tateDivPowerDiff_minimal L.maxIdeal A z hmin hz f
  · exact OMA.P_mo_104447.ideal_subset_of_minimal_resolution
  · constructor
    · apply OMA.P_mo_104447.isAcyclicPositive_koszul
      intro k x hx
      have hemp : ∀ i : Fin k.val, False := fun i => by
        have hk : k.val < 1 := k.isLt
        have hi : i.val < k.val := i.isLt
        omega
      have hzero : ∀ {g : Fin k.val → intCommRing.carrier} {z : intCommRing.carrier},
          IdealGen (R := intCommRing) g z → z = intCommRing.zero := by
        intro g z hz
        cases hz with
        | zero => rfl
        | smul_add i => exact False.elim (hemp i)
      have hx' : intCommRing.mul (2 : Int) x = intCommRing.zero := hzero hx
      let x' : Int := x
      have hx'' : (2 : Int) * x' = 0 := hx'
      have hx0 : x' = 0 := by omega
      change IdealGen (R := intCommRing) (fun _ : Fin k.val => (2 : Int)) x
      have hx_eq : x = intCommRing.zero := hx0
      rw [hx_eq]
      exact .zero
    · intro C h0 him hmin
      have h2 : (intPrincipalIdeal 3).mem (2 : Int) :=
        OMA.P_mo_104447.ideal_subset_of_minimal_resolution
          intCommRing (intPrincipalIdeal 3) (intPrincipalIdeal 2) C h0 him hmin (2 : Int) ⟨(1 : Int), rfl⟩
      rcases h2 with ⟨k, hk⟩
      have hk' : (2 : Int) = 3 * k := hk
      omega
