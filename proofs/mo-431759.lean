import OMAStatements.S_mo_431759
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open OMA.S_mo_431759
open scoped BigOperators

namespace OMA.P_mo_431759

instance (k : CommRingK) : CommRing k.Carrier :=
  letI : Add k.Carrier := ⟨k.add⟩
  letI : Mul k.Carrier := ⟨k.mul⟩
  letI : Neg k.Carrier := ⟨k.neg⟩
  letI : Zero k.Carrier := ⟨k.zero⟩
  letI : One k.Carrier := ⟨k.one⟩
  CommRing.ofMinimalAxioms k.add_assoc k.zero_add k.add_left_neg k.mul_assoc
    k.mul_comm k.one_mul k.mul_add

lemma sumEq (k : CommRingK) {n : Nat} (f : Fin n → k.Carrier) :
    ringSum k f = ∑ i, f i := by
  induction n with
  | zero => rw [ringSum, Fin.sum_univ_zero]; rfl
  | succ n ih => rw [ringSum, Fin.sum_univ_castSucc, ih]; rfl

def algMap {k : CommRingK} (B : CommAlg k) : k.Carrier →+* B.ring.Carrier where
  toFun := B.structMap
  map_zero' := B.map_zero
  map_one' := B.map_one
  map_add' := B.map_add
  map_mul' := B.map_mul

lemma dualValid {k : CommRingK} {n : Nat} {H : FinHopfData k n} (h : IsCommHopf k H) :
    IsCommHopf k (dualHopf H) := by
  constructor
  · intro a b c r
    simpa only [dualHopf, k.mul_comm (H.comul r _ c)] using h.comul_coassoc r a b c
  · exact fun a b r => h.comul_cocomm r a b
  · intro a r
    simpa only [dualHopf, eq_comm, k.mul_comm (H.counit _)] using h.counit_left r a
  · intro r a b c
    simpa only [dualHopf, k.mul_comm (H.mul _ c r)] using h.mul_assoc a b c r
  · exact fun r a b => h.mul_comm a b r
  · intro r a
    simpa only [dualHopf, eq_comm, k.mul_comm (H.mul _ a _)] using h.unit_left a r
  · intro a b p q
    have hv := h.bialg_mul p q a b
    simp only [sumEq] at hv
    simp only [dualHopf, sumEq, k.mul_comm (H.comul _ a b)]
    rw [hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => k.mul_comm _ _
  · intro p q
    change ringSum k (fun r => k.mul (H.counit r) (H.mul p q r)) = _
    rw [show (fun r => k.mul (H.counit r) (H.mul p q r)) =
      (fun r => k.mul (H.mul p q r) (H.counit r)) from funext fun r => k.mul_comm _ _]
    exact h.bialg_counit_mul p q
  · intro a b
    simpa only [dualHopf, k.mul_comm (H.comul _ a b)] using h.bialg_unit a b
  · simpa only [dualHopf, k.mul_comm (H.counit _)] using h.bialg_counit_unit
  · intro r t
    have hv := h.antipode_left t r
    simp only [sumEq] at hv
    simp only [dualHopf, sumEq, k.mul_comm (H.unit r) (H.counit t)]
    refine Eq.trans ?_ hv
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    change H.mul a b r * (H.antipode s a * H.comul t s b) =
      H.comul t s b * (H.antipode s a * H.mul a b r)
    ring

lemma shift {k : CommRingK} {n : Nat} {H : FinHopfData k n} (B : CommAlg k)
    (h : IsCommHopf k H) (x : Fin n → B.ring.Carrier) :
    IsMultFormalPoint H B x ↔
      IsGroupLike H B (fun i => B.ring.add (hopfAlgUnit H B i) (x i)) := by
  let f := algMap B
  have u i j : (∑ r, f (H.comul r i j) * f (H.unit r)) = f (H.unit i) * f (H.unit j) := by
    simp only [← map_mul, ← map_sum, ← sumEq, mul_comm (H.comul _ i j)]
    exact congrArg f (h.bialg_unit i j)
  have e : (∑ r, f (H.counit r) * f (H.unit r)) = 1 := by
    simp only [← map_mul, ← map_sum, ← sumEq, mul_comm (H.counit _), ← map_one f]
    exact congrArg f h.bialg_counit_unit
  change ((∀ i j, ringSum B.ring (fun r => f (H.comul r i j) * x r) =
    x i * f (H.unit j) + f (H.unit i) * x j + x i * x j) ∧
    ringSum B.ring (fun r => f (H.counit r) * x r) = 0) ↔
    (∀ i j, ringSum B.ring (fun r => f (H.comul r i j) * (f (H.unit r) + x r)) =
    (f (H.unit i) + x i) * (f (H.unit j) + x j)) ∧
    ringSum B.ring (fun r => f (H.counit r) * (f (H.unit r) + x r)) = 1
  simp only [sumEq, mul_add, Finset.sum_add_distrib, u, e, add_mul]
  constructor <;> rintro ⟨ha, he⟩ <;> constructor
  · intro i j
    rw [ha]
    ring
  · simp [he]
  · intro i j
    linear_combination ha i j
  · linear_combination he

instance : DecidableEq F2Ring.Carrier := inferInstanceAs (DecidableEq (Fin 2))
instance : DecidableEq F4Ring.Carrier := inferInstanceAs (DecidableEq (Fin 4))

def matrix2 (i j : Fin 2) : F2Ring.Carrier :=
  if j.val = 0 ∨ i.val = 1 then F2Ring.one else F2Ring.zero

lemma f2iso : Nonempty (HopfIso F2Ring (dualHopf funF2Hopf) f2TruncPolyHopf) := by
  refine ⟨⟨matrix2, matrix2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel

lemma coeff (B : CommAlg F4Ring) (p : Prop) [Decidable p] (v : B.ring.Carrier) :
    B.ring.mul (B.structMap (if p then F4Ring.one else F4Ring.zero)) v =
      (if p then v else B.ring.zero) := by
  by_cases hp : p
  · simp [hp, B.map_one, B.ring.one_mul]
  · simp [hp, B.map_zero]
    exact zero_mul v

lemma selectCoord (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) (a : Fin 4) :
    ringSum B.ring (fun r => B.ring.mul
      (B.structMap (if a = r then F4Ring.one else F4Ring.zero)) (x r)) = x a := by
  simp only [sumEq, coeff]
  change (∑ r, if a = r then x r else (0 : B.ring.Carrier)) = x a
  simp

lemma pointMul (B : CommAlg F4Ring) (x y : Fin 4 → B.ring.Carrier) (r : Fin 4) :
    hopfAlgMul funF4Hopf B x y r = x r * y r := by
  simp only [hopfAlgMul, funF4Hopf, sumEq, coeff]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single r]
    · simp <;> rfl
    · intro j _ hj
      simp [hj, Ne.symm hj] <;> rfl
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i h
      exact (hi (h.1.trans h.2)).elim
    · rfl
  · simp

lemma pointPow (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) (m : Nat) (r : Fin 4) :
    hopfAlgPow funF4Hopf B x m r = x r ^ m := by
  induction m with
  | zero => exact B.map_one
  | succ m ih => rw [hopfAlgPow, pointMul, ih, pow_succ]

lemma counit4 (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) :
    ringSum B.ring (fun r => B.ring.mul
      (B.structMap (funF4Hopf.counit r)) (x r)) = x 0 := by
  simpa only [funF4Hopf, Fin.ext_iff, Fin.val_zero, eq_comm] using selectCoord B x 0

lemma point4 (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) :
    IsFaltingsF4DualPoint B x ↔
      (∀ i, x i = algMap B i * x 1) ∧ x 1 ^ 4 = 0 := by
  unfold IsFaltingsF4DualPoint
  rw [counit4]
  simp only [funext_iff, pointPow]
  simp only [funF4Hopf, selectCoord, B.map_one, B.ring.mul_one, B.ring.one_mul]
  change (x 0 = 0 ∧ (∀ i j, x (f4Add i j) = x i + x j) ∧
    (∀ c a, x (f4Mul c a) = algMap B c * x a) ∧ (∀ r, x r ^ 4 = 0)) ↔ _
  constructor
  · rintro ⟨_, _, h, hp⟩
    exact ⟨fun i => by simpa only [show f4Mul i 1 = i from F4Ring.mul_one i] using h i 1, hp 1⟩
  · rintro ⟨h, hp⟩
    have hr (i : Fin 4) : x i ^ 4 = 0 := by rw [h i, mul_pow, hp, mul_zero]
    refine ⟨?_, ?_, ?_, hr⟩
    · rw [h 0, show (0 : Fin 4) = (0 : F4Ring.Carrier) from rfl, map_zero, zero_mul]
    · intro i j
      rw [h (f4Add i j), h i, h j]
      change B.structMap (F4Ring.add i j) * x 1 = B.structMap i * x 1 + B.structMap j * x 1
      exact (congrArg (fun v : B.ring.Carrier => v * x 1) (B.map_add i j)).trans (add_mul _ _ _)
    · intro c a
      rw [h (f4Mul c a), h a]
      change B.structMap (F4Ring.mul c a) * x 1 = B.structMap c * (B.structMap a * x 1)
      exact (congrArg (fun v : B.ring.Carrier => v * x 1) (B.map_mul c a)).trans (mul_assoc _ _ _)

lemma truncCoeff (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) (i j : Fin 4) :
    ringSum B.ring (fun r => B.ring.mul (B.structMap (f4TruncPolyHopf.mul i j r)) (x r)) =
      if h : i.val + j.val < 4 then x ⟨i.val + j.val, h⟩ else 0 := by
  simp only [f4TruncPolyHopf, sumEq, coeff]
  split
  · rename_i h
    simpa only [sumEq, coeff, Fin.ext_iff] using selectCoord B x ⟨i.val + j.val, h⟩
  · rename_i h
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg (show i.val + j.val ≠ r.val by omega)]
    rfl

lemma alg4 (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) :
    IsHopfAlgHom f4TruncPolyHopf B x ↔
      (∀ i, x i = x 1 ^ i.val) ∧ x 1 ^ 4 = 0 := by
  have e := counit4 B x
  change ringSum B.ring (fun r => B.ring.mul (B.structMap (f4TruncPolyHopf.unit r)) (x r)) = x 0 at e
  simp only [IsHopfAlgHom, truncCoeff, e]
  change ((∀ i j, x i * x j =
    if h : i.val + j.val < 4 then x ⟨i.val + j.val, h⟩ else 0) ∧ x 0 = 1) ↔ _
  constructor
  · rintro ⟨h, h0⟩
    have h2 : x 1 * x 1 = x 2 := h 1 1
    have h3 : x 2 * x 1 = x 3 := h 2 1
    have h4 : x 3 * x 1 = 0 := h 3 1
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact h0
      · exact (pow_one _).symm
      · exact h2.symm.trans (pow_two _).symm
      · rw [show x (⟨3, by decide⟩ : Fin 4) = x 3 from rfl, ← h3, ← h2]
        simp only [pow_succ, pow_zero, one_mul]
    · rw [← h3, ← h2] at h4
      simpa only [pow_succ, pow_zero, one_mul] using h4
  · rintro ⟨h, hp⟩
    refine ⟨?_, h 0⟩
    intro i j
    rw [h i, h j, ← pow_add]
    split
    · rename_i hi
      exact (h ⟨i.val + j.val, hi⟩).symm
    · rename_i hle
      have he : i.val + j.val = 4 + (i.val + j.val - 4) := by omega
      rw [he, pow_add, hp, zero_mul]

lemma equiv4 (B : CommAlg F4Ring) :
    ∃ (f : {x // IsFaltingsF4DualPoint B x} → {x // IsHopfAlgHom f4TruncPolyHopf B x})
      (g : {x // IsHopfAlgHom f4TruncPolyHopf B x} → {x // IsFaltingsF4DualPoint B x}),
      (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) := by
  have eval (v : B.ring.Carrier) : algMap B (1 : Fin 4) * v = v := by
    change algMap B (1 : F4Ring.Carrier) * v = v
    rw [map_one, one_mul]
  refine ⟨fun x => ⟨fun i => x.val 1 ^ i.val, (alg4 B _).mpr ?_⟩,
    fun x => ⟨fun i => algMap B i * x.val 1, (point4 B _).mpr ?_⟩, ?_, ?_⟩
  · simp only [Fin.val_one, pow_one]
    exact ⟨fun _ => True.intro, ((point4 B _).mp x.property).2⟩
  · simp only [eval]
    exact ⟨fun _ => True.intro, ((alg4 B _).mp x.property).2⟩
  · intro x
    apply Subtype.ext
    funext i
    simpa only [Fin.val_one, pow_one] using (((point4 B _).mp x.property).1 i).symm
  · intro x
    apply Subtype.ext
    funext i
    simpa only [eval] using (((alg4 B _).mp x.property).1 i).symm

lemma mapPow {n m : Nat} {H : FinHopfData F4Ring n} {K : FinHopfData F4Ring m}
    (f : HopfRingHom F4Ring H K) (x : Fin n → F4Ring.Carrier) (p : Nat) :
    f.toFun (hopfAlgPow H (selfAlg F4Ring) x p) =
      hopfAlgPow K (selfAlg F4Ring) (f.toFun x) p := by
  induction p with
  | zero => exact f.map_one
  | succ p ih =>
    change f.toFun (hopfAlgMul H (selfAlg F4Ring) (hopfAlgPow H (selfAlg F4Ring) x p) x) =
      hopfAlgMul K (selfAlg F4Ring) (hopfAlgPow K (selfAlg F4Ring) (f.toFun x) p) (f.toFun x)
    exact (f.map_mul _ _).trans (congrArg (fun z => hopfAlgMul K (selfAlg F4Ring) z (f.toFun x)) ih)

abbrev D := dualHopf funF4Hopf
abbrev C := F4Ring.Carrier
abbrev V := Fin 4 → C
abbrev A := selfAlg F4Ring
abbrev mulD (x y : V) : V := hopfAlgMul D A x y
abbrev unitD : V := hopfAlgUnit D A
abbrev powD (x : V) (n : Nat) : V := hopfAlgPow D A x n
abbrev powT (x : V) (n : Nat) : V := hopfAlgPow f4TruncPolyHopf A x n
abbrev augD (x : V) : C := ringSum F4Ring (fun r => F4Ring.mul (D.counit r) (x r))

def scale (a : C) (x : V) : V := fun r => a * x r

lemma mulScale (a : C) (x y : V) : mulD (scale a x) y = scale a (mulD x y) := by
  funext r
  change ringSum F4Ring (fun i => ringSum F4Ring (fun j =>
    D.mul i j r * ((a * x i) * y j))) =
    a * ringSum F4Ring (fun i => ringSum F4Ring (fun j => D.mul i j r * (x i * y j)))
  simp only [sumEq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def asC (a : Fin 4) : C := a

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma unitMulD (x : V) : mulD unitD x = x := by
  have h : ∀ (z : Fin 4 → Fin 4) (r : Fin 4), mulD unitD z r = asC (z r) := by
    simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
    decide +kernel
  exact funext (h x)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
lemma squareD (x : V) : mulD x x = scale (augD x ^ 2) unitD := by
  have h : ∀ (z : Fin 4 → Fin 4) (r : Fin 4),
      mulD z z r = scale (augD z ^ 2) unitD r := by
    simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
    decide +kernel
  exact funext (h x)

lemma evenD (x : V) (m : Nat) : powD x (2 * m) = scale ((augD x ^ 2) ^ m) unitD := by
  induction m with
  | zero =>
    funext r
    change unitD r = ((augD x ^ 2) ^ (0 : Nat)) * unitD r
    rw [pow_zero, one_mul]
  | succ m ih =>
    change mulD (mulD (powD x (2 * m)) x) x = scale ((augD x ^ 2) ^ (m + 1)) unitD
    rw [ih, mulScale, unitMulD, mulScale, squareD, pow_succ (augD x ^ 2) m]
    funext r
    exact (mul_assoc _ _ _).symm

instance : Fintype C := inferInstanceAs (Fintype (Fin 4))

lemma periodicD (x : V) : powD x 8 = powD x 2 := by
  have h : ∀ a : C, (a ^ (2 : Nat)) ^ (4 : Nat) = a ^ (2 : Nat) := by
    decide +kernel
  change powD x (2 * 4) = powD x (2 * 1)
  rw [evenD x 4, evenD x 1, pow_one]
  exact congrArg (fun a => scale a unitD) (h (augD x))

lemma augSquareD (x : V) (h : augD x = F4Ring.zero) : powD x 2 = (fun _ => F4Ring.zero) := by
  change powD x (2 * 1) = _
  rw [evenD x 1, h]
  funext r
  change (((0 : C) ^ (2 : Nat)) ^ (1 : Nat)) * unitD r = 0
  simp

abbrev X : V := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero

lemma Xtwo : powT X 2 ≠ (fun _ => F4Ring.zero) := by
  have h : powT X 2 2 ≠ F4Ring.zero := by decide +kernel
  exact fun he => h (congrFun he 2)

lemma Xeight : powT X 8 = (fun _ => F4Ring.zero) := by
  have h : ∀ r, powT X 4 r = F4Ring.zero := by decide +kernel
  have hz (n : Nat) : powT X (4 + n) = (fun _ => F4Ring.zero) := by
    induction n with
    | zero => exact funext h
    | succ n ih =>
      change hopfAlgMul f4TruncPolyHopf A (powT X (4 + n)) X = _
      rw [ih]
      funext r
      change ringSum F4Ring (fun i => ringSum F4Ring (fun j =>
        f4TruncPolyHopf.mul i j r * (0 * X j))) = 0
      simp [sumEq]
  exact hz 4

lemma validFun2 : IsCommHopf F2Ring funF2Hopf := by constructor <;> decide +kernel
lemma validTrunc2 : IsCommHopf F2Ring f2TruncPolyHopf := by constructor <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma validFun4 : IsCommHopf F4Ring funF4Hopf := by constructor <;> decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
lemma validTrunc4 : IsCommHopf F4Ring f4TruncPolyHopf := by constructor <;> decide +kernel

end OMA.P_mo_431759

open OMA.P_mo_431759

theorem OMA.solution : type_of% @OMA.S_mo_431759.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k n H h
    refine ⟨dualValid h, rfl, ?_⟩
    intro B φ ψ
    exact ⟨and_congr_left' (forall_congr' fun _ => forall_congr' fun _ => eq_comm), rfl⟩
  · intro k n H B h
    refine ⟨fun x => (shift B h x).mp, ?_⟩
    intro g hg
    apply (shift B h _).mpr
    convert hg using 1
    ext i
    change ((hopfAlgUnit H B i : B.ring.Carrier) + (g i + -hopfAlgUnit H B i)) = g i
    abel
  · exact ⟨validFun2, validTrunc2, f2iso⟩
  · refine ⟨validFun4, validTrunc4, equiv4, periodicD, augSquareD, ⟨Xtwo, Xeight⟩, ?_⟩
    intro f hf
    apply Xtwo
    rw [← Xeight]
    apply hf
    rw [mapPow, mapPow]
    exact (periodicD _).symm
