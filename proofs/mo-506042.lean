import OMAStatements.S_mo_506042
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic

open OMA.S_mo_506042

namespace OMA.P_mo_506042

instance (A : AbGroup) : AddCommGroup A.Carrier := by
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  exact { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.neg_add_cancel with
          add_comm := A.add_comm }

abbrev ah {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  { toFun := f.toFun, map_zero' := f.map_zero, map_add' := f.map_add }

lemma ah_sub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := map_sub (ah f) x y

lemma ag_zero (A : AbGroup) : (0 : A.Carrier) = A.zero := rfl

def comp {A B C : AbGroup} (f : AbHom B C) (g : AbHom A B) : AbHom A C :=
  ⟨fun x => f.toFun (g.toFun x), by rw [g.map_zero, f.map_zero],
    fun x y => by rw [g.map_add, f.map_add]⟩

lemma reduced {A B C : AbGroup} (b : AbHom A B) (s : AbHom B A) (d : AbHom A C)
    (bs : ∀ x, b.toFun (s.toFun x) = x) (ds : ∀ x, d.toFun (s.toFun x) = C.zero)
    (a : A.Carrier) : ∃ t, b.toFun t = B.zero ∧ d.toFun t = d.toFun a := by
  refine ⟨a - s.toFun (b.toFun a), ?_, ?_⟩
  · rw [ah_sub, ← ag_zero B, sub_eq_zero, bs]
  · rw [ah_sub, ds, ← ag_zero C, sub_zero]

lemma pushFormula (S : QuillenGysinSetup) (q : Int) (x : (S.hPt q).Carrier) :
    (S.pPush q).toFun x = S.mul0BZ q S.divK ((S.cStar q).toFun x) := by
  simpa only [S.pStar_cStar, S.one_mul0Pt, S.quillen_torsor_one] using
    S.proj_pPush q S.onePt ((S.cStar q).toFun x)

lemma square (S : QuillenGysinSetup) (q : Int) (u : (S.hS0 (q + 1)).Carrier) :
    S.gysinBoundaryL q ((S.pSPush (q + 1)).toFun u) =
      (S.pPush q).toFun (S.gysinBoundary0 q u) := by
  unfold QuillenGysinSetup.gysinBoundaryL QuillenGysinSetup.gysinBoundary0
  rw [← S.push_delta, ← S.thomInv0_right q ((S.delta0 q).toFun u),
    ← S.thom_natural, S.proj_pTildePush, S.base_change, S.thomInvL_left,
    S.thom_natural, S.thomInv0_left]

lemma suspension (S : QuillenGysinSetup) (q : Int) (x : (S.hPt q).Carrier) :
    ∃ u : (S.hS0 (q + 1)).Carrier,
      ((S.b0 (q + 1)).toFun u = (S.hPt (q + 1)).zero ∧ S.gysinBoundary0 q u = x) ∧
      ∀ u' : (S.hS0 (q + 1)).Carrier,
        (S.b0 (q + 1)).toFun u' = (S.hPt (q + 1)).zero →
        S.gysinBoundary0 q u' = x → u' = u := by
  have disk (d : (S.hD0 (q + 1)).Carrier) :
      (S.b0 (q + 1)).toFun ((S.i0 (q + 1)).toFun d) = (S.z0 (q + 1)).toFun d := by
    simpa only [S.piD0_z0] using S.b0_section (q + 1) ((S.z0 (q + 1)).toFun d)
  have kill (d : (S.hD0 (q + 1)).Carrier)
      (hd : (S.b0 (q + 1)).toFun ((S.i0 (q + 1)).toFun d) = (S.hPt (q + 1)).zero) :
      d = (S.hD0 (q + 1)).zero := by
    rw [disk] at hd
    rw [← S.piD0_z0 _ d, hd, (S.piD0 _).map_zero]
  let w := S.relMul0 q S.u0 ((S.piD0 q).toFun x)
  have hj : (S.j0 (q + 2)).toFun w = (S.hD0 (q + 2)).zero := by
    have h := S.b0_section (q + 2) ((S.z0 (q + 2)).toFun ((S.j0 (q + 2)).toFun w))
    rw [S.piD0_z0, S.i0_j0, (S.b0 _).map_zero] at h
    rw [← S.piD0_z0 _ ((S.j0 (q + 2)).toFun w), ← h, (S.piD0 _).map_zero]
  obtain ⟨a, ha⟩ := (S.exact_0_at_Pair q w).mp hj
  obtain ⟨u, bu, du⟩ := reduced (S.b0 _) (comp (S.i0 _) (S.piD0 _)) (S.delta0 q)
    (S.b0_section _) (fun t => (S.exact_0_at_S0 q _).mpr ⟨_, rfl⟩) a
  have hu : S.gysinBoundary0 q u = x := by
    unfold QuillenGysinSetup.gysinBoundary0
    rw [du, ha, S.thomInv0_left]
  refine ⟨u, ⟨bu, hu⟩, ?_⟩
  intro u' bu' hu'
  have hδ : (S.delta0 q).toFun u' = (S.delta0 q).toFun u := by
    rw [← S.thomInv0_right q ((S.delta0 q).toFun u'),
      ← S.thomInv0_right q ((S.delta0 q).toFun u)]
    change S.relMul0 q S.u0 ((S.piD0 q).toFun (S.gysinBoundary0 q u')) =
      S.relMul0 q S.u0 ((S.piD0 q).toFun (S.gysinBoundary0 q u))
    rw [hu', hu]
  have hd : (S.delta0 q).toFun (u' - u) = (S.hPair0 (q + 2)).zero := by
    rw [ah_sub, ← ag_zero (S.hPair0 (q + 2)), sub_eq_zero]
    exact hδ
  obtain ⟨d, h⟩ := (S.exact_0_at_S0 q (u' - u)).mp hd
  have hb : (S.b0 (q + 1)).toFun ((S.i0 (q + 1)).toFun d) = (S.hPt (q + 1)).zero := by
    rw [h, ah_sub, ← ag_zero (S.hPt (q + 1)), sub_eq_zero]
    exact bu'.trans bu.symm
  exact sub_eq_zero.mp (h.symm.trans (by rw [kill d hb, (S.i0 _).map_zero, ag_zero]))

lemma exactness (S : QuillenGysinSetup) (q : Int) (y : (S.hBZ q).Carrier) :
    S.mul2BZ q S.eulerClass y = (S.hBZ (q + 2)).zero ↔
    ∃ x, S.mul0BZ q S.divK ((S.cStar q).toFun x) = y := by
  let w := S.relMulL q S.uL ((S.piDL q).toFun y)
  have he : (S.zL (q + 2)).toFun ((S.jL (q + 2)).toFun w) = S.mul2BZ q S.eulerClass y :=
    S.zL_jL_relMulL q S.uL y
  constructor
  · intro hy
    have hj : (S.jL (q + 2)).toFun w = (S.hDL (q + 2)).zero := by
      rw [← S.piDL_zL _ ((S.jL (q + 2)).toFun w), he, hy, (S.piDL _).map_zero]
    obtain ⟨a, ha⟩ := (S.exact_L_at_Pair q w).mp hj
    obtain ⟨t, bt, dt⟩ := reduced (S.bL _)
      (comp (S.iL _) (comp (S.piDL _) (S.cStar _))) (S.deltaL q)
      (S.bL_section _) (fun x => S.deltaL_iL q _) a
    obtain ⟨u, _, hu⟩ := S.pSPush_reduced_surj _ t bt
    refine ⟨S.gysinBoundary0 q u, ?_⟩
    rw [← pushFormula, ← square, hu]
    unfold QuillenGysinSetup.gysinBoundaryL
    rw [dt, ha, S.thomInvL_left]
  · rintro ⟨x, hx⟩
    obtain ⟨u, ⟨_, hu⟩, _⟩ := suspension S q x
    have h : S.gysinBoundaryL q ((S.pSPush (q + 1)).toFun u) = y := by
      rw [square, hu, pushFormula, hx]
    have hd : (S.deltaL q).toFun ((S.pSPush (q + 1)).toFun u) = w := by
      rw [← S.thomInvL_right q ((S.deltaL q).toFun ((S.pSPush (q + 1)).toFun u))]
      change S.relMulL q S.uL ((S.piDL q).toFun (S.gysinBoundaryL q _)) = w
      rw [h]
    rw [← he, (S.exact_L_at_Pair q w).mpr ⟨_, hd⟩, (S.zL _).map_zero]

abbrev pack (A : Type) [AddCommGroup A] : AbGroup :=
  ⟨A, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩

abbrev I := pack Int
abbrev D := pack (Int × Int)

def idHom (A : AbGroup) : AbHom A A := ⟨id, rfl, fun _ _ => rfl⟩
def firstCoord : AbHom D I := ⟨Prod.fst, rfl, fun _ _ => rfl⟩
def secondCoord : AbHom D I := ⟨Prod.snd, rfl, fun _ _ => rfl⟩
def insertFirst : AbHom I D :=
  ⟨fun x => (x, 0), rfl, fun _ _ => by change (_, 0) = (_, 0 + (0 : Int)); simp⟩
def keepSecond : AbHom D D :=
  ⟨fun x => (0, x.2), rfl, fun _ _ => by change (0, _) = (0 + (0 : Int), _); simp⟩

def exampleSetup : QuillenGysinSetup where
  hPt := fun _ => I
  hBZ := fun _ => D
  hDL := fun _ => D
  hSL := fun _ => D
  hPairL := fun _ => D
  hD0 := fun _ => I
  hS0 := fun _ => D
  hPair0 := fun _ => I
  onePt := (1 : Int)
  mul0Pt := fun _ _ x => x
  one_mul0Pt := fun _ _ => rfl
  mul0BZ := fun _ _ x => (x.1, 0)
  mul2BZ := fun _ _ x => (0, x.2)
  relMulL := fun _ _ x => x
  relMul0 := fun _ _ x => x
  cStar := fun _ => insertFirst
  pStar := fun _ => firstCoord
  pStar_cStar := fun _ _ => rfl
  piDL := fun _ => idHom D
  zL := fun _ => idHom D
  zL_piDL := fun _ _ => rfl
  piDL_zL := fun _ _ => rfl
  iL := fun _ => comp insertFirst firstCoord
  jL := fun _ => keepSecond
  deltaL := fun _ => comp insertFirst secondCoord
  bL := fun _ => firstCoord
  bL_section := fun _ _ => rfl
  piD0 := fun _ => idHom I
  z0 := fun _ => idHom I
  z0_piD0 := fun _ _ => rfl
  piD0_z0 := fun _ _ => rfl
  i0 := fun _ => insertFirst
  j0 := fun _ => ⟨fun _ => 0, rfl, fun _ _ => rfl⟩
  delta0 := fun _ => secondCoord
  b0 := fun _ => firstCoord
  b0_section := fun _ _ => rfl
  pTildePairStar := fun _ => firstCoord
  uL := (0, 1)
  u0 := 0
  thom_natural := rfl
  thomInvL := fun _ => idHom D
  thomInvL_left := fun _ _ => rfl
  thomInvL_right := fun _ _ => rfl
  thomInv0 := fun _ => idHom I
  thomInv0_left := fun _ _ => rfl
  thomInv0_right := fun _ _ => rfl
  zL_jL_relMulL := fun _ _ _ => rfl
  deltaL_iL := fun _ _ => rfl
  exact_L_at_Pair := by
    rintro q ⟨a, b⟩
    change ((0, b) : Int × Int) = (0, 0) ↔ ∃ s : Int × Int, (s.2, 0) = (a, b)
    simp only [Prod.mk.injEq, true_and]
    exact ⟨fun h => ⟨(0, a), rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  exact_0_at_S0 := by
    rintro q ⟨a, b⟩
    change b = 0 ↔ ∃ d : Int, (d, 0) = (a, b)
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨a, rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  exact_0_at_Pair := fun _ w => ⟨fun _ => ⟨(0, w), rfl⟩, fun _ => rfl⟩
  i0_j0 := fun _ _ => rfl
  pPush := fun _ => insertFirst
  pDPush := fun _ => insertFirst
  pTildePush := fun _ => insertFirst
  pSPush := fun _ => idHom D
  divK := (1, 0)
  proj_pPush := fun _ _ _ => rfl
  proj_pTildePush := fun _ _ _ => rfl
  base_change := fun _ _ => rfl
  push_delta := fun _ _ => rfl
  quillen_torsor_one := rfl
  pSPush_reduced_maps := fun _ _ h => h
  pSPush_reduced_surj := fun _ t h => ⟨t, h, rfl⟩

instance (R : CommRingData) : CommRing R.Carrier := by
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  exact CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.neg_add_cancel
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

open PowerSeries in
lemma mk_mul (R : CommRingData) (f g : FPS R) :
    mk (fpsMul R f g) = mk f * mk g := by
  ext n
  rw [coeff_mk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk f) * coeff j (mk g))]
  simp only [coeff_mk]
  unfold fpsMul
  generalize n = m at ⊢
  suffices ∀ (a : Nat → R.Carrier) (m : Nat),
      sumTo R a m = ∑ i ∈ Finset.range (m + 1), a i by
    exact this _ _
  intro a m
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    rw [Finset.sum_range_succ, sumTo]
    change sumTo R a m + a (m + 1) = _
    rw [ih]

open PowerSeries in
lemma mk_var (R : CommRingData) : mk (fpsVar R) = X := by
  ext (_ | _ | n) <;> simp [fpsVar, coeff_X] <;> rfl

@[simp] lemma ring_zero_mul (R : CommRingData) (x : R.Carrier) : R.mul R.zero x = R.zero :=
  zero_mul x
@[simp] lemma ring_mul_zero (R : CommRingData) (x : R.Carrier) : R.mul x R.zero = R.zero :=
  mul_zero x
@[simp] lemma ring_mul_one (R : CommRingData) (x : R.Carrier) : R.mul x R.one = x :=
  mul_one x
@[simp] lemma ring_add_zero (R : CommRingData) (x : R.Carrier) : R.add x R.zero = x :=
  add_zero x

lemma series_zero (R : CommRingData) (F : FormalGroupLaw R) (k : Nat) :
    kSeries R F k 0 = R.zero := by
  cases k <;> simp [kSeries, fpsZero, fpsEvalFGL, sumTo, F.coeff_zero_zero]

lemma series_one (R : CommRingData) (F : FormalGroupLaw R) (k : Nat) :
    kSeries R F k 1 = natCast R k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [kSeries, natCast, fpsEvalFGL, sumTo, fpsPow, fpsMul, fpsOne, fpsVar,
      F.coeff_zero_zero, F.coeff_one_zero, F.coeff_zero_one, R.one_mul, R.zero_add, ih, R.add_comm]

open PowerSeries in
lemma series_exact (R : CommRingData) (F : FormalGroupLaw R) (k : Nat) :
    kSeries R F k = fpsMul R (fpsVar R) (dividedKSeries R F k) ∧
    dividedKSeries R F k 0 = natCast R k ∧
    ∀ f : FPS R,
      (∃ g : FPS R, fpsMul R (fpsVar R) f = fpsMul R (kSeries R F k) g) ↔
        (∃ (c : R.Carrier) (h : FPS R),
          f = fpsAdd R (fpsScale R c (dividedKSeries R F k)) (fpsMul R (kSeries R F k) h)) := by
  let p := mk (dividedKSeries R F k)
  have hK : mk (kSeries R F k) = X * p := by
    ext (_ | n)
    · rw [coeff_mk, coeff_zero_X_mul]
      exact series_zero R F k
    · simp [p, coeff_succ_X_mul, dividedKSeries]
  have inj : Function.Injective (mk : FPS R → PowerSeries R.Carrier) :=
    fun _ _ h => funext (fun n => by simpa only [coeff_mk] using congrArg (coeff n) h)
  have addMk (a b : FPS R) : mk (fpsAdd R a b) = mk a + mk b := by
    ext n
    simp only [coeff_mk, map_add]
    rfl
  have scaleMk (c : R.Carrier) : mk (fpsScale R c (dividedKSeries R F k)) = C c * p := by
    ext n
    simp only [coeff_mk, coeff_C_mul, p]
    rfl
  refine ⟨inj (by rw [mk_mul, mk_var]; exact hK), series_one R F k, ?_⟩
  intro f
  constructor
  · rintro ⟨g, hg⟩
    have eq : X * mk f = mk (kSeries R F k) * mk g := by simpa only [mk_mul, mk_var] using congrArg mk hg
    have key : mk f = p * mk g := by
      rw [hK, mul_assoc] at eq
      exact X_pow_mul_injective (k := 1) (by simpa using eq)
    refine ⟨constantCoeff (mk g), fun n => coeff (n + 1) (mk g), inj ?_⟩
    rw [addMk, scaleMk, mk_mul, key]
    conv_lhs => rw [eq_X_mul_shift_add_const (mk g)]
    rw [mul_add, hK]
    ac_rfl
  · rintro ⟨c, h, hf⟩
    refine ⟨fun n => coeff n (C c + X * mk h), inj ?_⟩
    have rep (a : PowerSeries R.Carrier) : mk (fun n => coeff n a) = a := by ext n; simp
    have eq : mk f = C c * p + mk (kSeries R F k) * mk h := by
      simpa only [addMk, scaleMk, mk_mul] using congrArg mk hf
    rw [mk_mul, mk_var, mk_mul, rep, eq, mul_add, mul_add, hK]
    congr 1 <;> ac_rfl

end OMA.P_mo_506042

open OMA.P_mo_506042

theorem OMA.solution : type_of% @OMA.S_mo_506042.main := by
  refine ⟨fun S q => ⟨pushFormula S q, suspension S q, ?_⟩, exactness, ?_, series_exact⟩
  · intro x u _ hu
    rw [square, hu, pushFormula]
  · intro k hk
    refine ⟨exampleSetup, ?_, ?_⟩
    · change ((0, 1) : Int × Int) ≠ (0, 0)
      decide
    · change ((1, 0) : Int × Int) ≠ (0, 0)
      decide
