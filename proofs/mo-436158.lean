import OMAStatements.S_mo_436158
import Mathlib.Tactic.Abel

open OMA.S_mo_436158

namespace OMA.P_mo_436158

def nsm (A : AbGrp) : Nat → A.carrier → A.carrier
  | 0, _ => A.zero
  | n + 1, a => A.add (nsm A n a) a

def zsm (A : AbGrp) : Int → A.carrier → A.carrier
  | Int.ofNat n, a => nsm A n a
  | Int.negSucc n, a => A.neg (nsm A (n+1) a)

instance instACG (A : AbGrp) : AddCommGroup A.carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsm A
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsm A
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem add_def (A : AbGrp) (a b : A.carrier) : A.add a b = a + b := rfl
theorem neg_def (A : AbGrp) (a : A.carrier) : A.neg a = -a := rfl
theorem zero_def (A : AbGrp) : A.zero = 0 := rfl

theorem hom_add {A B : AbGrp} (f : AbHom A B) (a b : A.carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
theorem hom_neg {A B : AbGrp} (f : AbHom A B) (a : A.carrier) :
    f.toFun (-a) = -f.toFun a := f.map_neg a
theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := f.map_zero
theorem hom_sub {A B : AbGrp} (f : AbHom A B) (a b : A.carrier) :
    f.toFun (a - b) = f.toFun a - f.toFun b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hom_add, hom_neg]

theorem rel_of_eq {X : Type} {A B : AbGrp} (val : X → A.carrier) (f : AbHom B A) {u v : X}
    (h : Quot.mk (fun a b => ∃ y, A.add (val a) (A.neg (val b)) = f.toFun y) u =
      Quot.mk (fun a b => ∃ y, A.add (val a) (A.neg (val b)) = f.toFun y) v) :
    ∃ y, val u - val v = f.toFun y := by
  have hF : ∀ a b : X, (∃ y, A.add (val a) (A.neg (val b)) = f.toFun y) →
      (∃ y, val u - val a = f.toFun y) = (∃ y, val u - val b = f.toFun y) := by
    rintro a b ⟨y0, hy0⟩
    simp only [add_def, neg_def] at hy0
    apply propext
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y + y0, ?_⟩
      rw [hom_add, ← hy, ← hy0]; abel
    · rintro ⟨y, hy⟩
      refine ⟨y - y0, ?_⟩
      rw [hom_sub, ← hy, ← hy0]; abel
  have h2 : (∃ y, val u - val u = f.toFun y) = (∃ y, val u - val v = f.toFun y) :=
    congrArg (Quot.lift (fun w => ∃ y, val u - val w = f.toFun y) hF) h
  rw [← h2]
  exact ⟨0, by rw [hom_zero, sub_self]⟩

theorem hc_rel {M : MixedComplex} {n : Nat} {u v : HCCycle M n}
    (h : (Quot.mk (HCRel M n) u : HC M n) = Quot.mk (HCRel M n) v) :
    ∃ y, hcVal u - hcVal v = (ccDHom M n).toFun y :=
  rel_of_eq (@hcVal M n) (ccDHom M n) h

theorem hh_rel {M : MixedComplex} {n : Nat} {u v : HHCycle M n}
    (h : (Quot.mk (HHRel M n) u : HH M n) = Quot.mk (HHRel M n) v) :
    ∃ y, hhVal u - hhVal v = (M.d n).toFun y :=
  rel_of_eq (@hhVal M n) (M.d n) h

theorem hc_sound {M : MixedComplex} {n : Nat} {u v : HCCycle M n} (y : (ccGrp M (n+1)).carrier)
    (h : hcVal u - hcVal v = (ccDHom M n).toFun y) :
    (Quot.mk (HCRel M n) u : HC M n) = Quot.mk (HCRel M n) v := Quot.sound ⟨y, h⟩

theorem hh_sound {M : MixedComplex} {n : Nat} {u v : HHCycle M n} (y : (M.obj (n+1)).carrier)
    (h : hhVal u - hhVal v = (M.d n).toFun y) :
    (Quot.mk (HHRel M n) u : HH M n) = Quot.mk (HHRel M n) v := Quot.sound ⟨y, h⟩

def cyc (M : MixedComplex) : (n : Nat) → (ccGrp M n).carrier → Prop
  | 0, _ => True
  | n + 1, c => (ccDHom M n).toFun c = 0

def mkC (M : MixedComplex) : (n : Nat) → (c : (ccGrp M n).carrier) → cyc M n c → HCCycle M n
  | 0, c, _ => c
  | _ + 1, c, h => ⟨c, h⟩

theorem hcVal_mkC (M : MixedComplex) : ∀ (n : Nat) (c : (ccGrp M n).carrier) (h : cyc M n c),
    hcVal (mkC M n c h) = c
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem cyc_hcVal (M : MixedComplex) : ∀ (n : Nat) (z : HCCycle M n), cyc M n (hcVal z)
  | 0, _ => trivial
  | _ + 1, z => z.2

theorem hc_ext (M : MixedComplex) : ∀ (n : Nat) (u v : HCCycle M n), hcVal u = hcVal v → u = v
  | 0, _, _, h => h
  | _ + 1, _, _, h => Subtype.ext h

theorem cyc_sub (M : MixedComplex) : ∀ (n : Nat) (a b : (ccGrp M n).carrier),
    cyc M n a → cyc M n b → cyc M n (a - b)
  | 0, _, _, _, _ => trivial
  | n + 1, a, b, ha, hb => by
      show (ccDHom M n).toFun (a - b) = 0
      have ha' : (ccDHom M n).toFun a = 0 := ha
      have hb' : (ccDHom M n).toFun b = 0 := hb
      rw [hom_sub, ha', hb', sub_zero]

theorem hcVal_zero (M : MixedComplex) : ∀ n, hcVal (hcZeroCycle M n) = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem hhVal_zero (M : MixedComplex) : ∀ n, hhVal (hhZeroCycle M n) = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem hcVal_I (M : MixedComplex) : ∀ n (x : HHCycle M n),
    hcVal (mapICycle M n x) = inclCC M n (hhVal x)
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

theorem hcVal_S (M : MixedComplex) : ∀ n (y : HCCycle M (n+2)),
    hcVal (mapSCycle M n y) = (hcVal y).2
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem hhVal_B (M : MixedComplex) : ∀ n (z : HCCycle M n),
    hhVal (mapBCycle M n z) = (M.B n).toFun ((ccHeadHom M n).toFun (hcVal z))
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

theorem incl_zero (M : MixedComplex) : ∀ n, inclCC M n 0 = 0
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem HD (M : MixedComplex) : ∀ n (y : (ccGrp M (n+2)).carrier),
    (ccHeadHom M (n+1)).toFun ((ccDHom M (n+1)).toFun y) =
      (M.d (n+1)).toFun y.1 + (M.B n).toFun ((ccHeadHom M n).toFun y.2)
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem HB (M : MixedComplex) : ∀ n (w : (ccGrp M (n+1)).carrier),
    (M.B n).toFun ((M.d n).toFun ((ccHeadHom M (n+1)).toFun w)) =
      (M.B n).toFun ((ccHeadHom M n).toFun ((ccDHom M n).toFun w))
  | 0, _ => rfl
  | m + 1, w => by
      show (M.B (m+1)).toFun ((M.d (m+1)).toFun w.1) = _
      rw [HD M m w, hom_add, M.B_sq m, zero_def, add_zero]

theorem dB (M : MixedComplex) (n : Nat) (x : (M.obj (n+1)).carrier) :
    (M.d (n+1)).toFun ((M.B (n+1)).toFun x) = -(M.B n).toFun ((M.d n).toFun x) := by
  have h := M.dB_Bd n x
  simp only [add_def, zero_def] at h
  exact eq_neg_of_add_eq_zero_left h

theorem DBH (M : MixedComplex) : ∀ n (c : (ccGrp M n).carrier), cyc M n c →
    (M.d n).toFun ((M.B n).toFun ((ccHeadHom M n).toFun c)) = 0
  | 0, c, _ => M.dB_zero c
  | m + 1, c, h => by
      have h' : (ccDHom M m).toFun c = 0 := h
      rw [dB, HB, h', hom_zero, hom_zero, neg_zero]

theorem Dincl (M : MixedComplex) : ∀ n (y : (ccGrp M (n+2)).carrier) (c : (M.obj (n+1)).carrier),
    (ccDHom M (n+1)).toFun y = inclCC M (n+1) c →
      cyc M n y.2 ∧ c = (M.d (n+1)).toFun y.1 + (M.B n).toFun ((ccHeadHom M n).toFun y.2)
  | 0, _, _, h => ⟨trivial, h.symm⟩
  | _ + 1, _, _, h => ⟨congrArg Prod.snd h, (congrArg Prod.fst h).symm⟩

theorem Dmk (M : MixedComplex) : ∀ n (y : (ccGrp M (n+2)).carrier), cyc M n y.2 →
    (ccDHom M (n+1)).toFun y =
      inclCC M (n+1) ((M.d (n+1)).toFun y.1 + (M.B n).toFun ((ccHeadHom M n).toFun y.2))
  | 0, _, _ => rfl
  | _ + 1, _, h => Prod.ext rfl h

theorem cyc2 (M : MixedComplex) (n : Nat) (y : (ccGrp M (n+2)).carrier) :
    cyc M (n+2) y ↔
      ((M.d (n+1)).toFun y.1 + (M.B n).toFun ((ccHeadHom M n).toFun y.2) = 0 ∧ cyc M n y.2) := by
  constructor
  · intro h
    have h' : (ccDHom M (n+1)).toFun y = inclCC M (n+1) 0 := by rw [incl_zero]; exact h
    obtain ⟨h1, h2⟩ := Dincl M n y 0 h'
    exact ⟨h2.symm, h1⟩
  · rintro ⟨h1, h2⟩
    show (ccDHom M (n+1)).toFun y = 0
    rw [Dmk M n y h2, h1, incl_zero]

/-! ## Part 1: SBI exactness -/

theorem E1 (M : MixedComplex) (n : Nat) (y : HC M (n + 2)) :
    mapS M n y = hcZero M n ↔ ∃ x : HH M (n + 2), mapI M (n + 2) x = y := by
  constructor
  · induction y using Quot.ind with
    | mk y =>
      intro h
      obtain ⟨w, hw⟩ := hc_rel (u := mapSCycle M n y) (v := hcZeroCycle M n) h
      rw [hcVal_S, hcVal_zero, sub_zero] at hw
      have hy := (cyc2 M n (hcVal y)).1 (cyc_hcVal M (n+2) y)
      have ha : (M.d (n+1)).toFun ((hcVal y).1 - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun w))
          = 0 := by
        rw [hom_sub, dB, HB, ← hw, sub_neg_eq_add]; exact hy.1
      refine ⟨Quot.mk _ (⟨(hcVal y).1 - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun w), ha⟩ :
        HHCycle M (n+2)), ?_⟩
      apply hc_sound (u := mapICycle M (n+2)
        ⟨(hcVal y).1 - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun w), ha⟩) (v := y)
        ((0, -w) : (ccGrp M (n+3)).carrier)
      apply Prod.ext
      · show (hcVal y).1 - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun w) - (hcVal y).1 =
          (M.d (n+2)).toFun 0 + (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun (-w))
        rw [hom_zero, hom_neg, hom_neg]; abel
      · show (0 : (ccGrp M n).carrier) - (hcVal y).2 = (ccDHom M n).toFun (-w)
        rw [hom_neg, ← hw]; abel
  · rintro ⟨x, rfl⟩
    induction x using Quot.ind with
    | mk x =>
      apply hc_sound (u := mapSCycle M n (mapICycle M (n+2) x)) (v := hcZeroCycle M n) 0
      rw [hcVal_S, hcVal_zero, hom_zero, hcVal_I]
      show (0 : (ccGrp M n).carrier) - 0 = 0
      exact sub_self 0

theorem E2 (M : MixedComplex) (n : Nat) (z : HC M n) :
    mapB M n z = hhZero M (n + 1) ↔ ∃ y : HC M (n + 2), mapS M n y = z := by
  constructor
  · induction z using Quot.ind with
    | mk z =>
      intro h
      obtain ⟨w, hw⟩ := hh_rel (u := mapBCycle M n z) (v := hhZeroCycle M (n+1)) h
      rw [hhVal_B, hhVal_zero, sub_zero] at hw
      have hY : cyc M (n+2) ((-w, hcVal z) : (ccGrp M (n+2)).carrier) := by
        refine (cyc2 M n _).2 ⟨?_, cyc_hcVal M n z⟩
        show (M.d (n+1)).toFun (-w) + (M.B n).toFun ((ccHeadHom M n).toFun (hcVal z)) = 0
        rw [hom_neg, hw]; abel
      refine ⟨Quot.mk _ (mkC M (n+2) _ hY), ?_⟩
      apply hc_sound (u := mapSCycle M n (mkC M (n+2) _ hY)) (v := z) 0
      rw [hcVal_S, hom_zero]
      exact sub_self _
  · rintro ⟨y, rfl⟩
    induction y using Quot.ind with
    | mk y =>
      apply hh_sound (u := mapBCycle M n (mapSCycle M n y)) (v := hhZeroCycle M (n+1))
        (-(hcVal y).1)
      rw [hhVal_B, hcVal_S, hhVal_zero, sub_zero, hom_neg]
      have hc := (cyc2 M n (hcVal y)).1 (cyc_hcVal M (n+2) y)
      rw [eq_neg_iff_add_eq_zero, add_comm ((M.B n).toFun ((ccHeadHom M n).toFun (hcVal y).2))]
      exact hc.1

theorem E3 (M : MixedComplex) (n : Nat) (x : HH M (n + 1)) :
    mapI M (n + 1) x = hcZero M (n + 1) ↔ ∃ z : HC M n, mapB M n z = x := by
  constructor
  · induction x using Quot.ind with
    | mk x =>
      intro h
      obtain ⟨y, hy⟩ := hc_rel (u := mapICycle M (n+1) x) (v := hcZeroCycle M (n+1)) h
      rw [hcVal_I, hcVal_zero, sub_zero] at hy
      obtain ⟨hc, hx⟩ := Dincl M n y (hhVal x) hy.symm
      refine ⟨Quot.mk _ (mkC M n y.2 hc), ?_⟩
      apply hh_sound (u := mapBCycle M n (mkC M n y.2 hc)) (v := x) (-y.1)
      rw [hhVal_B, hcVal_mkC, hx, hom_neg]; abel
  · rintro ⟨z, rfl⟩
    induction z using Quot.ind with
    | mk z =>
      apply hc_sound (u := mapICycle M (n+1) (mapBCycle M n z)) (v := hcZeroCycle M (n+1))
        ((0, hcVal z) : (ccGrp M (n+2)).carrier)
      rw [hcVal_I, hcVal_zero, sub_zero, hhVal_B,
        Dmk M n ((0, hcVal z) : (ccGrp M (n+2)).carrier) (cyc_hcVal M n z)]
      show inclCC M (n+1) ((M.B n).toFun ((ccHeadHom M n).toFun (hcVal z))) =
        inclCC M (n+1) ((M.d (n+1)).toFun 0 + (M.B n).toFun ((ccHeadHom M n).toFun (hcVal z)))
      rw [hom_zero, zero_add]

theorem part1 (M : MixedComplex) :
      IsBijective (mapI M 0) ∧
      (∀ y : HC M 1, ∃ x : HH M 1, mapI M 1 x = y) ∧
      (∀ x : HH M 1, mapI M 1 x = hcZero M 1 ↔ ∃ z : HC M 0, mapB M 0 z = x) ∧
      (∀ n : Nat,
        (∀ y : HC M (n + 2), mapS M n y = hcZero M n ↔
          ∃ x : HH M (n + 2), mapI M (n + 2) x = y) ∧
        (∀ z : HC M n, mapB M n z = hhZero M (n + 1) ↔ ∃ y : HC M (n + 2), mapS M n y = z) ∧
        (∀ x : HH M (n + 1), mapI M (n + 1) x = hcZero M (n + 1) ↔
          ∃ z : HC M n, mapB M n z = x)) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun x => E3 M 0 x, fun n => ⟨E1 M n, E2 M n, E3 M n⟩⟩
  · intro a b h
    induction a using Quot.ind with
    | mk a =>
      induction b using Quot.ind with
      | mk b =>
        obtain ⟨y, hy⟩ := hc_rel (u := mapICycle M 0 a) (v := mapICycle M 0 b) h
        exact hh_sound y hy
  · intro y
    induction y using Quot.ind with
    | mk y => exact ⟨Quot.mk _ y, rfl⟩
  · intro y
    induction y using Quot.ind with
    | mk y => exact ⟨Quot.mk _ (show HHCycle M 1 from y), rfl⟩

/-! ## Part 2: quasi-isomorphisms -/

theorem hcVal_map {M N : MixedComplex} (φ : MixedMor M N) : ∀ n (u : HCCycle M n),
    hcVal (mapHCCycle φ n u) = (mapCCHom φ n).toFun (hcVal u)
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem hhVal_map {M N : MixedComplex} (φ : MixedMor M N) : ∀ n (u : HHCycle M n),
    hhVal (mapHHCycle φ n u) = (φ.f n).toFun (hhVal u)
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem Fhd {M N : MixedComplex} (φ : MixedMor M N) : ∀ n (z : (ccGrp M n).carrier),
    (φ.f n).toFun ((ccHeadHom M n).toFun z) = (ccHeadHom N n).toFun ((mapCCHom φ n).toFun z)
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

theorem FD {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) (x : (ccGrp M (n+1)).carrier) :
    (mapCCHom φ n).toFun ((ccDHom M n).toFun x) =
      (ccDHom N n).toFun ((mapCCHom φ (n+1)).toFun x) :=
  (mapCCMor φ).comm_d n x

theorem hh_surj {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) (n : Nat)
    (v : HHCycle N n) :
    ∃ u : HHCycle M n, ∃ y, (φ.f n).toFun (hhVal u) - hhVal v = (N.d n).toFun y := by
  obtain ⟨q, hq'⟩ := (hq n).2 (Quot.mk _ v)
  induction q using Quot.ind with
  | mk u =>
    obtain ⟨y, hy⟩ := hh_rel (u := mapHHCycle φ n u) (v := v) hq'
    rw [hhVal_map] at hy
    exact ⟨u, y, hy⟩

theorem hh_inj {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) (n : Nat)
    (u : HHCycle M n) (y' : (N.obj (n+1)).carrier)
    (h : (φ.f n).toFun (hhVal u) = (N.d n).toFun y') :
    ∃ y, hhVal u = (M.d n).toFun y := by
  have h1 : mapHH φ n (Quot.mk _ u) = mapHH φ n (Quot.mk _ (hhZeroCycle M n)) := by
    apply hh_sound (u := mapHHCycle φ n u) (v := mapHHCycle φ n (hhZeroCycle M n)) y'
    rw [hhVal_map, hhVal_map, hhVal_zero, hom_zero, sub_zero]; exact h
  obtain ⟨y, hy⟩ := hh_rel ((hq n).1 _ _ h1)
  rw [hhVal_zero, sub_zero] at hy
  exact ⟨y, hy⟩

def SurjC {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) : Prop :=
  ∀ v : (ccGrp N n).carrier, cyc N n v → ∃ u : (ccGrp M n).carrier, cyc M n u ∧
    ∃ y : (ccGrp N (n+1)).carrier, (mapCCHom φ n).toFun u - v = (ccDHom N n).toFun y

def InjC {M N : MixedComplex} (φ : MixedMor M N) (n : Nat) : Prop :=
  ∀ u : (ccGrp M n).carrier, cyc M n u → ∀ y' : (ccGrp N (n+1)).carrier,
    (mapCCHom φ n).toFun u = (ccDHom N n).toFun y' →
      ∃ y : (ccGrp M (n+1)).carrier, u = (ccDHom M n).toFun y

theorem surj0 {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) : SurjC φ 0 := by
  intro v _
  obtain ⟨u, y, h⟩ := hh_surj φ hq 0 v
  exact ⟨u, trivial, y, h⟩

theorem inj0 {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) : InjC φ 0 := by
  intro u _ y' h
  exact hh_inj φ hq 0 u y' h

theorem surj1 {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) : SurjC φ 1 := by
  rintro (v : (N.obj 1).carrier) hv
  obtain ⟨u, y, h⟩ := hh_surj φ hq 1 ⟨v, hv⟩
  refine ⟨u.1, u.2, ((y, 0) : (ccGrp N 2).carrier), ?_⟩
  show (φ.f 1).toFun u.1 - v = (N.d 1).toFun y + (N.B 0).toFun 0
  rw [hom_zero, add_zero]; exact h

theorem inj1 {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) : InjC φ 1 := by
  rintro (u : (M.obj 1).carrier) hu ⟨(p : (N.obj 2).carrier), (q : (N.obj 0).carrier)⟩ h
  have h' : (φ.f 1).toFun u = (N.d 1).toFun p + (N.B 0).toFun q := h
  obtain ⟨q0, -, r, hr⟩ := surj0 φ hq q trivial
  have hr' : (φ.f 0).toFun q0 - q = (N.d 0).toFun r := hr
  have hcyc : (M.d 0).toFun (u - (M.B 0).toFun q0) = 0 := by
    have hu' : (M.d 0).toFun u = 0 := hu
    rw [hom_sub, hu', M.dB_zero q0, zero_def, sub_zero]
  have himg : (φ.f 1).toFun (u - (M.B 0).toFun q0) = (N.d 1).toFun (p + (N.B 1).toFun r) := by
    have hdB : (N.d 1).toFun ((N.B 1).toFun r) = -(N.B 0).toFun ((N.d 0).toFun r) := dB N 0 r
    have hcB : (φ.f 1).toFun ((M.B 0).toFun q0) = (N.B 0).toFun ((φ.f 0).toFun q0) :=
      φ.comm_B 0 q0
    rw [hom_sub, hcB, h', hom_add, hdB, ← hr', hom_sub]
    abel
  obtain ⟨e, he⟩ := hh_inj φ hq 1 ⟨u - (M.B 0).toFun q0, hcyc⟩ (p + (N.B 1).toFun r) himg
  refine ⟨((e, q0) : (ccGrp M 2).carrier), ?_⟩
  show u = (M.d 1).toFun e + (M.B 0).toFun q0
  have he' : u - (M.B 0).toFun q0 = (M.d 1).toFun e := he
  rw [← he']; abel

theorem injStep {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) (n : Nat)
    (hI : InjC φ n) (hS : SurjC φ (n+1)) : InjC φ (n+2) := by
  intro u hu y' h
  obtain ⟨hu1, hu2⟩ := (cyc2 M n u).1 hu
  have h1 : (φ.f (n+2)).toFun u.1 =
      (N.d (n+2)).toFun y'.1 + (N.B (n+1)).toFun ((ccHeadHom N (n+1)).toFun y'.2) :=
    congrArg Prod.fst h
  have h2 : (mapCCHom φ n).toFun u.2 = (ccDHom N n).toFun y'.2 := congrArg Prod.snd h
  obtain ⟨t, ht⟩ := hI u.2 hu2 y'.2 h2
  have hw : cyc N (n+1) (y'.2 - (mapCCHom φ (n+1)).toFun t) := by
    show (ccDHom N n).toFun (y'.2 - (mapCCHom φ (n+1)).toFun t) = 0
    rw [hom_sub, ← FD, ← ht, ← h2, sub_self]
  obtain ⟨s, hs, r, hr⟩ := hS _ hw
  have hs' : (ccDHom M n).toFun s = 0 := hs
  have hcyc : (M.d (n+1)).toFun (u.1 - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun t)
      - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun s)) = 0 := by
    simp only [hom_sub, dB, HB, hs', hom_zero, neg_zero, sub_zero, sub_neg_eq_add]
    rw [← ht]; exact hu1
  have himg : (φ.f (n+2)).toFun (u.1 - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun t)
      - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun s)) =
      (N.d (n+2)).toFun (y'.1 + (N.B (n+2)).toFun ((ccHeadHom N (n+2)).toFun r)) := by
    have hBt : (φ.f (n+2)).toFun ((M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun t)) =
        (N.B (n+1)).toFun ((φ.f (n+1)).toFun ((ccHeadHom M (n+1)).toFun t)) := φ.comm_B (n+1) _
    have hBs : (φ.f (n+2)).toFun ((M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun s)) =
        (N.B (n+1)).toFun ((φ.f (n+1)).toFun ((ccHeadHom M (n+1)).toFun s)) := φ.comm_B (n+1) _
    have hdBr : (N.d (n+2)).toFun ((N.B (n+2)).toFun ((ccHeadHom N (n+2)).toFun r)) =
        -(N.B (n+1)).toFun ((ccHeadHom N (n+1)).toFun ((ccDHom N (n+1)).toFun r)) := by
      rw [dB, HB]
    rw [hom_sub, hom_sub, h1, hBt, hBs, Fhd, Fhd, hom_add, hdBr, ← hr]
    simp only [hom_sub]
    abel
  obtain ⟨e, he⟩ := hh_inj φ hq (n+2) ⟨_, hcyc⟩ _ himg
  have he' : u.1 - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun t)
      - (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun s) = (M.d (n+2)).toFun e := he
  refine ⟨((e, t + s) : (ccGrp M (n+3)).carrier), ?_⟩
  apply Prod.ext
  · show u.1 = (M.d (n+2)).toFun e + (M.B (n+1)).toFun ((ccHeadHom M (n+1)).toFun (t + s))
    rw [hom_add, hom_add, ← he']; abel
  · show u.2 = (ccDHom M n).toFun (t + s)
    rw [hom_add, hs', add_zero]; exact ht

theorem surjStep {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) (n : Nat)
    (hS : SurjC φ n) : SurjC φ (n+2) := by
  intro v hv
  obtain ⟨hv1, hv2⟩ := (cyc2 N n v).1 hv
  obtain ⟨c0, hc0, r, hr⟩ := hS v.2 hv2
  have hz : (M.d n).toFun ((M.B n).toFun ((ccHeadHom M n).toFun c0)) = 0 := DBH M n c0 hc0
  have hv1' : (N.B n).toFun ((ccHeadHom N n).toFun v.2) = -(N.d (n+1)).toFun v.1 := by
    rw [eq_neg_iff_add_eq_zero, add_comm ((N.B n).toFun ((ccHeadHom N n).toFun v.2))]; exact hv1
  have hzimg : (φ.f (n+1)).toFun ((M.B n).toFun ((ccHeadHom M n).toFun c0)) =
      (N.d (n+1)).toFun (-v.1 - (N.B (n+1)).toFun ((ccHeadHom N (n+1)).toFun r)) := by
    have hr' : (mapCCHom φ n).toFun c0 = v.2 + (ccDHom N n).toFun r := by rw [← hr]; abel
    have hcB : (φ.f (n+1)).toFun ((M.B n).toFun ((ccHeadHom M n).toFun c0)) =
        (N.B n).toFun ((φ.f n).toFun ((ccHeadHom M n).toFun c0)) := φ.comm_B n _
    rw [hcB, Fhd, hr', hom_sub, hom_neg, dB, HB, hom_add, hom_add, hv1']
    abel
  obtain ⟨e, he⟩ := hh_inj φ hq (n+1) ⟨_, hz⟩ _ hzimg
  have he' : (M.B n).toFun ((ccHeadHom M n).toFun c0) = (M.d (n+1)).toFun e := he
  have hg : (N.d (n+1)).toFun (-(φ.f (n+2)).toFun e - v.1
      - (N.B (n+1)).toFun ((ccHeadHom N (n+1)).toFun r)) = 0 := by
    have hfe : (N.d (n+1)).toFun ((φ.f (n+2)).toFun e) = (φ.f (n+1)).toFun ((M.d (n+1)).toFun e) :=
      (φ.comm_d (n+1) e).symm
    simp only [hom_sub, hom_neg]
    rw [hfe, ← he', hzimg]
    simp only [hom_sub, hom_neg, dB, HB]
    abel
  obtain ⟨h0, k, hk⟩ := hh_surj φ hq (n+2) ⟨_, hg⟩
  have hh0 : (M.d (n+1)).toFun h0.1 = 0 := h0.2
  have hk' : (φ.f (n+2)).toFun h0.1 - (-(φ.f (n+2)).toFun e - v.1
      - (N.B (n+1)).toFun ((ccHeadHom N (n+1)).toFun r)) = (N.d (n+2)).toFun k := hk
  refine ⟨((-e - h0.1, c0) : (ccGrp M (n+2)).carrier), ?_,
    ((-k, r) : (ccGrp N (n+3)).carrier), ?_⟩
  · refine (cyc2 M n _).2 ⟨?_, hc0⟩
    show (M.d (n+1)).toFun (-e - h0.1) + (M.B n).toFun ((ccHeadHom M n).toFun c0) = 0
    rw [hom_sub, hom_neg, hh0, he']; abel
  · apply Prod.ext
    · show (φ.f (n+2)).toFun (-e - h0.1) - v.1 =
        (N.d (n+2)).toFun (-k) + (N.B (n+1)).toFun ((ccHeadHom N (n+1)).toFun r)
      rw [hom_sub, hom_neg, hom_neg, ← hk']; abel
    · show (mapCCHom φ n).toFun c0 - v.2 = (ccDHom N n).toFun r
      exact hr

theorem bothC {M N : MixedComplex} (φ : MixedMor M N) (hq : IsQuasiIso φ) :
    ∀ n, (SurjC φ n ∧ InjC φ n) ∧ (SurjC φ (n+1) ∧ InjC φ (n+1))
  | 0 => ⟨⟨surj0 φ hq, inj0 φ hq⟩, ⟨surj1 φ hq, inj1 φ hq⟩⟩
  | n + 1 => by
      obtain ⟨⟨s0, i0⟩, ⟨s1, i1⟩⟩ := bothC φ hq n
      exact ⟨⟨s1, i1⟩, ⟨surjStep φ hq n s0, injStep φ hq n i0 s1⟩⟩

theorem part2 (M N : MixedComplex) (φ : MixedMor M N) (hq : IsQuasiIso φ) (n : Nat) :
    IsBijective (mapHC φ n) := by
  obtain ⟨⟨hS, hI⟩, -⟩ := bothC φ hq n
  constructor
  · intro a b h
    induction a using Quot.ind with
    | mk a =>
      induction b using Quot.ind with
      | mk b =>
        obtain ⟨y', hy'⟩ := hc_rel (u := mapHCCycle φ n a) (v := mapHCCycle φ n b) h
        rw [hcVal_map, hcVal_map, ← hom_sub] at hy'
        obtain ⟨y, hy⟩ := hI _ (cyc_sub M n _ _ (cyc_hcVal M n a) (cyc_hcVal M n b)) y' hy'
        exact hc_sound y hy
  · intro b
    induction b using Quot.ind with
    | mk b =>
      obtain ⟨u, hu, y, hy⟩ := hS (hcVal b) (cyc_hcVal N n b)
      refine ⟨Quot.mk _ (mkC M n u hu), ?_⟩
      apply hc_sound (u := mapHCCycle φ n (mkC M n u hu)) (v := b) y
      rw [hcVal_map, hcVal_mkC]; exact hy

/-! ## Part 3: the trivial mixed complex -/

def ev : Nat → Nat
  | 0 => 0
  | k + 1 => ev k + 2

theorem ev_eq : ∀ k, ev k = 2 * k
  | 0 => rfl
  | k + 1 => by
      show ev k + 2 = 2 * (k + 1)
      rw [ev_eq k]; omega

theorem odd_sub (R : AbGrp) : ∀ k (a b : (ccGrp (trivialMixed R) (ev k + 1)).carrier), a = b
  | 0, _, _ => rfl
  | k + 1, a, b => Prod.ext rfl (odd_sub R k a.2 b.2)

def getR (R : AbGrp) : ∀ k, (ccGrp (trivialMixed R) (ev k)).carrier → R.carrier
  | 0, x => x
  | k + 1, x => getR R k x.2

def mkR (R : AbGrp) : ∀ k, R.carrier → (ccGrp (trivialMixed R) (ev k)).carrier
  | 0, r => r
  | k + 1, r => ((), mkR R k r)

theorem getR_mkR (R : AbGrp) : ∀ k r, getR R k (mkR R k r) = r
  | 0, _ => rfl
  | k + 1, r => getR_mkR R k r

theorem getR_inj (R : AbGrp) : ∀ k (a b : (ccGrp (trivialMixed R) (ev k)).carrier),
    getR R k a = getR R k b → a = b
  | 0, _, _, h => h
  | k + 1, a, b, h => Prod.ext rfl (getR_inj R k a.2 b.2 h)

theorem cycT (R : AbGrp) : ∀ k (c : (ccGrp (trivialMixed R) (ev k)).carrier),
    cyc (trivialMixed R) (ev k) c
  | 0, _ => trivial
  | k + 1, _ => odd_sub R k _ _

theorem part3 (R : AbGrp) (k : Nat) :
    (∃ e : HC (trivialMixed R) (2 * k) → R.carrier, IsBijective e) ∧
    (∀ x : HH (trivialMixed R) (2 * (k + 1)), x = hhZero (trivialMixed R) (2 * (k + 1))) := by
  constructor
  · rw [← ev_eq k]
    have resp : ∀ u v : HCCycle (trivialMixed R) (ev k), HCRel (trivialMixed R) (ev k) u v →
        getR R k (hcVal u) = getR R k (hcVal v) := by
      rintro u v ⟨y, hy⟩
      have h0 : y = 0 := odd_sub R k y 0
      simp only [add_def, neg_def] at hy
      rw [h0, hom_zero, ← sub_eq_add_neg, sub_eq_zero] at hy
      rw [hy]
    refine ⟨Quot.lift (fun u => getR R k (hcVal u)) resp, ?_, ?_⟩
    · intro a b h
      induction a using Quot.ind with
      | mk a =>
        induction b using Quot.ind with
        | mk b =>
          have h' : getR R k (hcVal a) = getR R k (hcVal b) := h
          rw [hc_ext _ _ a b (getR_inj R k _ _ h')]
    · intro r
      refine ⟨Quot.mk _ (mkC _ (ev k) (mkR R k r) (cycT R k _)), ?_⟩
      show getR R k (hcVal (mkC _ (ev k) (mkR R k r) (cycT R k _))) = r
      rw [hcVal_mkC, getR_mkR]
  · have key : ∀ m (x : HH (trivialMixed R) (m+1)), x = hhZero (trivialMixed R) (m+1) := by
      intro m x
      induction x using Quot.ind with
      | mk x => exact congrArg (Quot.mk _) (Subtype.ext rfl)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact key _

/-! ## Part 4: Frobenius equalizers do not recover HC -/

def zeroMor (M N : MixedComplex) : MixedMor M N where
  f := fun n => zeroAbHom (M.obj n) (N.obj n)
  comm_d := fun n _ => ((N.d n).map_zero).symm
  comm_B := fun n _ => ((N.B n).map_zero).symm

theorem Fconst {M N : MixedComplex} : ∀ n (a b : (ccGrp M n).carrier),
    (mapCCHom (zeroMor M N) n).toFun a = (mapCCHom (zeroMor M N) n).toFun b
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n + 2, a, b => Prod.ext rfl (Fconst n a.2 b.2)

theorem hcConst {M N : MixedComplex} (n : Nat) (x y : HC M n) :
    mapHC (zeroMor M N) n x = mapHC (zeroMor M N) n y := by
  induction x using Quot.ind with
  | mk x =>
    induction y using Quot.ind with
    | mk y =>
      show Quot.mk _ (mapHCCycle (zeroMor M N) n x) = Quot.mk _ (mapHCCycle (zeroMor M N) n y)
      rw [hc_ext N n (mapHCCycle (zeroMor M N) n x) (mapHCCycle (zeroMor M N) n y)
        (by rw [hcVal_map, hcVal_map]; exact Fconst n _ _)]

theorem algSub {M : MixedComplex} (n : Nat) (x y : AlgTC M (zeroMor M M) n) : x = y :=
  Subtype.ext (x.2.symm.trans ((hcConst n x.1 y.1).trans y.2))

def algPt (M : MixedComplex) (n : Nat) : AlgTC M (zeroMor M M) n :=
  ⟨mapHC (zeroMor M M) n (hcZero M n), hcConst n _ _⟩

def boolGrp : AbGrp where
  carrier := Bool
  zero := false
  add := fun a b => a != b
  neg := fun a => a
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

def obj2 : Nat → AbGrp
  | 1 => boolGrp
  | _ => unitAbGrp

def mc2 : MixedComplex where
  obj := obj2
  d := fun n => zeroAbHom (obj2 (n+1)) (obj2 n)
  B := fun n => zeroAbHom (obj2 n) (obj2 (n+1))
  d_sq := fun _ _ => rfl
  B_sq := fun _ _ => rfl
  dB_Bd := fun n _ => (obj2 (n+1)).add_zero _
  dB_zero := fun _ => rfl

theorem part4 : ∃ (M1 M2 : MixedComplex) (φ1 : MixedMor M1 M1) (φ2 : MixedMor M2 M2),
      (∀ n : Nat, ∃ e : AlgTC M1 φ1 n → AlgTC M2 φ2 n, IsBijective e) ∧
      (∀ x y : HC M1 1, x = y) ∧
      (∃ x y : HC M2 1, x ≠ y) := by
  refine ⟨trivialMixed unitAbGrp, mc2, zeroMor _ _, zeroMor _ _, ?_, ?_, ?_⟩
  · intro n
    exact ⟨fun _ => algPt mc2 n, fun x y _ => algSub n x y, fun y => ⟨algPt _ n, algSub n _ _⟩⟩
  · intro x y
    induction x using Quot.ind with
    | mk x =>
      induction y using Quot.ind with
      | mk y => exact congrArg (Quot.mk _) (Subtype.ext rfl)
  · have key : ∀ u v : HCCycle mc2 1, HCRel mc2 1 u v → u.1 = v.1 := by
      rintro ⟨(a : Bool), _⟩ ⟨(b : Bool), _⟩ ⟨y, hy⟩
      have hy' : (a != b) = false := hy
      show a = b
      cases a <;> cases b <;> first | rfl | exact absurd hy' (by decide)
    refine ⟨Quot.mk (HCRel mc2 1) (⟨true, rfl⟩ : HCCycle mc2 1),
      Quot.mk (HCRel mc2 1) (⟨false, rfl⟩ : HCCycle mc2 1), ?_⟩
    intro h
    have h2 : true = false := congrArg (Quot.lift (fun u : HCCycle mc2 1 => u.1) key) h
    exact Bool.noConfusion h2

end OMA.P_mo_436158

theorem OMA.solution : type_of% @OMA.S_mo_436158.main :=
  ⟨fun M => OMA.P_mo_436158.part1 M, fun M N φ hq n => OMA.P_mo_436158.part2 M N φ hq n,
    fun R k => OMA.P_mo_436158.part3 R k, OMA.P_mo_436158.part4⟩
