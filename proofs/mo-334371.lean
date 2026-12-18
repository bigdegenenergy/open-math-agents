import OMAStatements.S_mo_334371
import Mathlib

open OMA.S_mo_334371

namespace OMA.P_mo_334371

abbrev grp (A : DGA) (n : Nat) : AddCommGroup (A.Carrier n) where
  add := A.add n
  neg := A.neg n
  zero := A.zero n
  add_assoc := A.add_assoc n
  add_comm := A.add_comm n
  zero_add := A.zero_add n
  add_zero x := (A.add_comm n x _).trans (A.zero_add n x)
  neg_add_cancel := A.add_left_neg n
  sub x y := A.add n x (A.neg n y)
  nsmul := @nsmulRec (A.Carrier n) ⟨A.zero n⟩ ⟨A.add n⟩
  zsmul := @zsmulRec (A.Carrier n) ⟨A.zero n⟩ ⟨A.add n⟩ ⟨A.neg n⟩
    (@nsmulRec (A.Carrier n) ⟨A.zero n⟩ ⟨A.add n⟩)

theorem central (A : DGA) (n p : Nat) (x : A.Carrier n) :
    (Nat.zero_add n) ▸ A.mul 0 n (dgaNatUnit A p) x =
      A.mul n 0 x (dgaNatUnit A p) := by
  induction p with
  | zero =>
    simp only [dgaNatUnit, dgaNatMul, A.mul_zero_left, A.mul_zero_right]
    generalize Nat.zero_add n = h
    generalize 0 + n = m at h ⊢
    cases h
    rfl
  | succ p ih =>
    simp only [dgaNatUnit, dgaNatMul, A.mul_add_left, A.mul_add_right] at *
    have hu := A.one_mul n x
    rw [A.mul_one]
    have transport (m : Nat) (h : m = n) (a b : A.Carrier m) :
        (h ▸ A.add m a b) = A.add n (h ▸ a) (h ▸ b) := by
      cases h
      rfl
    rw [transport, ih, hu]
    rfl

theorem squareCycle (A : DGA) (p : Nat) (x : A.Carrier 1)
    (hx : A.diff 0 x = dgaNatUnit A p) : IsCycle A 2 (A.mul 1 1 x x) := by
  have h := A.diff_mul_succ 0 0 x x
  change A.diff 1 (A.mul 1 1 x x) = A.zero 1
  change A.diff 1 (A.mul 1 1 x x) =
    A.add 1 (A.mul 0 1 (A.diff 0 x) x) (A.neg 1 (A.mul 1 0 x (A.diff 0 x))) at h
  rw [h, hx]
  have hc := central A 1 p x
  change A.mul 0 1 (dgaNatUnit A p) x = A.mul 1 0 x (dgaNatUnit A p) at hc
  rw [hc, A.add_comm, A.add_left_neg]

theorem transfer (A : DGA) (p : Nat) (hA : HasVanishingH1 A) (x y : A.Carrier 1)
    (hx : A.diff 0 x = dgaNatUnit A p) (hy : A.diff 0 y = dgaNatUnit A p)
    (hb : IsBoundary A 2 (A.mul 1 1 y y)) : IsBoundary A 2 (A.mul 1 1 x x) := by
  letI (n : Nat) : AddCommGroup (A.Carrier n) := grp A n
  have hz : IsCycle A 1 (A.add 1 x (A.neg 1 y)) := by
    change A.diff 0 (A.add 1 x (A.neg 1 y)) = A.zero 0
    rw [A.diff_add, A.diff_neg, hx, hy, A.add_comm, A.add_left_neg]
  obtain ⟨w, hw⟩ := hA _ hz
  obtain ⟨v, hv⟩ := hb
  refine ⟨A.add 3 (A.add 3 (A.mul 2 1 w y) (A.neg 3 (A.mul 1 2 x w))) v, ?_⟩
  have h₁ := A.diff_mul_succ 1 0 w y
  change A.diff 2 (A.mul 2 1 w y) =
    A.add 2 (A.mul 1 1 (A.diff 1 w) y) (A.mul 2 0 w (A.diff 0 y)) at h₁
  have h₂ := A.diff_mul_succ 0 1 x w
  change A.diff 2 (A.mul 1 2 x w) =
    A.add 2 (A.mul 0 2 (A.diff 0 x) w) (A.neg 2 (A.mul 1 1 x (A.diff 1 w))) at h₂
  have hc := central A 2 p w
  change A.mul 0 2 (dgaNatUnit A p) w = A.mul 2 0 w (dgaNatUnit A p) at hc
  have hneg (a b : A.Carrier 1) : A.mul 1 1 a (A.neg 1 b) = A.neg 2 (A.mul 1 1 a b) := by
    have h := A.mul_add_left 1 1 a (A.neg 1 b) b
    rw [A.add_left_neg, A.mul_zero_right] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hneg' (a b : A.Carrier 1) : A.mul 1 1 (A.neg 1 b) a = A.neg 2 (A.mul 1 1 b a) := by
    have h := A.mul_add_right 1 1 (A.neg 1 b) b a
    rw [A.add_left_neg, A.mul_zero_left] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [A.diff_add, A.diff_add, A.diff_neg, h₁, h₂, hx, hy, hc, hw, hv,
    A.mul_add_right, A.mul_add_left, hneg, hneg']
  let xy := A.mul 1 1 x y
  let yy := A.mul 1 1 y y
  let xx := A.mul 1 1 x x
  let wp := A.mul 2 0 w (dgaNatUnit A p)
  change ((xy + -yy) + wp) + -(wp + -(xx + -xy)) + yy = xx
  abel

theorem mapNat {A B : DGA} (f : DGAHom A B) (p : Nat) :
    f.toFun 0 (dgaNatUnit A p) = dgaNatUnit B p := by
  induction p with
  | zero => exact f.map_zero 0
  | succ p ih =>
    change f.toFun 0 (A.add 0 (dgaNatUnit A p) A.one) = B.add 0 (dgaNatUnit B p) B.one
    rw [f.map_add, f.map_one, ih]

theorem invariant {A B : DGA} (f : DGAHom A B) (hf : IsQuasiIso f)
    (hB : HasVanishingH1 B) (p : Nat) :
    HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p := by
  constructor
  · rintro ⟨x, hx, hn⟩
    refine ⟨f.toFun 1 x, by rw [← f.map_diff, hx, mapNat], ?_⟩
    intro hb
    apply hn (hf.2 2 _ (squareCycle A p x hx) _)
    have e : f.toFun 2 (A.mul 1 1 x x) = B.mul 1 1 (f.toFun 1 x) (f.toFun 1 x) :=
      f.map_mul 1 1 x x
    exact (congrArg (fun z ↦ IsBoundary B 2 z) e).mpr hb
  · rintro ⟨y, hy, hn⟩
    obtain ⟨x, hx⟩ := hf.2 0 (dgaNatUnit A p) trivial ⟨y, hy.trans (mapNat f p).symm⟩
    refine ⟨x, hx, fun ⟨v, hv⟩ ↦ hn (transfer B p hB y (f.toFun 1 x) hy ?_ ?_)⟩
    · rw [← f.map_diff, hx, mapNat]
    · exact ⟨f.toFun 3 v, by rw [← f.map_diff, hv, f.map_mul 1 1]⟩

theorem zig (p : Nat) {A B : DGA} (h : DGAZigZagEquiv A B) :
    HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p := by
  induction h with
  | refl => rfl
  | fwd f hf _ hB _ ih => exact (invariant f hf hB p).trans ih
  | bwd f hf hA _ _ ih => exact (invariant f hf hA p).symm.trans ih

theorem primeWitness {p : Nat} (h : p.Prime) : IsPrime p :=
  ⟨h.two_le, fun _ _ ↦ h.dvd_mul.mp⟩

theorem killCast (p m : Nat) : dgaNatUnit (dgaKillP p) m = (m : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Int.add (dgaNatUnit (dgaKillP p) m) 1 = (↑(m + 1) : Int)
    simp [ih]

theorem fpCast (p : Nat) (hp : 2 ≤ p) (m : Nat) :
    (ringNatCast (fpRing p hp) m : Fin p).val = m % p := by
  induction m with
  | zero => simp [ringNatCast, fpRing]
  | succ m ih =>
    change ((ringNatCast (fpRing p hp) m : Fin p).val + 1) % p = (m + 1) % p
    rw [ih, Nat.mod_add_mod]

theorem padCast (p : Nat) (hp : 2 ≤ p) (m n : Nat) :
    ((ringNatCast (padicRing p hp) m : PadicInt p).coeff n).val = m % p ^ (n + 1) := by
  induction m with
  | zero => simp [ringNatCast, padicRing]
  | succ m ih =>
    change (((ringNatCast (padicRing p hp) m : PadicInt p).coeff n).val +
      1 % p ^ (n + 1)) % p ^ (n + 1) = (m + 1) % p ^ (n + 1)
    rw [ih, Nat.mod_add_mod, Nat.add_mod_mod]

theorem padNonzero {p : Nat} (hp : 2 ≤ p) (k : Nat) :
    ringNatCast (padicRing p hp) (p ^ k) ≠ (padicRing p hp).zero := by
  intro h
  have e := congrArg (fun x : PadicInt p ↦ (x.coeff k).val) h
  change ((ringNatCast (padicRing p hp) (p ^ k) : PadicInt p).coeff k).val = 0 at e
  rw [padCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))] at e
  exact (Nat.ne_of_gt (Nat.pow_pos (by omega))) e

end OMA.P_mo_334371

open OMA.P_mo_334371

theorem OMA.solution : type_of% @OMA.S_mo_334371.main := by
  refine ⟨⟨primeWitness (by decide), primeWitness (by decide), primeWitness (by decide)⟩, ?_⟩
  intro p hp
  rcases hp with ⟨hp, _⟩
  have hpI : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have oddZero (k : Nat) (a : Int) : IsCycle (dgaKillP p) (2 * k + 1) a → a = 0 := by
    change killPDiff p (2 * k) a = 0 → a = 0
    rw [killPDiff, if_pos (show (2 * k + 1) % 2 = 1 by omega)]
    exact fun h ↦ (mul_eq_zero.mp h).resolve_left (by omega)
  have evenBoundary (k : Nat) (a : Int) : IsBoundary (dgaKillP p) (2 * k) a ↔ (p : Int) ∣ a := by
    change (∃ b : Int, killPDiff p (2 * k) b = a) ↔ _
    simp only [killPDiff, show (2 * k + 1) % 2 = 1 by omega, if_true, dvd_def, eq_comm]
  have hfzero (x : FormalElem p 1) : x = (dgaFormal p hp).zero 1 := by
    cases x with
    | mk v h =>
      simp only [dgaFormal, formalZero, FormalElem.mk.injEq]
      exact Fin.ext (h rfl)
  have killSq : HasNonzeroModPSquare (dgaKillP p) p := by
    refine ⟨(1 : Int), ?_, ?_⟩
    · rw [killCast]
      change (p : Int) * 1 = _
      simp
    · change ¬ IsBoundary (dgaKillP p) (2 * 1) (1 : Int)
      rw [evenBoundary]
      intro h
      have hu := Int.isUnit_iff_abs_eq.mp (isUnit_iff_dvd_one.mpr h)
      rw [abs_of_nonneg (by omega)] at hu
      omega
  have formalSq : ¬ HasNonzeroModPSquare (dgaFormal p hp) p := by
    rintro ⟨x, _, h⟩
    rw [hfzero x, DGA.mul_zero_left] at h
    exact h ⟨(dgaFormal p hp).zero 3, DGA.diff_zero _ _⟩
  refine ⟨fun x _ ↦ ⟨(dgaFormal p hp).zero 2, (DGA.diff_zero _ _).trans (hfzero x).symm⟩,
    fun x hx ↦ ⟨(0 : Int), (DGA.diff_zero _ _).trans (oddZero 0 x hx).symm⟩, ?_, oddZero,
    fun _ _ h ↦ zig p h, killSq, formalSq, fun h ↦ formalSq ((zig p h).mpr killSq),
    ?_, ?_, padNonzero hp, ?_, ?_⟩
  · intro k a
    refine ⟨?_, evenBoundary k a⟩
    cases k with
    | zero => trivial
    | succ k =>
      change killPDiff p (2 * k + 1) a = 0
      simp [killPDiff, show (2 * k + 1 + 1) % 2 ≠ 1 by omega]
  · intro f
    have he (m : Nat) : (dgaNatUnit (dgaFp p hp) m : FpElem p 0).val.val = m % p := by
      induction m with
      | zero => simp [dgaNatUnit, dgaNatMul, dgaFp, fpZero]
      | succ m ih =>
        change ((dgaNatUnit (dgaFp p hp) m : FpElem p 0).val.val + 1) % p = (m + 1) % p
        rw [ih, Nat.mod_add_mod]
    have hz : dgaNatUnit (dgaFp p hp) p = (dgaFp p hp).zero 0 := by
      generalize hv : dgaNatUnit (dgaFp p hp) p = v
      cases v with
      | mk n hn =>
        simp only [dgaFp, fpZero, FpElem.mk.injEq]
        apply Fin.ext
        have h := he p
        rw [hv, Nat.mod_self] at h
        exact h
    have h := mapNat f p
    rw [hz, f.map_zero, killCast] at h
    change (0 : Int) = _ at h
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by have := hp; omega)
    let q : Int := (↑(k + 1) : Int) ^ k
    refine ⟨q, ?_, (evenBoundary 1 _).mpr ?_⟩
    · rw [killCast]
      change (↑(k + 1) : Int) * q = (↑((k + 1) ^ (k + 1)) : Int)
      push_cast
      rw [pow_succ, mul_comm]
      simp [q]
    · change (↑(k + 1) : Int) ∣ q * q
      have hk : k ≠ 0 := by have := hp; omega
      exact dvd_mul_of_dvd_left (dvd_pow_self _ hk) _
  · let proj : RingHom (padicRing p hp) (fpRing p hp) :=
      { toFun := fun x ↦ Fin.cast (pow_one p) (x.coeff 0)
        map_zero := by apply Fin.ext; rfl
        map_one := by
          apply Fin.ext
          change 1 % p ^ 1 = 1
          rw [pow_one, Nat.mod_eq_of_lt (by have := hp; omega)]
        map_add := fun x y ↦ by apply Fin.ext; simp [padicRing, fpRing, pow_one]
        map_mul := fun x y ↦ by apply Fin.ext; simp [padicRing, fpRing, pow_one] }
    refine ⟨proj, fun y ↦ ⟨ringNatCast (padicRing p hp) y.val, ?_⟩⟩
    apply Fin.ext
    change ((ringNatCast (padicRing p hp) y.val : PadicInt p).coeff 0).val = y.val
    rw [padCast, pow_one, Nat.mod_eq_of_lt y.isLt]
  · intro f
    have hm (m : Nat) : f.toFun (ringNatCast (fpRing p hp) m) =
        ringNatCast (padicRing p hp) m := by
      induction m with
      | zero => exact f.map_zero
      | succ m ih => simp only [ringNatCast, f.map_add, f.map_one, ih]
    have hz : ringNatCast (fpRing p hp) p = (fpRing p hp).zero := by
      apply Fin.ext
      change (ringNatCast (fpRing p hp) p : Fin p).val = 0
      rw [fpCast, Nat.mod_self]
    have h := hm p
    rw [hz, f.map_zero] at h
    exact padNonzero hp 1 (by simpa using h.symm)
