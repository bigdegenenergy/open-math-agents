import OMAStatements.S_mo_352043
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic

open OMA.S_mo_352043

namespace OMA.P_mo_352043

section ZLocRing

lemma zlocRel_def (N : Nat) (x y : ZLocRaw) :
    zlocRel N x y ↔ x.num * ((N ^ y.exp : Nat) : Int) = y.num * ((N ^ x.exp : Nat) : Int) :=
  Iff.rfl

lemma zlocAdd_comm (N : Nat) (hN : 1 ≤ N) (a b : ZLoc N hN) :
    zlocAdd N hN a b = zlocAdd N hN b a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  change zlocRel N (zlocAddRaw N x y) (zlocAddRaw N y x)
  unfold zlocRel zlocAddRaw
  simp only [Nat.pow_add, Int.natCast_mul]
  ring

lemma zlocAdd_assoc (N : Nat) (hN : 1 ≤ N) (a b c : ZLoc N hN) :
    zlocAdd N hN (zlocAdd N hN a b) c = zlocAdd N hN a (zlocAdd N hN b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change zlocRel N (zlocAddRaw N (zlocAddRaw N x y) z) (zlocAddRaw N x (zlocAddRaw N y z))
  unfold zlocRel zlocAddRaw
  simp only [Nat.pow_add, Int.natCast_mul]
  ring

lemma zlocAdd_zero (N : Nat) (hN : 1 ≤ N) (a : ZLoc N hN) :
    zlocAdd N hN a (zlocZero N hN) = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change zlocRel N (zlocAddRaw N x ⟨0, 0⟩) x
  unfold zlocRel zlocAddRaw
  simp only [pow_zero, Nat.add_zero, Int.natCast_one]
  ring

lemma zlocZero_add (N : Nat) (hN : 1 ≤ N) (a : ZLoc N hN) :
    zlocAdd N hN (zlocZero N hN) a = a := by
  rw [zlocAdd_comm, zlocAdd_zero]

lemma zlocNeg_add_cancel (N : Nat) (hN : 1 ≤ N) (a : ZLoc N hN) :
    zlocAdd N hN (zlocNeg N hN a) a = zlocZero N hN := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change zlocRel N (zlocAddRaw N (zlocNegRaw x) x) ⟨0, 0⟩
  unfold zlocRel zlocAddRaw zlocNegRaw
  simp only [pow_zero, Int.natCast_one]
  ring

lemma zlocMul_comm (N : Nat) (hN : 1 ≤ N) (a b : ZLoc N hN) :
    zlocMul N hN a b = zlocMul N hN b a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  change zlocRel N (zlocMulRaw x y) (zlocMulRaw y x)
  unfold zlocRel zlocMulRaw
  simp only [Nat.pow_add, Int.natCast_mul]
  ring

lemma zlocMul_assoc (N : Nat) (hN : 1 ≤ N) (a b c : ZLoc N hN) :
    zlocMul N hN (zlocMul N hN a b) c = zlocMul N hN a (zlocMul N hN b c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change zlocRel N (zlocMulRaw (zlocMulRaw x y) z) (zlocMulRaw x (zlocMulRaw y z))
  unfold zlocRel zlocMulRaw
  simp only [Nat.pow_add, Int.natCast_mul]
  ring

lemma zlocMul_one (N : Nat) (hN : 1 ≤ N) (a : ZLoc N hN) :
    zlocMul N hN a (zlocOne N hN) = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change zlocRel N (zlocMulRaw x ⟨1, 0⟩) x
  unfold zlocRel zlocMulRaw
  simp only [pow_zero, Nat.add_zero, Int.natCast_one]
  ring

lemma zlocOne_mul (N : Nat) (hN : 1 ≤ N) (a : ZLoc N hN) :
    zlocMul N hN (zlocOne N hN) a = a := by
  rw [zlocMul_comm, zlocMul_one]

lemma zlocMul_zero (N : Nat) (hN : 1 ≤ N) (a : ZLoc N hN) :
    zlocMul N hN a (zlocZero N hN) = zlocZero N hN := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change zlocRel N (zlocMulRaw x ⟨0, 0⟩) ⟨0, 0⟩
  unfold zlocRel zlocMulRaw
  ring

lemma zlocZero_mul (N : Nat) (hN : 1 ≤ N) (a : ZLoc N hN) :
    zlocMul N hN (zlocZero N hN) a = zlocZero N hN := by
  rw [zlocMul_comm, zlocMul_zero]

lemma zlocLeft_distrib (N : Nat) (hN : 1 ≤ N) (a b c : ZLoc N hN) :
    zlocMul N hN a (zlocAdd N hN b c) = zlocAdd N hN (zlocMul N hN a b) (zlocMul N hN a c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change zlocRel N (zlocMulRaw x (zlocAddRaw N y z)) (zlocAddRaw N (zlocMulRaw x y) (zlocMulRaw x z))
  unfold zlocRel zlocMulRaw zlocAddRaw
  simp only [Nat.pow_add, Int.natCast_mul]
  ring

lemma zlocRight_distrib (N : Nat) (hN : 1 ≤ N) (a b c : ZLoc N hN) :
    zlocMul N hN (zlocAdd N hN a b) c = zlocAdd N hN (zlocMul N hN a c) (zlocMul N hN b c) := by
  rw [zlocMul_comm, zlocLeft_distrib, zlocMul_comm N hN c a, zlocMul_comm N hN c b]

lemma zlocOfInt_add (N : Nat) (hN : 1 ≤ N) (a b : Int) :
    zlocOfInt N hN (a + b) = zlocAdd N hN (zlocOfInt N hN a) (zlocOfInt N hN b) := by
  apply Quotient.sound
  change zlocRel N ⟨a + b, 0⟩ (zlocAddRaw N ⟨a, 0⟩ ⟨b, 0⟩)
  unfold zlocRel zlocAddRaw
  simp only [pow_zero, Nat.add_zero, Int.natCast_one]
  ring

lemma zlocOfInt_neg (N : Nat) (hN : 1 ≤ N) (a : Int) :
    zlocOfInt N hN (-a) = zlocNeg N hN (zlocOfInt N hN a) := by
  apply Quotient.sound
  change zlocRel N ⟨-a, 0⟩ (zlocNegRaw ⟨a, 0⟩)
  unfold zlocRel zlocNegRaw
  rfl

lemma zlocOfNat_succ (N : Nat) (hN : 1 ≤ N) (n : Nat) :
    zlocOfNat N hN (n + 1) = zlocAdd N hN (zlocOfNat N hN n) (zlocOne N hN) := by
  unfold zlocOfNat zlocOne
  rw [Nat.cast_add, Nat.cast_one, zlocOfInt_add]

lemma zlocOfNat_mul (N : Nat) (hN : 1 ≤ N) (a b : Nat) :
    zlocOfNat N hN (a * b) = zlocMul N hN (zlocOfNat N hN a) (zlocOfNat N hN b) := by
  apply Quotient.sound
  change zlocRel N ⟨(a * b : Int), 0⟩ (zlocMulRaw ⟨(a : Int), 0⟩ ⟨(b : Int), 0⟩)
  unfold zlocRel zlocMulRaw
  simp only [pow_zero, Nat.add_zero, Int.natCast_one, Int.natCast_mul]

def zlocNsmul (N : Nat) (hN : 1 ≤ N) : Nat → ZLoc N hN → ZLoc N hN
  | 0, _ => zlocZero N hN
  | n + 1, a => zlocAdd N hN (zlocNsmul N hN n a) a

def zlocZsmul (N : Nat) (hN : 1 ≤ N) : Int → ZLoc N hN → ZLoc N hN
  | Int.ofNat n, a => zlocNsmul N hN n a
  | Int.negSucc n, a => zlocNeg N hN (zlocNsmul N hN (n + 1) a)

def zlocNpow (N : Nat) (hN : 1 ≤ N) : Nat → ZLoc N hN → ZLoc N hN
  | 0, _ => zlocOne N hN
  | n + 1, a => zlocMul N hN (zlocNpow N hN n a) a

instance instCommRingZLoc (N : Nat) (hN : 1 ≤ N) : CommRing (ZLoc N hN) where
  add := zlocAdd N hN
  add_assoc := zlocAdd_assoc N hN
  zero := zlocZero N hN
  zero_add := zlocZero_add N hN
  add_zero := zlocAdd_zero N hN
  nsmul := zlocNsmul N hN
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := zlocNeg N hN
  sub := fun a b => zlocAdd N hN a (zlocNeg N hN b)
  sub_eq_add_neg := fun _ _ => rfl
  zsmul := zlocZsmul N hN
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := zlocNeg_add_cancel N hN
  add_comm := zlocAdd_comm N hN
  mul := zlocMul N hN
  left_distrib := zlocLeft_distrib N hN
  right_distrib := zlocRight_distrib N hN
  zero_mul := zlocZero_mul N hN
  mul_zero := zlocMul_zero N hN
  mul_assoc := zlocMul_assoc N hN
  one := zlocOne N hN
  one_mul := zlocOne_mul N hN
  mul_one := zlocMul_one N hN
  npow := zlocNpow N hN
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  natCast := zlocOfNat N hN
  natCast_zero := rfl
  natCast_succ := zlocOfNat_succ N hN
  intCast := zlocOfInt N hN
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun n => by
    change zlocOfInt N hN (Int.negSucc n) = zlocNeg N hN (zlocOfNat N hN (n + 1))
    rw [Int.negSucc_eq, zlocOfInt_neg]
    rfl
  mul_comm := zlocMul_comm N hN

lemma zlocSum_eq_finset_sum (N : Nat) (hN : 1 ≤ N) (f : Nat → ZLoc N hN) (m : Nat) :
    zlocSum N hN f m = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero =>
    rw [zlocSum, Finset.range_zero, Finset.sum_empty]
    rfl
  | succ m ih =>
    rw [zlocSum, Finset.sum_range_succ, ih]
    rfl

end ZLocRing

section Part1

lemma fact_pos (d : Nat) : 0 < fact d := by
  induction d with
  | zero => simp [fact]
  | succ d ih => exact Nat.mul_pos (Nat.succ_pos d) ih

lemma fact_eq_factorial (d : Nat) : fact d = Nat.factorial d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fact, Nat.factorial_succ, ih]

lemma natPrime_iff_prime {p : Nat} : NatPrime p ↔ Nat.Prime p := by
  constructor
  · rintro ⟨hp2, hdiv⟩
    rw [Nat.prime_def_lt']
    refine ⟨hp2, fun m hm2 hmlt => ?_⟩
    intro hdvd
    rcases hdiv m hdvd with rfl | rfl <;> omega
  · intro hp
    refine ⟨hp.two_le, fun d hdvd => hp.eq_one_or_self_of_dvd d hdvd⟩

lemma zloc_unit_iff_dvd_pow (N m : Nat) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (∃ u : ZLoc N hN, zlocMul N hN (zlocOfNat N hN m) u = zlocOne N hN) ↔
      ∃ k : Nat, m ∣ N ^ k := by
  constructor
  · rintro ⟨u, hu⟩
    refine Quotient.inductionOn u (fun ⟨a, k⟩ h => ?_) hu
    have hrel := Quotient.exact h
    change zlocRel N (zlocMulRaw ⟨(m : Int), 0⟩ ⟨a, k⟩) ⟨1, 0⟩ at hrel
    unfold zlocRel zlocMulRaw at hrel
    simp only [pow_zero, Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul] at hrel
    have hpos : (0 : Int) < ((N ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.pow_pos hN)
    have hma_pos : (0 : Int) < (m : Int) * a := hrel ▸ hpos
    have ha_pos : 0 < a := by nlinarith
    refine ⟨k, a.toNat, ?_⟩
    have ha_eq : (a.toNat : Int) = a := Int.toNat_of_nonneg (le_of_lt ha_pos)
    have hnat : ((m * a.toNat : Nat) : Int) = ((N ^ k : Nat) : Int) := by
      rw [Int.natCast_mul, ha_eq, hrel]
    exact (Int.ofNat.inj hnat).symm
  · rintro ⟨k, q, hq⟩
    refine ⟨Quotient.mk (zlocSetoid N hN) ⟨(q : Int), k⟩, Quotient.sound ?_⟩
    change zlocRel N (zlocMulRaw ⟨(m : Int), 0⟩ ⟨(q : Int), k⟩) ⟨1, 0⟩
    unfold zlocRel zlocMulRaw
    simp only [pow_zero, Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul]
    rw [← Int.natCast_mul, ← hq]

lemma dvd_of_dvd_pow {p N k : Nat} (hp : NatPrime p) (h : p ∣ N ^ k) : p ∣ N := by
  have hp' : Nat.Prime p := natPrime_iff_prime.mp hp
  exact hp'.dvd_of_dvd_pow h

lemma dvd_fact_of_le {p d : Nat} (hp1 : 1 ≤ p) (hpd : p ≤ d) : p ∣ fact d := by
  rw [fact_eq_factorial]
  exact Nat.dvd_factorial hp1 hpd

lemma dvd_pow_of_prime_dvd (N d : Nat) (hN : 1 ≤ N)
    (hprimes : ∀ p : Nat, NatPrime p → p ≤ d → p ∣ N) :
    ∀ m : Nat, 1 ≤ m → m ≤ d → ∃ k : Nat, m ∣ N ^ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmd
    by_cases hm_eq : m = 1
    · subst hm_eq
      exact ⟨0, one_dvd _⟩
    · have hm2 : 2 ≤ m := by omega
      by_cases hp : NatPrime m
      · exact ⟨1, by simpa using hprimes m hp hmd⟩
      · unfold NatPrime at hp
        push_neg at hp
        rcases hp hm2 with ⟨a, ha_dvd, ha1, ham⟩
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
        have ha_lt : a < m := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) ha_dvd) ham
        have ha_ge2 : 2 ≤ a := by omega
        rcases ha_dvd with ⟨b, rfl⟩
        have hb_pos : 0 < b := by
          by_contra hb0
          have : b = 0 := by omega
          subst this
          simp at hm2
        have hb_lt : b < a * b := by nlinarith
        obtain ⟨k1, hk1⟩ := ih a ha_lt (by omega) (le_trans (le_of_lt ha_lt) hmd)
        obtain ⟨k2, hk2⟩ := ih b hb_lt (by omega) (le_trans (le_of_lt hb_lt) hmd)
        refine ⟨k1 + k2, ?_⟩
        rw [pow_add]
        exact Nat.mul_dvd_mul hk1 hk2

lemma fact_dvd_pow_of_prime_dvd (N d : Nat) (hN : 1 ≤ N)
    (hprimes : ∀ p : Nat, NatPrime p → p ≤ d → p ∣ N) :
    ∃ k : Nat, fact d ∣ N ^ k := by
  induction d with
  | zero => exact ⟨0, by simp [fact]⟩
  | succ d ih =>
    have hprimes' : ∀ p : Nat, NatPrime p → p ≤ d → p ∣ N :=
      fun p hp hpd => hprimes p hp (Nat.le_succ_of_le hpd)
    obtain ⟨k1, hk1⟩ := ih hprimes'
    obtain ⟨k2, hk2⟩ := dvd_pow_of_prime_dvd N (d + 1) hN hprimes (d + 1) (Nat.succ_pos d) (le_refl _)
    refine ⟨k2 + k1, ?_⟩
    rw [fact, pow_add]
    exact Nat.mul_dvd_mul hk2 hk1

theorem part1_proof : Part1LocalizationCriterion := by
  refine ⟨?_, ?_, ?_⟩
  · exact zloc_unit_iff_dvd_pow
  · intro N d hN
    rw [zloc_unit_iff_dvd_pow N (fact d) hN (fact_pos d)]
    constructor
    · rintro ⟨k, hk⟩ p hp hpd
      have hpf : p ∣ fact d := dvd_fact_of_le (le_trans (by decide) hp.1) hpd
      exact dvd_of_dvd_pow hp (dvd_trans hpf hk)
    · exact fact_dvd_pow_of_prime_dvd N d hN
  · intro d
    refine ⟨fact d, fact_pos d, ⟨⟨Quotient.mk (zlocSetoid (fact d) (fact_pos d)) ⟨1, 1⟩, ?_⟩⟩⟩
    apply Quotient.sound
    change zlocRel (fact d) (zlocMulRaw ⟨(fact d : Int), 0⟩ ⟨1, 1⟩) ⟨1, 0⟩
    unfold zlocRel zlocMulRaw
    simp only [pow_zero, pow_one, Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul]

end Part1

section TPRingSection

structure TPRing (N : Nat) (hN : 1 ≤ N) (d : Nat) where
  toTP : TruncPoly N hN d

lemma TPRing.ext {N : Nat} {hN : 1 ≤ N} {d : Nat} {f g : TPRing N hN d}
    (h : f.toTP = g.toTP) : f = g := by
  cases f; cases g; cases h; rfl

def tpGet {N : Nat} {hN : 1 ≤ N} {d : Nat} (f : TruncPoly N hN d) (k : Nat) : ZLoc N hN :=
  if hk : k < d + 1 then f ⟨k, hk⟩ else zlocZero N hN

lemma tpGet_lt {N : Nat} {hN : 1 ≤ N} {d : Nat} (f : TruncPoly N hN d) {k : Nat} (hk : k < d + 1) :
    tpGet f k = f ⟨k, hk⟩ :=
  dif_pos hk

lemma tpGet_ge {N : Nat} {hN : 1 ≤ N} {d : Nat} (f : TruncPoly N hN d) {k : Nat} (hk : d + 1 ≤ k) :
    tpGet f k = zlocZero N hN :=
  dif_neg (Nat.not_lt_of_le hk)

lemma tp_ext_get {N : Nat} {hN : 1 ≤ N} {d : Nat} {f g : TruncPoly N hN d}
    (h : ∀ k, k < d + 1 → tpGet f k = tpGet g k) : f = g := by
  funext i
  have hi := h i.val i.isLt
  simpa [tpGet, i.isLt] using hi

lemma tpGet_zero {N : Nat} {hN : 1 ≤ N} {d : Nat} (k : Nat) :
    tpGet (tpZero N hN d) k = zlocZero N hN := by
  by_cases hk : k < d + 1
  · simp [tpGet, hk, tpZero]
  · simp [tpGet, hk]

lemma tpGet_one {N : Nat} {hN : 1 ≤ N} {d : Nat} (k : Nat) :
    tpGet (tpOne N hN d) k = if k = 0 then zlocOne N hN else zlocZero N hN := by
  by_cases hk : k < d + 1
  · simp [tpGet, hk, tpOne]
  · have hk0 : k ≠ 0 := by omega
    simp [tpGet, hk, hk0]

lemma tpGet_add {N : Nat} {hN : 1 ≤ N} {d : Nat} (f g : TruncPoly N hN d) (k : Nat) :
    tpGet (tpAdd N hN d f g) k = tpGet f k + tpGet g k := by
  by_cases hk : k < d + 1
  · simp [tpGet, hk, tpAdd]; rfl
  · simp [tpGet, hk]; exact (zlocAdd_zero N hN (zlocZero N hN)).symm

lemma tpGet_neg {N : Nat} {hN : 1 ≤ N} {d : Nat} (f : TruncPoly N hN d) (k : Nat) :
    tpGet (tpNeg N hN d f) k = -tpGet f k := by
  by_cases hk : k < d + 1
  · simp [tpGet, hk, tpNeg]; rfl
  · simp [tpGet, hk]; exact (neg_zero : -(zlocZero N hN) = zlocZero N hN).symm

lemma tpGet_scale {N : Nat} {hN : 1 ≤ N} {d : Nat} (c : ZLoc N hN) (f : TruncPoly N hN d) (k : Nat) :
    tpGet (tpScale N hN d c f) k = c * tpGet f k := by
  by_cases hk : k < d + 1
  · simp [tpGet, hk, tpScale]; rfl
  · simp [tpGet, hk]; exact (mul_zero c).symm

lemma tpGet_mul {N : Nat} {hN : 1 ≤ N} {d : Nat} (f g : TruncPoly N hN d) {k : Nat} (hk : k < d + 1) :
    tpGet (tpMul N hN d f g) k = ∑ j ∈ Finset.range (k + 1), tpGet f j * tpGet g (k - j) := by
  rw [tpGet_lt _ hk, tpMul, zlocSum_eq_finset_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hkj : k - j < d + 1 := Nat.lt_of_le_of_lt (Nat.sub_le k j) hk
  have hj_lt : j < d + 1 := Nat.lt_of_le_of_lt hj_le hk
  rw [dif_pos hj_le, tpGet_lt f hj_lt, tpGet_lt g hkj]
  rfl

lemma tpAdd_comm (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpAdd N hN d f g = tpAdd N hN d g f := by
  funext i; exact zlocAdd_comm N hN (f i) (g i)

lemma tpAdd_assoc (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d) :
    tpAdd N hN d (tpAdd N hN d f g) h = tpAdd N hN d f (tpAdd N hN d g h) := by
  funext i; exact zlocAdd_assoc N hN (f i) (g i) (h i)

lemma tpAdd_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpAdd N hN d f (tpZero N hN d) = f := by
  funext i; exact zlocAdd_zero N hN (f i)

lemma tpZero_add (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpAdd N hN d (tpZero N hN d) f = f := by
  funext i; exact zlocZero_add N hN (f i)

lemma tpNeg_add_cancel (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpAdd N hN d (tpNeg N hN d f) f = tpZero N hN d := by
  funext i; exact zlocNeg_add_cancel N hN (f i)

lemma tpMul_comm (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) :
    tpMul N hN d f g = tpMul N hN d g f := by
  refine tp_ext_get fun k hk => ?_
  rw [tpGet_mul f g hk, tpGet_mul g f hk]
  rw [← Finset.sum_range_reflect (fun j => tpGet g j * tpGet f (k - j)) (k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - 1 - j = k - j := by omega
  have hsub2 : k - (k - j) = j := by omega
  rw [hsub, hsub2, mul_comm]

lemma tpMul_assoc (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d) :
    tpMul N hN d (tpMul N hN d f g) h = tpMul N hN d f (tpMul N hN d g h) := by
  refine tp_ext_get fun n hn => ?_
  rw [tpGet_mul (tpMul N hN d f g) h hn, tpGet_mul f (tpMul N hN d g h) hn]
  have hLHS : ∑ j ∈ Finset.range (n + 1), tpGet (tpMul N hN d f g) j * tpGet h (n - j) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
        tpGet f k * tpGet g (j - k) * tpGet h (n - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < d + 1 := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hn
    rw [tpGet_mul f g hj_lt, Finset.sum_mul]
  have hRHS : ∑ k ∈ Finset.range (n + 1), tpGet f k * tpGet (tpMul N hN d g h) (n - k) =
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n - k + 1),
        tpGet f k * (tpGet g l * tpGet h (n - k - l)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnk_lt : n - k < d + 1 := Nat.lt_of_le_of_lt (Nat.sub_le n k) hn
    rw [tpGet_mul g h hnk_lt, Finset.mul_sum]
  rw [hLHS, hRHS]
  have hL2 : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
        tpGet f k * tpGet g (j - k) * tpGet h (n - j) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if k ≤ j then tpGet f k * tpGet g (j - k) * tpGet h (n - j) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    have hflt : Finset.filter (fun k => k ≤ j) (Finset.range (n + 1)) = Finset.range (j + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hflt]
  rw [hL2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter]
  let emb : Nat ↪ Nat := ⟨(k + ·), fun _ _ h => Nat.add_left_cancel h⟩
  have hemb : ∀ x, emb x = k + x := fun _ => rfl
  have hflt : Finset.filter (fun j => k ≤ j) (Finset.range (n + 1)) =
      (Finset.range (n - k + 1)).map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, hemb]
    constructor
    · rintro ⟨hjn, hkj⟩
      exact ⟨j - k, by omega, Nat.add_sub_cancel' hkj⟩
    · rintro ⟨l, hl, rfl⟩
      omega
  rw [hflt, Finset.sum_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hemb]
  have hsub1 : k + l - k = l := by omega
  have hsub2 : n - (k + l) = n - k - l := by omega
  rw [hsub1, hsub2, mul_assoc]

lemma tpMul_one (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpMul N hN d f (tpOne N hN d) = f := by
  refine tp_ext_get fun n hn => ?_
  rw [tpGet_mul f (tpOne N hN d) hn]
  have hcongr : ∑ j ∈ Finset.range (n + 1), tpGet f j * tpGet (tpOne N hN d) (n - j) =
      ∑ j ∈ Finset.range (n + 1), if j = n then tpGet f n else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [tpGet_one]
    by_cases hjn : j = n
    · subst hjn; simp [show zlocOne N hN = (1 : ZLoc N hN) from rfl]
    · have hnz : n - j ≠ 0 := by omega
      simp [hjn, hnz, show zlocZero N hN = (0 : ZLoc N hN) from rfl]
  rw [hcongr, Finset.sum_ite_eq']
  simp

lemma tpOne_mul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpMul N hN d (tpOne N hN d) f = f := by
  rw [tpMul_comm, tpMul_one]

lemma tpMul_zero (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpMul N hN d f (tpZero N hN d) = tpZero N hN d := by
  refine tp_ext_get fun n hn => ?_
  rw [tpGet_mul f (tpZero N hN d) hn, tpGet_zero]
  simp [tpGet_zero, show zlocZero N hN = (0 : ZLoc N hN) from rfl]

lemma tpZero_mul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) :
    tpMul N hN d (tpZero N hN d) f = tpZero N hN d := by
  rw [tpMul_comm, tpMul_zero]

lemma tpLeft_distrib (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d) :
    tpMul N hN d f (tpAdd N hN d g h) = tpAdd N hN d (tpMul N hN d f g) (tpMul N hN d f h) := by
  refine tp_ext_get fun n hn => ?_
  rw [tpGet_mul f _ hn, tpGet_add, tpGet_mul f g hn, tpGet_mul f h hn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tpGet_add, mul_add]

lemma tpRight_distrib (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g h : TruncPoly N hN d) :
    tpMul N hN d (tpAdd N hN d f g) h = tpAdd N hN d (tpMul N hN d f h) (tpMul N hN d g h) := by
  rw [tpMul_comm, tpLeft_distrib, tpMul_comm N hN d h f, tpMul_comm N hN d h g]

lemma tpScale_one (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN) :
    tpScale N hN d c (tpOne N hN d) = fun i => if i.val = 0 then c else zlocZero N hN := by
  funext i
  unfold tpScale tpOne
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]; exact zlocMul_one N hN c
  · simp only [hi, ↓reduceIte]; exact zlocMul_zero N hN c

lemma tpScale_eq_tpMul (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN) (f : TruncPoly N hN d) :
    tpScale N hN d c f = tpMul N hN d (tpScale N hN d c (tpOne N hN d)) f := by
  refine tp_ext_get fun n hn => ?_
  rw [tpGet_scale, tpGet_mul _ f hn]
  have hcongr : ∑ j ∈ Finset.range (n + 1), tpGet (tpScale N hN d c (tpOne N hN d)) j * tpGet f (n - j) =
      ∑ j ∈ Finset.range (n + 1), if j = 0 then c * tpGet f n else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tpGet_scale, tpGet_one]
    by_cases hj0 : j = 0
    · subst hj0; simp [mul_one, show zlocOne N hN = (1 : ZLoc N hN) from rfl]
    · simp [hj0, show zlocZero N hN = (0 : ZLoc N hN) from rfl]
  rw [hcongr, Finset.sum_ite_eq']
  simp

def tpNsmul (N : Nat) (hN : 1 ≤ N) (d : Nat) : Nat → TPRing N hN d → TPRing N hN d
  | 0, _ => ⟨tpZero N hN d⟩
  | n + 1, f => ⟨tpAdd N hN d (tpNsmul N hN d n f).toTP f.toTP⟩

def tpZsmul (N : Nat) (hN : 1 ≤ N) (d : Nat) : Int → TPRing N hN d → TPRing N hN d
  | Int.ofNat n, f => tpNsmul N hN d n f
  | Int.negSucc n, f => ⟨tpNeg N hN d (tpNsmul N hN d (n + 1) f).toTP⟩

instance instCommRingTPRing (N : Nat) (hN : 1 ≤ N) (d : Nat) : CommRing (TPRing N hN d) where
  add f g := ⟨tpAdd N hN d f.toTP g.toTP⟩
  add_assoc f g h := TPRing.ext (tpAdd_assoc N hN d f.toTP g.toTP h.toTP)
  zero := ⟨tpZero N hN d⟩
  zero_add f := TPRing.ext (tpZero_add N hN d f.toTP)
  add_zero f := TPRing.ext (tpAdd_zero N hN d f.toTP)
  nsmul := tpNsmul N hN d
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg f := ⟨tpNeg N hN d f.toTP⟩
  sub f g := ⟨tpSub N hN d f.toTP g.toTP⟩
  sub_eq_add_neg _ _ := rfl
  zsmul := tpZsmul N hN d
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel f := TPRing.ext (tpNeg_add_cancel N hN d f.toTP)
  add_comm f g := TPRing.ext (tpAdd_comm N hN d f.toTP g.toTP)
  mul f g := ⟨tpMul N hN d f.toTP g.toTP⟩
  left_distrib f g h := TPRing.ext (tpLeft_distrib N hN d f.toTP g.toTP h.toTP)
  right_distrib f g h := TPRing.ext (tpRight_distrib N hN d f.toTP g.toTP h.toTP)
  zero_mul f := TPRing.ext (tpZero_mul N hN d f.toTP)
  mul_zero f := TPRing.ext (tpMul_zero N hN d f.toTP)
  mul_assoc f g h := TPRing.ext (tpMul_assoc N hN d f.toTP g.toTP h.toTP)
  one := ⟨tpOne N hN d⟩
  one_mul f := TPRing.ext (tpOne_mul N hN d f.toTP)
  mul_one f := TPRing.ext (tpMul_one N hN d f.toTP)
  npow n f := ⟨tpPow N hN d f.toTP n⟩
  npow_zero _ := rfl
  npow_succ n f := TPRing.ext (by
    change tpMul N hN d f.toTP (tpPow N hN d f.toTP n) =
      tpMul N hN d (tpPow N hN d f.toTP n) f.toTP
    exact tpMul_comm N hN d _ _)
  natCast n := ⟨tpScale N hN d (zlocOfNat N hN n) (tpOne N hN d)⟩
  natCast_zero := TPRing.ext (by
    funext i; exact zlocZero_mul N hN _)
  natCast_succ n := TPRing.ext (by
    funext i
    change zlocMul N hN (zlocOfNat N hN (n + 1)) (tpOne N hN d i) =
      zlocAdd N hN (zlocMul N hN (zlocOfNat N hN n) (tpOne N hN d i)) (tpOne N hN d i)
    rw [zlocOfNat_succ, zlocRight_distrib, zlocOne_mul])
  intCast z := ⟨tpScale N hN d (zlocOfInt N hN z) (tpOne N hN d)⟩
  intCast_ofNat _ := rfl
  intCast_negSucc n := TPRing.ext (by
    funext i
    change zlocMul N hN (zlocOfInt N hN (Int.negSucc n)) (tpOne N hN d i) =
      zlocNeg N hN (zlocMul N hN (zlocOfNat N hN (n + 1)) (tpOne N hN d i))
    rw [Int.negSucc_eq, zlocOfInt_neg]
    have : zlocNeg N hN (zlocOfNat N hN (n + 1)) = -zlocOfNat N hN (n + 1) := rfl
    change (-zlocOfInt N hN (n + 1 : Int)) * (tpOne N hN d i) =
      -(zlocOfNat N hN (n + 1) * (tpOne N hN d i))
    rw [neg_mul]
    rfl)
  mul_comm f g := TPRing.ext (tpMul_comm N hN d f.toTP g.toTP)

lemma tpSum_eq_finset_sum {N : Nat} {hN : 1 ≤ N} {d : Nat} (F : Nat → TruncPoly N hN d) (m : Nat) :
    (⟨tpSum N hN d F m⟩ : TPRing N hN d) = ∑ k ∈ Finset.range m, ⟨F k⟩ := by
  induction m with
  | zero =>
    rw [tpSum, Finset.range_zero, Finset.sum_empty]
    rfl
  | succ m ih =>
    rw [tpSum, Finset.sum_range_succ, ← ih]
    rfl

def tpC {N : Nat} {hN : 1 ≤ N} {d : Nat} (c : ZLoc N hN) : TPRing N hN d :=
  ⟨tpScale N hN d c (tpOne N hN d)⟩

lemma tpC_mul {N : Nat} {hN : 1 ≤ N} {d : Nat} (c : ZLoc N hN) (f : TPRing N hN d) :
    tpC c * f = ⟨tpScale N hN d c f.toTP⟩ :=
  TPRing.ext (tpScale_eq_tpMul N hN d c f.toTP).symm

lemma tpC_add {N : Nat} {hN : 1 ≤ N} {d : Nat} (a b : ZLoc N hN) :
    (tpC a : TPRing N hN d) + tpC b = tpC (a + b) := by
  apply TPRing.ext
  funext i
  change zlocAdd N hN (zlocMul N hN a (tpOne N hN d i)) (zlocMul N hN b (tpOne N hN d i)) =
    zlocMul N hN (zlocAdd N hN a b) (tpOne N hN d i)
  exact (zlocRight_distrib N hN a b _).symm

lemma tpC_mul_tpC {N : Nat} {hN : 1 ≤ N} {d : Nat} (a b : ZLoc N hN) :
    (tpC a : TPRing N hN d) * tpC b = tpC (a * b) := by
  rw [tpC_mul]
  apply TPRing.ext
  funext i
  exact (zlocMul_assoc N hN a b _).symm

lemma tpC_one {N : Nat} {hN : 1 ≤ N} {d : Nat} :
    (tpC (zlocOne N hN) : TPRing N hN d) = 1 := by
  apply TPRing.ext
  funext i
  exact zlocOne_mul N hN _

lemma tpC_zero {N : Nat} {hN : 1 ≤ N} {d : Nat} :
    (tpC (zlocZero N hN) : TPRing N hN d) = 0 := by
  apply TPRing.ext
  funext i
  exact zlocZero_mul N hN _

lemma tpC_nat {N : Nat} {hN : 1 ≤ N} {d : Nat} (n : Nat) :
    (tpC (zlocOfNat N hN n) : TPRing N hN d) = (n : TPRing N hN d) :=
  rfl

lemma tpC_neg {N : Nat} {hN : 1 ≤ N} {d : Nat} (a : ZLoc N hN) :
    (tpC (-a) : TPRing N hN d) = -tpC a := by
  apply TPRing.ext
  funext i
  change (-a) * (tpOne N hN d i) = -(a * (tpOne N hN d i))
  exact neg_mul a _

lemma tpC_pow_neg_one {N : Nat} {hN : 1 ≤ N} {d : Nat} (k : Nat) :
    (tpC ((-1 : ZLoc N hN) ^ k) : TPRing N hN d) = (-1 : TPRing N hN d) ^ k := by
  induction k with
  | zero => simp [show (1 : ZLoc N hN) = zlocOne N hN from rfl, tpC_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← tpC_mul_tpC, ih, tpC_neg,
      show (1 : ZLoc N hN) = zlocOne N hN from rfl, tpC_one]

lemma tpPow_zero_const {N : Nat} {hN : 1 ≤ N} {d : Nat} {x : TruncPoly N hN d}
    (hx : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    ∀ (k : Nat) (i : Fin (d + 1)), i.val < k → tpPow N hN d x k i = zlocZero N hN := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rw [tpPow, tpMul, zlocSum_eq_finset_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [dif_pos hj_le]
    by_cases hj0 : j = 0
    · subst hj0
      have : x ⟨0, Nat.lt_of_le_of_lt hj_le i.isLt⟩ = zlocZero N hN := hx
      change x ⟨0, _⟩ * tpPow N hN d x k ⟨i.val - 0, _⟩ = zlocZero N hN
      rw [this]
      exact zero_mul _
    · have hij : i.val - j < k := by omega
      have hxk := ih ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ hij
      change x ⟨j, _⟩ * tpPow N hN d x k ⟨i.val - j, _⟩ = zlocZero N hN
      rw [hxk]
      exact mul_zero _

lemma tpPow_eq_zero_of_lt {N : Nat} {hN : 1 ≤ N} {d : Nat} {x : TPRing N hN d}
    (hx : x.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) {k : Nat} (hk : d < k) :
    x ^ k = 0 := by
  apply TPRing.ext
  funext i
  exact tpPow_zero_const hx k i (lt_of_lt_of_le i.isLt hk)

lemma tpPow_mul_tpPow_eq_zero {N : Nat} {hN : 1 ≤ N} {d : Nat} {x y : TPRing N hN d}
    (hx : x.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN)
    (hy : y.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN)
    {i j : Nat} (hij : d < i + j) :
    x ^ i * y ^ j = 0 := by
  apply TPRing.ext
  refine tp_ext_get fun m hm => ?_
  change tpGet (tpMul N hN d (tpPow N hN d x.toTP i) (tpPow N hN d y.toTP j)) m = tpGet (tpZero N hN d) m
  rw [tpGet_mul _ _ hm, tpGet_zero]
  refine Finset.sum_eq_zero fun a ha => ?_
  have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  by_cases hai : a < i
  · have ha_lt : a < d + 1 := Nat.lt_of_le_of_lt ha_le hm
    rw [tpGet_lt _ ha_lt]
    change tpPow N hN d x.toTP i ⟨a, ha_lt⟩ * _ = 0
    rw [tpPow_zero_const hx i ⟨a, ha_lt⟩ hai]
    exact zero_mul _
  · have hmj : m - a < j := by omega
    have hma_lt : m - a < d + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm
    rw [tpGet_lt _ hma_lt]
    change _ * tpPow N hN d y.toTP j ⟨m - a, hma_lt⟩ = 0
    rw [tpPow_zero_const hy j ⟨m - a, hma_lt⟩ hmj]
    exact mul_zero _

lemma tpAdd_zero_const {N : Nat} {hN : 1 ≤ N} {d : Nat} {x y : TruncPoly N hN d}
    (hx : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN)
    (hy : y ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (tpAdd N hN d x y) ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
  change x ⟨0, _⟩ + y ⟨0, _⟩ = 0
  rw [hx, hy]
  exact add_zero _

lemma tpNeg_zero_const {N : Nat} {hN : 1 ≤ N} {d : Nat} {x : TruncPoly N hN d}
    (hx : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (tpNeg N hN d x) ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
  change -x ⟨0, _⟩ = 0
  rw [hx]
  exact neg_zero

end TPRingSection

section FactInvLemmas

lemma fact_dvd_fact {k d : Nat} (hk : k ≤ d) : fact k ∣ fact d := by
  rw [fact_eq_factorial, fact_eq_factorial]
  exact Nat.factorial_dvd_factorial hk

lemma zlocOfNat_mul' (N : Nat) (hN : 1 ≤ N) (a b : Nat) :
    zlocOfNat N hN (a * b) = zlocOfNat N hN a * zlocOfNat N hN b :=
  zlocOfNat_mul N hN a b

lemma mul_invFact {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    {k : Nat} (hk : k ≤ d) :
    zlocOfNat N hN (fact k) * invFact N hN d fi k = zlocOne N hN := by
  unfold invFact
  change zlocOfNat N hN (fact k) * (zlocOfNat N hN (fact d / fact k) * fi.invFactD) = zlocOne N hN
  rw [← mul_assoc]
  have h1 : zlocOfNat N hN (fact k) * zlocOfNat N hN (fact d / fact k) = zlocOfNat N hN (fact d) := by
    rw [← zlocOfNat_mul', Nat.mul_div_cancel' (fact_dvd_fact hk)]
  rw [h1]
  exact fi.hinv

lemma mul_invNat {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    {k : Nat} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    zlocOfNat N hN k * invNat N hN d fi k = zlocOne N hN := by
  unfold invNat
  change zlocOfNat N hN k * (zlocOfNat N hN (fact (k - 1)) * invFact N hN d fi k) = zlocOne N hN
  rw [← mul_assoc, ← zlocOfNat_mul']
  have hk_fact : k * fact (k - 1) = fact k := by
    cases k with
    | zero => omega
    | succ k' => simp [fact]
  rw [hk_fact]
  exact mul_invFact fi hkd

lemma invNat_mul_self {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    {k : Nat} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    invNat N hN d fi k * zlocOfNat N hN k = zlocOne N hN := by
  rw [mul_comm]
  exact mul_invNat fi hk1 hkd

lemma invFact_succ_mul_succ {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    {k : Nat} (hkd : k + 1 ≤ d) :
    invFact N hN d fi (k + 1) * zlocOfNat N hN (k + 1) = invFact N hN d fi k := by
  have hk_le : k ≤ d := Nat.le_of_succ_le hkd
  have h1 : zlocOfNat N hN (fact k) * (invFact N hN d fi (k + 1) * zlocOfNat N hN (k + 1)) =
      zlocOfNat N hN (fact k) * invFact N hN d fi k := by
    rw [mul_invFact fi hk_le]
    calc zlocOfNat N hN (fact k) * (invFact N hN d fi (k + 1) * zlocOfNat N hN (k + 1))
        = (zlocOfNat N hN (k + 1) * zlocOfNat N hN (fact k)) * invFact N hN d fi (k + 1) := by ring
      _ = zlocOfNat N hN (fact (k + 1)) * invFact N hN d fi (k + 1) := by
          rw [← zlocOfNat_mul', fact]
      _ = zlocOne N hN := mul_invFact fi hkd
  calc invFact N hN d fi (k + 1) * zlocOfNat N hN (k + 1)
      = zlocOne N hN * (invFact N hN d fi (k + 1) * zlocOfNat N hN (k + 1)) := (one_mul _).symm
    _ = (invFact N hN d fi k * zlocOfNat N hN (fact k)) * (invFact N hN d fi (k + 1) * zlocOfNat N hN (k + 1)) := by
        rw [mul_comm (invFact N hN d fi k), mul_invFact fi hk_le]
    _ = invFact N hN d fi k * (zlocOfNat N hN (fact k) * (invFact N hN d fi (k + 1) * zlocOfNat N hN (k + 1))) := by ring
    _ = invFact N hN d fi k * (zlocOfNat N hN (fact k) * invFact N hN d fi k) := by rw [h1]
    _ = invFact N hN d fi k * zlocOne N hN := by rw [mul_invFact fi hk_le]
    _ = invFact N hN d fi k := mul_one _

lemma invFact_zero {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d) :
    invFact N hN d fi 0 = zlocOne N hN := by
  have h := mul_invFact fi (Nat.zero_le d)
  rw [fact, show zlocOfNat N hN 1 = (1 : ZLoc N hN) from rfl, one_mul] at h
  exact h

lemma invFact_choose {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    {k i : Nat} (hk : k ≤ d) (hi : i ≤ k) :
    zlocOfNat N hN (Nat.choose k i) * invFact N hN d fi k =
      invFact N hN d fi i * invFact N hN d fi (k - i) := by
  have hid : i ≤ d := le_trans hi hk
  have hkid : k - i ≤ d := le_trans (Nat.sub_le k i) hk
  have hfact : fact i * fact (k - i) * Nat.choose k i = fact k := by
    rw [fact_eq_factorial, fact_eq_factorial, fact_eq_factorial,
      ← Nat.choose_mul_factorial_mul_factorial hi]
    ring
  have hmul : zlocOfNat N hN (fact i) * zlocOfNat N hN (fact (k - i)) *
      (zlocOfNat N hN (Nat.choose k i) * invFact N hN d fi k) = zlocOne N hN := by
    calc zlocOfNat N hN (fact i) * zlocOfNat N hN (fact (k - i)) *
          (zlocOfNat N hN (Nat.choose k i) * invFact N hN d fi k)
        = (zlocOfNat N hN (fact i) * zlocOfNat N hN (fact (k - i)) * zlocOfNat N hN (Nat.choose k i)) *
            invFact N hN d fi k := by ring
      _ = zlocOfNat N hN (fact k) * invFact N hN d fi k := by
          rw [← zlocOfNat_mul', ← zlocOfNat_mul', hfact]
      _ = zlocOne N hN := mul_invFact fi hk
  calc zlocOfNat N hN (Nat.choose k i) * invFact N hN d fi k
      = (invFact N hN d fi i * zlocOfNat N hN (fact i)) *
          (invFact N hN d fi (k - i) * zlocOfNat N hN (fact (k - i))) *
          (zlocOfNat N hN (Nat.choose k i) * invFact N hN d fi k) := by
          rw [mul_comm (invFact _ _ _ _ i), mul_invFact fi hid,
            mul_comm (invFact _ _ _ _ (k - i)), mul_invFact fi hkid,
            show zlocOne N hN = (1 : ZLoc N hN) from rfl, one_mul, one_mul]
    _ = invFact N hN d fi i * invFact N hN d fi (k - i) *
          (zlocOfNat N hN (fact i) * zlocOfNat N hN (fact (k - i)) *
            (zlocOfNat N hN (Nat.choose k i) * invFact N hN d fi k)) := by ring
    _ = invFact N hN d fi i * invFact N hN d fi (k - i) * zlocOne N hN := by rw [hmul]
    _ = invFact N hN d fi i * invFact N hN d fi (k - i) := mul_one _

lemma zloc_cancel_nat {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    {k : Nat} (hk1 : 1 ≤ k) (hkd : k ≤ d) {a b : ZLoc N hN}
    (h : zlocOfNat N hN k * a = zlocOfNat N hN k * b) : a = b := by
  calc a = (invNat N hN d fi k * zlocOfNat N hN k) * a := by
            rw [invNat_mul_self fi hk1 hkd, show zlocOne N hN = (1 : ZLoc N hN) from rfl, one_mul]
    _ = invNat N hN d fi k * (zlocOfNat N hN k * a) := by ring
    _ = invNat N hN d fi k * (zlocOfNat N hN k * b) := by rw [h]
    _ = (invNat N hN d fi k * zlocOfNat N hN k) * b := by ring
    _ = b := by rw [invNat_mul_self fi hk1 hkd, show zlocOne N hN = (1 : ZLoc N hN) from rfl, one_mul]

end FactInvLemmas

section Part2

lemma tpExp_as_sum {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    (x : TPRing N hN d) :
    (⟨tpExp N hN d fi x.toTP⟩ : TPRing N hN d) =
      ∑ k ∈ Finset.range (d + 1), tpC (invFact N hN d fi k) * x ^ k := by
  unfold tpExp
  rw [tpSum_eq_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tpC_mul]
  rfl

lemma tpExp_const {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    {x : TruncPoly N hN d} (hx : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpExp N hN d fi x ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN := by
  have h : (⟨tpExp N hN d fi x⟩ : TPRing N hN d).toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN := by
    have hsum := tpExp_as_sum fi ⟨x⟩
    have hev : (∑ k ∈ Finset.range (d + 1), tpC (invFact N hN d fi k) * (⟨x⟩ : TPRing N hN d) ^ k).toTP ⟨0, Nat.zero_lt_succ d⟩ =
        ∑ k ∈ Finset.range (d + 1), invFact N hN d fi k * tpPow N hN d x k ⟨0, Nat.zero_lt_succ d⟩ := by
      clear hsum
      induction (Finset.range (d + 1)) using Finset.induction with
      | empty => simp; rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : ∀ (u v : TPRing N hN d), (u + v).toTP ⟨0, Nat.zero_lt_succ d⟩ =
            u.toTP ⟨0, Nat.zero_lt_succ d⟩ + v.toTP ⟨0, Nat.zero_lt_succ d⟩ := fun _ _ => rfl
        rw [hadd, ih, tpC_mul]
        rfl
    change (⟨tpExp N hN d fi x⟩ : TPRing N hN d).toTP ⟨0, Nat.zero_lt_succ d⟩ = _
    rw [hsum, hev, Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range d, invFact N hN d fi (k + 1) * tpPow N hN d x (k + 1) ⟨0, Nat.zero_lt_succ d⟩ = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [tpPow_zero_const hx (k + 1) ⟨0, Nat.zero_lt_succ d⟩ (Nat.succ_pos k)]
      exact mul_zero _
    rw [htail, zero_add, invFact_zero fi]
    simp [tpPow, tpOne]
    exact one_mul _
  exact h

lemma tpLog_as_sum {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    (u : TPRing N hN d) :
    (⟨tpLog N hN d fi u.toTP⟩ : TPRing N hN d) =
      ∑ k ∈ Finset.range (d + 1),
        if k = 0 then 0
        else tpC ((-1 : ZLoc N hN) ^ (k - 1) * invNat N hN d fi k) * u ^ k := by
  unfold tpLog
  rw [tpSum_eq_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; simp; rfl
  · simp only [hk, ↓reduceIte]
    rw [tpC_mul]
    have hsign : (if (k - 1) % 2 = 0 then zlocOne N hN else zlocNeg N hN (zlocOne N hN)) =
        (-1 : ZLoc N hN) ^ (k - 1) := by
      have h2 : (-1 : ZLoc N hN) ^ (k - 1) =
          if (k - 1) % 2 = 0 then (1 : ZLoc N hN) else (-1 : ZLoc N hN) := by
        rw [← Nat.div_add_mod (k - 1) 2, pow_add, pow_mul]
        have hsq : (-1 : ZLoc N hN) ^ 2 = 1 := by ring
        rw [hsq, one_pow, one_mul]
        rcases Nat.mod_two_eq_zero_or_one (k - 1) with hm | hm <;> simp [hm]
      rw [h2]
      rfl
    change (⟨tpScale N hN d (zlocMul N hN _ (invNat N hN d fi k)) (tpPow N hN d u.toTP k)⟩ : TPRing N hN d) =
      ⟨tpScale N hN d ((-1 : ZLoc N hN) ^ (k - 1) * invNat N hN d fi k) (tpPow N hN d u.toTP k)⟩
    rw [hsign]
    rfl

lemma tpLog_const {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    {u : TruncPoly N hN d} (hu : u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpLog N hN d fi u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
  have hsum := tpLog_as_sum fi ⟨u⟩
  have hev : ∀ (s : Finset Nat) (F : Nat → TPRing N hN d),
      (∑ k ∈ s, F k).toTP ⟨0, Nat.zero_lt_succ d⟩ =
        ∑ k ∈ s, (F k).toTP ⟨0, Nat.zero_lt_succ d⟩ := by
    intro s F
    induction s using Finset.induction with
    | empty => simp; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : ∀ (p q : TPRing N hN d), (p + q).toTP ⟨0, Nat.zero_lt_succ d⟩ =
          p.toTP ⟨0, Nat.zero_lt_succ d⟩ + q.toTP ⟨0, Nat.zero_lt_succ d⟩ := fun _ _ => rfl
      rw [hadd, ih]
  change (⟨tpLog N hN d fi u⟩ : TPRing N hN d).toTP ⟨0, Nat.zero_lt_succ d⟩ = _
  rw [hsum, hev]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; simp; rfl
  · simp only [hk, ↓reduceIte, tpC_mul]
    change _ * tpPow N hN d u k ⟨0, Nat.zero_lt_succ d⟩ = 0
    rw [tpPow_zero_const hu k ⟨0, Nat.zero_lt_succ d⟩ (Nat.pos_of_ne_zero hk)]
    exact mul_zero _

lemma tpExp_add_proof {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    (x y : TruncPoly N hN d)
    (hx : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN)
    (hy : y ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpExp N hN d fi (tpAdd N hN d x y) = tpMul N hN d (tpExp N hN d fi x) (tpExp N hN d fi y) := by
  let X : TPRing N hN d := ⟨x⟩
  let Y : TPRing N hN d := ⟨y⟩
  refine congrArg TPRing.toTP (?_ : (⟨tpExp N hN d fi (X + Y).toTP⟩ : TPRing N hN d) =
    (⟨tpExp N hN d fi X.toTP⟩ : TPRing N hN d) * ⟨tpExp N hN d fi Y.toTP⟩)
  rw [tpExp_as_sum fi (X + Y), tpExp_as_sum fi X, tpExp_as_sum fi Y]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hL : ∑ k ∈ Finset.range (d + 1), tpC (invFact N hN d fi k) * (X + Y) ^ k =
      ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1),
        tpC (invFact N hN d fi i * invFact N hN d fi (k - i)) * (X ^ i * Y ^ (k - i)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← tpC_nat (Nat.choose k i)]
    calc tpC (invFact N hN d fi k) * (X ^ i * Y ^ (k - i) * tpC (zlocOfNat N hN (Nat.choose k i)))
        = (tpC (zlocOfNat N hN (Nat.choose k i)) * tpC (invFact N hN d fi k)) * (X ^ i * Y ^ (k - i)) := by ring
      _ = tpC (zlocOfNat N hN (Nat.choose k i) * invFact N hN d fi k) * (X ^ i * Y ^ (k - i)) := by
          rw [tpC_mul_tpC]
      _ = tpC (invFact N hN d fi i * invFact N hN d fi (k - i)) * (X ^ i * Y ^ (k - i)) := by
          rw [invFact_choose fi hkd hik]
  have hR : ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        tpC (invFact N hN d fi i) * X ^ i * (tpC (invFact N hN d fi j) * Y ^ j) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then
          tpC (invFact N hN d fi i * invFact N hN d fi j) * (X ^ i * Y ^ j)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i + j ≤ d
    · simp only [hij, ↓reduceIte, ← tpC_mul_tpC]; ring
    · simp only [hij, ↓reduceIte]
      have hgt : d < i + j := by omega
      calc tpC (invFact N hN d fi i) * X ^ i * (tpC (invFact N hN d fi j) * Y ^ j)
          = (tpC (invFact N hN d fi i) * tpC (invFact N hN d fi j)) * (X ^ i * Y ^ j) := by ring
        _ = (tpC (invFact N hN d fi i) * tpC (invFact N hN d fi j)) * 0 := by
            rw [tpPow_mul_tpPow_eq_zero hx hy hgt]
        _ = 0 := mul_zero _
  rw [hL, hR]
  let S := Finset.filter (fun p : Nat × Nat => p.1 + p.2 ≤ d)
    (Finset.range (d + 1) ×ˢ Finset.range (d + 1))
  have hL_S : ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1),
        tpC (invFact N hN d fi i * invFact N hN d fi (k - i)) * (X ^ i * Y ^ (k - i)) =
      ∑ p ∈ S, tpC (invFact N hN d fi p.1 * invFact N hN d fi p.2) * (X ^ p.1 * Y ^ p.2) := by
    rw [Finset.sum_sigma' (Finset.range (d + 1)) (fun k => Finset.range (k + 1))
      (fun k i => tpC (invFact N hN d fi i * invFact N hN d fi (k - i)) * (X ^ i * Y ^ (k - i)))]
    refine Finset.sum_bij (fun ⟨k, i⟩ _ => (i, k - i)) ?_ ?_ ?_ ?_
    · rintro ⟨k, i⟩ hki
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨k1, i1⟩ h1 ⟨k2, i2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hsub⟩
      have : k1 = k2 := by omega
      subst this
      rfl
    · rintro ⟨i, j⟩ hij
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp only [Nat.add_sub_cancel_left]
    · rintro ⟨k, i⟩ _
      rfl
  have hR_S : ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        (if i + j ≤ d then tpC (invFact N hN d fi i * invFact N hN d fi j) * (X ^ i * Y ^ j) else 0) =
      ∑ p ∈ S, tpC (invFact N hN d fi p.1 * invFact N hN d fi p.2) * (X ^ p.1 * Y ^ p.2) := by
    rw [← Finset.sum_product']
    exact (Finset.sum_filter (fun p : Nat × Nat => p.1 + p.2 ≤ d) _).symm
  rw [hL_S, hR_S]

section DerivCalculus

def tpTrunc {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TruncPoly N hN (n + 1)) : TruncPoly N hN n :=
  fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def tpDeriv {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TruncPoly N hN (n + 1)) : TruncPoly N hN n :=
  fun i => zlocOfNat N hN (i.val + 1) * f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def tpTruncR {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TPRing N hN (n + 1)) : TPRing N hN n :=
  ⟨tpTrunc f.toTP⟩

def tpDerivR {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TPRing N hN (n + 1)) : TPRing N hN n :=
  ⟨tpDeriv f.toTP⟩

lemma tpGet_tpTrunc {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TruncPoly N hN (n + 1))
    {k : Nat} (hk : k < n + 1) :
    tpGet (tpTrunc f) k = tpGet f k := by
  have hk' : k < n + 2 := Nat.lt_succ_of_lt hk
  rw [tpGet_lt _ hk, tpGet_lt _ hk', tpTrunc]

lemma tpTruncR_zero {N : Nat} {hN : 1 ≤ N} {n : Nat} :
    tpTruncR (0 : TPRing N hN (n + 1)) = 0 := by
  apply TPRing.ext; funext i; rfl

lemma tpTruncR_one {N : Nat} {hN : 1 ≤ N} {n : Nat} :
    tpTruncR (1 : TPRing N hN (n + 1)) = 1 := by
  apply TPRing.ext; funext i; rfl

lemma tpTruncR_add {N : Nat} {hN : 1 ≤ N} {n : Nat} (f g : TPRing N hN (n + 1)) :
    tpTruncR (f + g) = tpTruncR f + tpTruncR g := by
  apply TPRing.ext; funext i; rfl

lemma tpTruncR_neg {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TPRing N hN (n + 1)) :
    tpTruncR (-f) = -tpTruncR f := by
  apply TPRing.ext; funext i; rfl

lemma tpTruncR_sub {N : Nat} {hN : 1 ≤ N} {n : Nat} (f g : TPRing N hN (n + 1)) :
    tpTruncR (f - g) = tpTruncR f - tpTruncR g := by
  apply TPRing.ext; funext i; rfl

lemma tpTruncR_tpC {N : Nat} {hN : 1 ≤ N} {n : Nat} (c : ZLoc N hN) :
    tpTruncR (tpC c : TPRing N hN (n + 1)) = tpC c := by
  apply TPRing.ext; funext i; rfl

lemma tpTruncR_mul {N : Nat} {hN : 1 ≤ N} {n : Nat} (f g : TPRing N hN (n + 1)) :
    tpTruncR (f * g) = tpTruncR f * tpTruncR g := by
  apply TPRing.ext
  refine tp_ext_get fun k hk => ?_
  have hk' : k < n + 2 := Nat.lt_succ_of_lt hk
  change tpGet (tpTrunc (f * g).toTP) k = _
  rw [tpGet_tpTrunc _ hk]
  change tpGet (tpMul N hN (n + 1) f.toTP g.toTP) k =
    tpGet (tpMul N hN n (tpTrunc f.toTP) (tpTrunc g.toTP)) k
  rw [tpGet_mul _ _ hk', tpGet_mul _ _ hk]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj_lt : j < n + 1 := Nat.lt_of_le_of_lt hj_le hk
  have hkj_lt : k - j < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le k j) hk
  rw [tpGet_tpTrunc _ hj_lt, tpGet_tpTrunc _ hkj_lt]

lemma tpTruncR_pow {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TPRing N hN (n + 1)) (k : Nat) :
    tpTruncR (f ^ k) = (tpTruncR f) ^ k := by
  induction k with
  | zero => simp [tpTruncR_one]
  | succ k ih => rw [pow_succ, pow_succ, tpTruncR_mul, ih]

lemma tpTruncR_sum {N : Nat} {hN : 1 ≤ N} {n : Nat} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → TPRing N hN (n + 1)) :
    tpTruncR (∑ i ∈ s, F i) = ∑ i ∈ s, tpTruncR (F i) := by
  induction s using Finset.induction with
  | empty => simp [tpTruncR_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tpTruncR_add, ih]

lemma tpDerivR_zero {N : Nat} {hN : 1 ≤ N} {n : Nat} :
    tpDerivR (0 : TPRing N hN (n + 1)) = 0 := by
  apply TPRing.ext; funext i
  change zlocOfNat N hN (i.val + 1) * zlocZero N hN = zlocZero N hN
  exact mul_zero _

lemma tpDerivR_one {N : Nat} {hN : 1 ≤ N} {n : Nat} :
    tpDerivR (1 : TPRing N hN (n + 1)) = 0 := by
  apply TPRing.ext; funext i
  change zlocOfNat N hN (i.val + 1) * tpOne N hN (n + 1) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = zlocZero N hN
  simp [tpOne]; exact mul_zero _

lemma tpDerivR_add {N : Nat} {hN : 1 ≤ N} {n : Nat} (f g : TPRing N hN (n + 1)) :
    tpDerivR (f + g) = tpDerivR f + tpDerivR g := by
  apply TPRing.ext; funext i
  change zlocOfNat N hN (i.val + 1) * (f.toTP ⟨i.val + 1, _⟩ + g.toTP ⟨i.val + 1, _⟩) =
    zlocOfNat N hN (i.val + 1) * f.toTP ⟨i.val + 1, _⟩ + zlocOfNat N hN (i.val + 1) * g.toTP ⟨i.val + 1, _⟩
  exact mul_add _ _ _

lemma tpDerivR_neg {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TPRing N hN (n + 1)) :
    tpDerivR (-f) = -tpDerivR f := by
  apply TPRing.ext; funext i
  change zlocOfNat N hN (i.val + 1) * (-f.toTP ⟨i.val + 1, _⟩) =
    -(zlocOfNat N hN (i.val + 1) * f.toTP ⟨i.val + 1, _⟩)
  exact mul_neg _ _

lemma tpDerivR_sub {N : Nat} {hN : 1 ≤ N} {n : Nat} (f g : TPRing N hN (n + 1)) :
    tpDerivR (f - g) = tpDerivR f - tpDerivR g := by
  rw [sub_eq_add_neg, tpDerivR_add, tpDerivR_neg, ← sub_eq_add_neg]

lemma tpDerivR_scale {N : Nat} {hN : 1 ≤ N} {n : Nat} (c : ZLoc N hN) (f : TPRing N hN (n + 1)) :
    tpDerivR (tpC c * f) = tpC c * tpDerivR f := by
  rw [tpC_mul, tpC_mul]
  apply TPRing.ext; funext i
  change zlocOfNat N hN (i.val + 1) * (c * f.toTP ⟨i.val + 1, _⟩) =
    c * (zlocOfNat N hN (i.val + 1) * f.toTP ⟨i.val + 1, _⟩)
  ring

lemma tpDerivR_sum {N : Nat} {hN : 1 ≤ N} {n : Nat} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → TPRing N hN (n + 1)) :
    tpDerivR (∑ i ∈ s, F i) = ∑ i ∈ s, tpDerivR (F i) := by
  induction s using Finset.induction with
  | empty => simp [tpDerivR_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tpDerivR_add, ih]

lemma tpDerivR_mul {N : Nat} {hN : 1 ≤ N} {n : Nat} (f g : TPRing N hN (n + 1)) :
    tpDerivR (f * g) = tpDerivR f * tpTruncR g + tpTruncR f * tpDerivR g := by
  apply TPRing.ext
  refine tp_ext_get fun k hk => ?_
  have hk' : k + 1 < n + 2 := Nat.succ_lt_succ hk
  have hLHS : tpGet (tpDerivR (f * g)).toTP k =
      zlocOfNat N hN (k + 1) * ∑ j ∈ Finset.range (k + 2), tpGet f.toTP j * tpGet g.toTP (k + 1 - j) := by
    rw [tpGet_lt _ hk]
    change zlocOfNat N hN (k + 1) * tpMul N hN (n + 1) f.toTP g.toTP ⟨k + 1, hk'⟩ = _
    rw [← tpGet_lt (tpMul N hN (n + 1) f.toTP g.toTP) hk', tpGet_mul f.toTP g.toTP hk']
  have hR1 : tpGet (tpDerivR f * tpTruncR g).toTP k =
      ∑ a ∈ Finset.range (k + 1), zlocOfNat N hN (a + 1) * tpGet f.toTP (a + 1) * tpGet g.toTP (k - a) := by
    change tpGet (tpMul N hN n (tpDeriv f.toTP) (tpTrunc g.toTP)) k = _
    rw [tpGet_mul _ _ hk]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_lt : a < n + 1 := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hk
    have hka_lt : k - a < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le k a) hk
    rw [tpGet_lt _ ha_lt, tpGet_tpTrunc _ hka_lt, tpGet_lt _ (Nat.succ_lt_succ ha_lt)]
    rfl
  have hR2 : tpGet (tpTruncR f * tpDerivR g).toTP k =
      ∑ b ∈ Finset.range (k + 1), tpGet f.toTP b * (zlocOfNat N hN (k - b + 1) * tpGet g.toTP (k - b + 1)) := by
    change tpGet (tpMul N hN n (tpTrunc f.toTP) (tpDeriv g.toTP)) k = _
    rw [tpGet_mul _ _ hk]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_lt : b < n + 1 := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hk
    have hkb_lt : k - b < n + 1 := Nat.lt_of_le_of_lt (Nat.sub_le k b) hk
    rw [tpGet_tpTrunc _ hb_lt, tpGet_lt _ hkb_lt, tpGet_lt _ (Nat.succ_lt_succ hkb_lt)]
    rfl
  change tpGet (tpDerivR (f * g)).toTP k =
    tpGet (tpAdd N hN n (tpDerivR f * tpTruncR g).toTP (tpTruncR f * tpDerivR g).toTP) k
  rw [tpGet_add, hLHS, hR1, hR2, Finset.mul_sum]
  have hR1' : ∑ a ∈ Finset.range (k + 1), zlocOfNat N hN (a + 1) * tpGet f.toTP (a + 1) * tpGet g.toTP (k - a) =
      ∑ j ∈ Finset.range (k + 2), if j = 0 then 0 else zlocOfNat N hN j * tpGet f.toTP j * tpGet g.toTP (k + 1 - j) := by
    symm
    rw [Finset.sum_range_succ', if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_neg (Nat.succ_ne_zero a), Nat.succ_sub_succ_eq_sub]
  have hR2' : ∑ b ∈ Finset.range (k + 1), tpGet f.toTP b * (zlocOfNat N hN (k - b + 1) * tpGet g.toTP (k - b + 1)) =
      ∑ j ∈ Finset.range (k + 2), if j = k + 1 then 0 else zlocOfNat N hN (k + 1 - j) * tpGet f.toTP j * tpGet g.toTP (k + 1 - j) := by
    symm
    rw [Finset.sum_range_succ, if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne : b ≠ k + 1 := by omega
    have hsub : k - b + 1 = k + 1 - b := by omega
    rw [if_neg hne, hsub]
    ring
  rw [hR1', hR2', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hj0 : j = 0
  · subst hj0; simp; ring
  · by_cases hj1 : j = k + 1
    · subst hj1; simp; ring
    · simp only [hj0, ↓reduceIte, hj1]
      have hadd : zlocOfNat N hN j + zlocOfNat N hN (k + 1 - j) = zlocOfNat N hN (k + 1) := by
        change zlocAdd N hN (zlocOfInt N hN (j : Int)) (zlocOfInt N hN ((k + 1 - j : Nat) : Int)) =
          zlocOfInt N hN ((k + 1 : Nat) : Int)
        rw [← zlocOfInt_add]
        congr 1
        omega
      calc zlocOfNat N hN (k + 1) * (tpGet f.toTP j * tpGet g.toTP (k + 1 - j))
          = (zlocOfNat N hN j + zlocOfNat N hN (k + 1 - j)) * (tpGet f.toTP j * tpGet g.toTP (k + 1 - j)) := by
            rw [hadd]
        _ = zlocOfNat N hN j * tpGet f.toTP j * tpGet g.toTP (k + 1 - j) +
            zlocOfNat N hN (k + 1 - j) * tpGet f.toTP j * tpGet g.toTP (k + 1 - j) := by ring

lemma tpDerivR_pow {N : Nat} {hN : 1 ≤ N} {n : Nat} (f : TPRing N hN (n + 1)) (k : Nat) :
    tpDerivR (f ^ k) =
      if k = 0 then 0 else tpC (zlocOfNat N hN k) * (tpTruncR f) ^ (k - 1) * tpDerivR f := by
  induction k with
  | zero => simp [tpDerivR_one]
  | succ k ih =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ, tpDerivR_mul, ih]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, pow_zero, mul_zero, zero_mul, zero_add, tpTruncR_one, one_mul]
      rw [show zlocOfNat N hN 1 = zlocOne N hN from rfl, tpC_one, one_mul, one_mul]
    · simp only [hk0, ↓reduceIte]
      rw [tpTruncR_pow]
      have hsub : k = (k - 1) + 1 := by omega
      have hpow : tpTruncR f ^ k = tpTruncR f ^ (k - 1) * tpTruncR f := by
        conv_lhs => rw [hsub, pow_succ]
      rw [zlocOfNat_succ]
      change _ = tpC (zlocOfNat N hN k + zlocOne N hN) * tpTruncR f ^ k * tpDerivR f
      rw [← tpC_add, tpC_one]
      calc tpC (zlocOfNat N hN k) * tpTruncR f ^ (k - 1) * tpDerivR f * tpTruncR f + tpTruncR f ^ k * tpDerivR f
          = tpC (zlocOfNat N hN k) * (tpTruncR f ^ (k - 1) * tpTruncR f) * tpDerivR f + tpTruncR f ^ k * tpDerivR f := by ring
        _ = (tpC (zlocOfNat N hN k) + 1) * tpTruncR f ^ k * tpDerivR f := by rw [← hpow]; ring

lemma tp_eq_of_const_and_deriv {N : Nat} {hN : 1 ≤ N} {n : Nat} (fi : FactInv N hN (n + 1))
    {f g : TPRing N hN (n + 1)}
    (h0 : f.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = g.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩)
    (hd : tpDerivR f = tpDerivR g) : f = g := by
  apply TPRing.ext
  funext i
  cases h : i.val with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext h
    rw [hi, h0]
  | succ j =>
    have hj : j < n + 1 := by omega
    have hi : i = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext h
    have hdj := congrFun (congrArg TPRing.toTP hd) ⟨j, hj⟩
    change zlocOfNat N hN (j + 1) * f.toTP ⟨j + 1, _⟩ =
      zlocOfNat N hN (j + 1) * g.toTP ⟨j + 1, _⟩ at hdj
    rw [hi]
    exact zloc_cancel_nat fi (Nat.succ_pos j) (Nat.succ_le_of_lt hj) hdj

lemma tpDerivR_tpExp {N : Nat} {hN : 1 ≤ N} {n : Nat} (fi : FactInv N hN (n + 1))
    (x : TPRing N hN (n + 1))
    (hx : x.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = zlocZero N hN) :
    tpDerivR ⟨tpExp N hN (n + 1) fi x.toTP⟩ =
      tpTruncR ⟨tpExp N hN (n + 1) fi x.toTP⟩ * tpDerivR x := by
  rw [tpExp_as_sum fi x, tpDerivR_sum, tpTruncR_sum]
  have hL : ∑ k ∈ Finset.range (n + 2), tpDerivR (tpC (invFact N hN (n + 1) fi k) * x ^ k) =
      ∑ k ∈ Finset.range (n + 1),
        tpC (invFact N hN (n + 1) fi k) * (tpTruncR x) ^ k * tpDerivR x := by
    rw [Finset.sum_range_succ']
    have h0 : tpDerivR (tpC (invFact N hN (n + 1) fi 0) * x ^ 0) = 0 := by
      rw [pow_zero, mul_one, ← mul_one (tpC (invFact N hN (n + 1) fi 0)),
        tpDerivR_scale, tpDerivR_one, mul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k + 1 ≤ n + 1 := by
      have := Finset.mem_range.mp hk
      omega
    rw [tpDerivR_scale, tpDerivR_pow]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    calc tpC (invFact N hN (n + 1) fi (k + 1)) * (tpC (zlocOfNat N hN (k + 1)) * tpTruncR x ^ k * tpDerivR x)
        = (tpC (invFact N hN (n + 1) fi (k + 1)) * tpC (zlocOfNat N hN (k + 1))) * tpTruncR x ^ k * tpDerivR x := by ring
      _ = tpC (invFact N hN (n + 1) fi k) * tpTruncR x ^ k * tpDerivR x := by
          rw [tpC_mul_tpC, invFact_succ_mul_succ fi hk_le]
  have hR : (∑ k ∈ Finset.range (n + 2), tpTruncR (tpC (invFact N hN (n + 1) fi k) * x ^ k)) * tpDerivR x =
      ∑ k ∈ Finset.range (n + 1), tpC (invFact N hN (n + 1) fi k) * (tpTruncR x) ^ k * tpDerivR x := by
    rw [Finset.sum_range_succ]
    have hlast : tpTruncR (tpC (invFact N hN (n + 1) fi (n + 1)) * x ^ (n + 1)) = 0 := by
      rw [tpTruncR_mul, tpTruncR_tpC, tpTruncR_pow]
      have hx' : (tpTruncR x).toTP ⟨0, Nat.zero_lt_succ n⟩ = zlocZero N hN := hx
      rw [tpPow_eq_zero_of_lt hx' (Nat.lt_succ_self n), mul_zero]
    rw [hlast, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tpTruncR_mul, tpTruncR_tpC, tpTruncR_pow]
  rw [hL, hR]

def tpGeomInv {N : Nat} {hN : 1 ≤ N} (d : Nat) (w : TPRing N hN d) : TPRing N hN d :=
  ∑ j ∈ Finset.range (d + 1), tpC ((-1 : ZLoc N hN) ^ j) * w ^ j

lemma tpGeomInv_mul {N : Nat} {hN : 1 ≤ N} (d : Nat) {w : TPRing N hN d}
    (hw : w.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (1 + w) * tpGeomInv d w = 1 := by
  unfold tpGeomInv
  have h1 : (1 + w) * ∑ j ∈ Finset.range (d + 1), tpC ((-1 : ZLoc N hN) ^ j) * w ^ j =
      ∑ j ∈ Finset.range (d + 1), (-w) ^ j - ∑ j ∈ Finset.range (d + 1), (-w) ^ (j + 1) := by
    have hrew : ∑ j ∈ Finset.range (d + 1), tpC ((-1 : ZLoc N hN) ^ j) * w ^ j =
        ∑ j ∈ Finset.range (d + 1), (-w) ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tpC_pow_neg_one, ← mul_pow, neg_one_mul]
    rw [hrew, sub_eq_add_neg, add_mul, one_mul, Finset.mul_sum]
    have hneg : -∑ j ∈ Finset.range (d + 1), (-w) ^ (j + 1) =
        ∑ j ∈ Finset.range (d + 1), w * (-w) ^ j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    rw [hneg]
  rw [h1, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j => (-w) ^ j) (d + 1), pow_zero]
  have hzero : (-w) ^ (d + 1) = 0 := by
    refine tpPow_eq_zero_of_lt ?_ (Nat.lt_succ_self d)
    exact tpNeg_zero_const hw
  rw [hzero, sub_zero]

lemma tpGeomInv_const {N : Nat} {hN : 1 ≤ N} (d : Nat) {w : TPRing N hN d}
    (hw : w.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (tpGeomInv d w).toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN := by
  have h := congrFun (congrArg TPRing.toTP (tpGeomInv_mul d hw)) ⟨0, Nat.zero_lt_succ d⟩
  change (tpMul N hN d (1 + w).toTP (tpGeomInv d w).toTP) ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN at h
  rw [tpMul, zlocSum_eq_finset_sum, Nat.zero_add, Finset.range_one, Finset.sum_singleton] at h
  simp only [le_refl, ↓reduceDIte, Nat.sub_self] at h
  have h1w : (1 + w).toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN := by
    change tpOne N hN d ⟨0, Nat.zero_lt_succ d⟩ + w.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN
    rw [hw, show zlocZero N hN = (0 : ZLoc N hN) from rfl, add_zero]
    simp [tpOne]
  change (1 + w).toTP ⟨0, Nat.zero_lt_succ d⟩ * (tpGeomInv d w).toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocOne N hN at h
  rw [h1w] at h
  exact (one_mul _).symm.trans h

lemma tpTruncR_tpGeomInv {N : Nat} {hN : 1 ≤ N} (n : Nat) {w : TPRing N hN (n + 1)}
    (hw : w.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = zlocZero N hN) :
    tpTruncR (tpGeomInv (n + 1) w) = tpGeomInv n (tpTruncR w) := by
  unfold tpGeomInv
  rw [tpTruncR_sum, Finset.sum_range_succ]
  have hlast : tpTruncR (tpC ((-1 : ZLoc N hN) ^ (n + 1)) * w ^ (n + 1)) = 0 := by
    rw [tpTruncR_mul, tpTruncR_tpC, tpTruncR_pow]
    have hw' : (tpTruncR w).toTP ⟨0, Nat.zero_lt_succ n⟩ = zlocZero N hN := hw
    rw [tpPow_eq_zero_of_lt hw' (Nat.lt_succ_self n), mul_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tpTruncR_mul, tpTruncR_tpC, tpTruncR_pow]

lemma tpDerivR_tpLog {N : Nat} {hN : 1 ≤ N} {n : Nat} (fi : FactInv N hN (n + 1))
    (u : TPRing N hN (n + 1)) :
    tpDerivR ⟨tpLog N hN (n + 1) fi u.toTP⟩ =
      tpGeomInv n (tpTruncR u) * tpDerivR u := by
  rw [tpLog_as_sum fi u, tpDerivR_sum, Finset.sum_range_succ']
  simp only [↓reduceIte, tpDerivR_zero, add_zero]
  have hcongr : ∑ k ∈ Finset.range (n + 1),
        tpDerivR (if k + 1 = 0 then 0 else tpC ((-1 : ZLoc N hN) ^ (k + 1 - 1) * invNat N hN (n + 1) fi (k + 1)) * u ^ (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), tpC ((-1 : ZLoc N hN) ^ k) * tpTruncR u ^ k * tpDerivR u := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k + 1 ≤ n + 1 := by
      have := Finset.mem_range.mp hk
      omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [tpDerivR_scale, tpDerivR_pow]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    calc tpC ((-1 : ZLoc N hN) ^ k * invNat N hN (n + 1) fi (k + 1)) *
            (tpC (zlocOfNat N hN (k + 1)) * tpTruncR u ^ k * tpDerivR u)
        = (tpC ((-1 : ZLoc N hN) ^ k) * (tpC (invNat N hN (n + 1) fi (k + 1)) * tpC (zlocOfNat N hN (k + 1)))) *
            tpTruncR u ^ k * tpDerivR u := by rw [← tpC_mul_tpC]; ring
      _ = tpC ((-1 : ZLoc N hN) ^ k) * tpTruncR u ^ k * tpDerivR u := by
          rw [tpC_mul_tpC, invNat_mul_self fi (Nat.succ_pos k) hk_le, tpC_one, mul_one]
  rw [hcongr, ← Finset.sum_mul]
  rfl

lemma tpLog_exp_sub_one {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    (x : TruncPoly N hN d) (hx : x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpLog N hN d fi (tpSub N hN d (tpExp N hN d fi x) (tpOne N hN d)) = x := by
  cases d with
  | zero =>
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hi, tpLog_const fi, hx]
    change tpExp N hN 0 fi x ⟨0, Nat.zero_lt_succ 0⟩ - tpOne N hN 0 ⟨0, Nat.zero_lt_succ 0⟩ = 0
    rw [tpExp_const fi hx]
    simp [tpOne]
  | succ n =>
    let X : TPRing N hN (n + 1) := ⟨x⟩
    let E : TPRing N hN (n + 1) := ⟨tpExp N hN (n + 1) fi x⟩
    let U : TPRing N hN (n + 1) := E - 1
    let L : TPRing N hN (n + 1) := ⟨tpLog N hN (n + 1) fi U.toTP⟩
    have hLX : L = X := by
      have hU0 : U.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = zlocZero N hN := by
        change tpExp N hN (n + 1) fi x ⟨0, Nat.zero_lt_succ (n + 1)⟩ - tpOne N hN (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩ = 0
        rw [tpExp_const fi hx]
        simp [tpOne]
      have hL0 : L.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = zlocZero N hN := tpLog_const fi hU0
      refine tp_eq_of_const_and_deriv fi (by rw [hL0]; exact hx.symm) ?_
      have hEU : E = 1 + U := by simp [U]
      have hderiv_U : tpDerivR U = tpTruncR E * tpDerivR X := by
        rw [show U = E - 1 from rfl, tpDerivR_sub, tpDerivR_one, sub_zero]
        exact tpDerivR_tpExp fi X hx
      rw [show L = ⟨tpLog N hN (n + 1) fi U.toTP⟩ from rfl, tpDerivR_tpLog fi U, hderiv_U]
      have htrunc_E : tpTruncR E = 1 + tpTruncR U := by
        rw [hEU, tpTruncR_add, tpTruncR_one]
      rw [htrunc_E, ← mul_assoc, mul_comm (tpGeomInv n (tpTruncR U)) (1 + tpTruncR U),
        tpGeomInv_mul n (show (tpTruncR U).toTP ⟨0, Nat.zero_lt_succ n⟩ = zlocZero N hN from hU0), one_mul]
    exact congrArg TPRing.toTP hLX

lemma tpExp_log_eq_one_add {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    (u : TruncPoly N hN d) (hu : u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    tpExp N hN d fi (tpLog N hN d fi u) = tpAdd N hN d (tpOne N hN d) u := by
  cases d with
  | zero =>
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hi, tpExp_const fi (tpLog_const fi hu)]
    change zlocOne N hN = tpOne N hN 0 ⟨0, Nat.zero_lt_succ 0⟩ + u ⟨0, Nat.zero_lt_succ 0⟩
    rw [hu, show zlocZero N hN = (0 : ZLoc N hN) from rfl, add_zero]
    simp [tpOne]
  | succ n =>
    refine congrArg TPRing.toTP (?_ : (⟨tpExp N hN (n + 1) fi (tpLog N hN (n + 1) fi u)⟩ : TPRing N hN (n + 1)) = 1 + ⟨u⟩)
    let U0 : TPRing N hN (n + 1) := ⟨u⟩
    let L : TPRing N hN (n + 1) := ⟨tpLog N hN (n + 1) fi u⟩
    let E : TPRing N hN (n + 1) := ⟨tpExp N hN (n + 1) fi L.toTP⟩
    let U : TPRing N hN (n + 1) := 1 + U0
    let Uinv : TPRing N hN (n + 1) := tpGeomInv (n + 1) U0
    have hL0 : L.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = zlocZero N hN := tpLog_const fi hu
    have hE0 : E.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = zlocOne N hN := tpExp_const fi hL0
    have hUinv0 : Uinv.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = zlocOne N hN := tpGeomInv_const (n + 1) hu
    have hUUinv : U * Uinv = 1 := tpGeomInv_mul (n + 1) hu
    have htrunc_UUinv : tpTruncR U * tpTruncR Uinv = 1 := by
      rw [← tpTruncR_mul, hUUinv, tpTruncR_one]
    have hderiv_UUinv : tpDerivR U * tpTruncR Uinv + tpTruncR U * tpDerivR Uinv = 0 := by
      rw [← tpDerivR_mul, hUUinv, tpDerivR_one]
    have hderiv_U : tpDerivR U = tpDerivR U0 := by
      simp only [U, tpDerivR_add, tpDerivR_one, zero_add]
    have hderiv_E : tpDerivR E = tpTruncR E * tpTruncR Uinv * tpDerivR U := by
      rw [show E = ⟨tpExp N hN (n + 1) fi L.toTP⟩ from rfl, tpDerivR_tpExp fi L hL0,
        show L = ⟨tpLog N hN (n + 1) fi U0.toTP⟩ from rfl, tpDerivR_tpLog fi U0,
        ← tpTruncR_tpGeomInv n hu, ← hderiv_U]
      ring
    have hEUinv : E * Uinv = 1 := by
      refine tp_eq_of_const_and_deriv fi ?_ ?_
      · change (tpMul N hN (n + 1) E.toTP Uinv.toTP) ⟨0, Nat.zero_lt_succ (n + 1)⟩ =
          tpOne N hN (n + 1) ⟨0, Nat.zero_lt_succ (n + 1)⟩
        rw [tpMul, zlocSum_eq_finset_sum, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        simp only [le_refl, ↓reduceDIte, Nat.sub_self]
        change E.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ * Uinv.toTP ⟨0, Nat.zero_lt_succ (n + 1)⟩ = zlocOne N hN
        rw [hE0, hUinv0]
        exact mul_one _
      · rw [tpDerivR_mul, tpDerivR_one, hderiv_E]
        calc tpTruncR E * tpTruncR Uinv * tpDerivR U * tpTruncR Uinv + tpTruncR E * tpDerivR Uinv
            = tpTruncR E * (tpTruncR Uinv * (tpDerivR U * tpTruncR Uinv)) +
              (tpTruncR E * (tpTruncR Uinv * tpTruncR U)) * tpDerivR Uinv := by
                rw [mul_comm (tpTruncR Uinv) (tpTruncR U), htrunc_UUinv, mul_one]
                ring
          _ = tpTruncR E * tpTruncR Uinv * (tpDerivR U * tpTruncR Uinv + tpTruncR U * tpDerivR Uinv) := by ring
          _ = 0 := by rw [hderiv_UUinv, mul_zero]
    calc E = E * 1 := (mul_one E).symm
      _ = E * (Uinv * U) := by rw [mul_comm Uinv U, hUUinv]
      _ = (E * Uinv) * U := (mul_assoc E Uinv U).symm
      _ = U := by rw [hEUinv, one_mul]

end DerivCalculus

theorem part2_proof : Part2TruncExpLogIso := by
  intro N d hN fi
  exact ⟨tpExp_add_proof fi, tpLog_exp_sub_one fi, tpExp_log_eq_one_add fi⟩

end Part2

section Part3

lemma tpComp_as_sum {N : Nat} {hN : 1 ≤ N} {d : Nat} (f g : TPRing N hN d) :
    (⟨tpComp N hN d f.toTP g.toTP⟩ : TPRing N hN d) =
      ∑ k ∈ Finset.range (d + 1), tpC (tpGet f.toTP k) * g ^ k := by
  unfold tpComp
  rw [tpSum_eq_finset_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k < d + 1 := Finset.mem_range.mp hk
  rw [dif_pos hkd, tpC_mul, tpGet_lt _ hkd]
  rfl

lemma tpComp_add {N : Nat} {hN : 1 ≤ N} {d : Nat} (f g a : TPRing N hN d) :
    (⟨tpComp N hN d (f + g).toTP a.toTP⟩ : TPRing N hN d) =
      ⟨tpComp N hN d f.toTP a.toTP⟩ + ⟨tpComp N hN d g.toTP a.toTP⟩ := by
  rw [tpComp_as_sum, tpComp_as_sum, tpComp_as_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (f + g).toTP = tpAdd N hN d f.toTP g.toTP from rfl, tpGet_add, ← tpC_add, add_mul]

lemma tpComp_neg {N : Nat} {hN : 1 ≤ N} {d : Nat} (f a : TPRing N hN d) :
    (⟨tpComp N hN d (-f).toTP a.toTP⟩ : TPRing N hN d) = -⟨tpComp N hN d f.toTP a.toTP⟩ := by
  rw [tpComp_as_sum, tpComp_as_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (-f).toTP = tpNeg N hN d f.toTP from rfl, tpGet_neg, tpC_neg, neg_mul]

lemma tpComp_sub {N : Nat} {hN : 1 ≤ N} {d : Nat} (f g a : TPRing N hN d) :
    (⟨tpComp N hN d (f - g).toTP a.toTP⟩ : TPRing N hN d) =
      ⟨tpComp N hN d f.toTP a.toTP⟩ - ⟨tpComp N hN d g.toTP a.toTP⟩ := by
  rw [sub_eq_add_neg, tpComp_add, tpComp_neg, ← sub_eq_add_neg]

lemma tpComp_scale {N : Nat} {hN : 1 ≤ N} {d : Nat} (c : ZLoc N hN) (f a : TPRing N hN d) :
    (⟨tpComp N hN d (tpC c * f).toTP a.toTP⟩ : TPRing N hN d) =
      tpC c * ⟨tpComp N hN d f.toTP a.toTP⟩ := by
  rw [tpComp_as_sum, tpComp_as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcf : (tpC c * f).toTP = tpScale N hN d c f.toTP := congrArg TPRing.toTP (tpC_mul c f)
  change tpC (tpGet (tpC c * f).toTP k) * a ^ k = tpC c * (tpC (tpGet f.toTP k) * a ^ k)
  rw [hcf, tpGet_scale, ← tpC_mul_tpC, mul_assoc]

lemma tpComp_one {N : Nat} {hN : 1 ≤ N} {d : Nat} (a : TPRing N hN d) :
    (⟨tpComp N hN d (1 : TPRing N hN d).toTP a.toTP⟩ : TPRing N hN d) = 1 := by
  rw [tpComp_as_sum, Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range d, tpC (tpGet (1 : TPRing N hN d).toTP (k + 1)) * a ^ (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    change tpC (tpGet (tpOne N hN d) (k + 1)) * _ = 0
    rw [tpGet_one]
    simp [tpC_zero]
  rw [htail, zero_add]
  change tpC (tpGet (tpOne N hN d) 0) * a ^ 0 = 1
  rw [tpGet_one]
  simp [tpC_one]

lemma tpComp_var {N : Nat} {hN : 1 ≤ N} {d : Nat} {a : TPRing N hN d}
    (ha : a.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (⟨tpComp N hN d (tpVar N hN d) a.toTP⟩ : TPRing N hN d) = a := by
  rw [tpComp_as_sum]
  cases d with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    apply TPRing.ext
    funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hi, ha]
    change (tpC (tpGet (tpVar N hN 0) 0)).toTP ⟨0, Nat.zero_lt_succ 0⟩ = 0
    have hvar : tpGet (tpVar N hN 0) 0 = zlocZero N hN := by
      rw [tpGet_lt _ (Nat.zero_lt_succ 0)]
      simp [tpVar]
    rw [hvar, tpC_zero]
    rfl
  | succ n =>
    have h0 : tpGet (tpVar N hN (n + 1)) 0 = 0 := by
      rw [tpGet_lt _ (Nat.zero_lt_succ (n + 1))]; simp [tpVar]; rfl
    have h1 : tpGet (tpVar N hN (n + 1)) 1 = zlocOne N hN := by
      rw [tpGet_lt _ (by omega)]; simp [tpVar]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range n, tpC (tpGet (tpVar N hN (n + 1)) (k + 2)) * a ^ (k + 2) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k + 2 < n + 2
      · rw [tpGet_lt _ hk]
        have hne : k + 2 ≠ 1 := by omega
        simp [tpVar, hne, tpC_zero]
      · rw [tpGet_ge _ (by omega), tpC_zero, zero_mul]
    rw [htail, zero_add, h1, h0, tpC_one, show (0 : ZLoc N hN) = zlocZero N hN from rfl, tpC_zero]
    ring

lemma tpComp_mul {N : Nat} {hN : 1 ≤ N} {d : Nat} (f g : TPRing N hN d) {a : TPRing N hN d}
    (ha : a.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (⟨tpComp N hN d (f * g).toTP a.toTP⟩ : TPRing N hN d) =
      ⟨tpComp N hN d f.toTP a.toTP⟩ * ⟨tpComp N hN d g.toTP a.toTP⟩ := by
  rw [tpComp_as_sum, tpComp_as_sum, tpComp_as_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hL : ∑ k ∈ Finset.range (d + 1), tpC (tpGet (f * g).toTP k) * a ^ k =
      ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1),
        tpC (tpGet f.toTP i * tpGet g.toTP (k - i)) * a ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k < d + 1 := Finset.mem_range.mp hk
    change tpC (tpGet (tpMul N hN d f.toTP g.toTP) k) * a ^ k = _
    rw [tpGet_mul f.toTP g.toTP hkd]
    have hsumC : ∀ s : Finset Nat, ∀ F : Nat → ZLoc N hN,
        (tpC (∑ i ∈ s, F i) : TPRing N hN d) = ∑ i ∈ s, tpC (F i) := by
      intro s F
      induction s using Finset.induction with
      | empty => simp [show (0 : ZLoc N hN) = zlocZero N hN from rfl, tpC_zero]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← tpC_add, ih]
    rw [hsumC, Finset.sum_mul]
  have hR : ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        tpC (tpGet f.toTP i) * a ^ i * (tpC (tpGet g.toTP j) * a ^ j) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then tpC (tpGet f.toTP i * tpGet g.toTP j) * a ^ (i + j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i + j ≤ d
    · simp only [hij, ↓reduceIte, ← tpC_mul_tpC, pow_add]; ring
    · simp only [hij, ↓reduceIte]
      have hgt : d < i + j := by omega
      calc tpC (tpGet f.toTP i) * a ^ i * (tpC (tpGet g.toTP j) * a ^ j)
          = (tpC (tpGet f.toTP i) * tpC (tpGet g.toTP j)) * a ^ (i + j) := by rw [pow_add]; ring
        _ = (tpC (tpGet f.toTP i) * tpC (tpGet g.toTP j)) * 0 := by
            rw [tpPow_eq_zero_of_lt ha hgt]
        _ = 0 := mul_zero _
  rw [hL, hR]
  let S := Finset.filter (fun p : Nat × Nat => p.1 + p.2 ≤ d)
    (Finset.range (d + 1) ×ˢ Finset.range (d + 1))
  have hL_S : ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1),
        tpC (tpGet f.toTP i * tpGet g.toTP (k - i)) * a ^ k =
      ∑ p ∈ S, tpC (tpGet f.toTP p.1 * tpGet g.toTP p.2) * a ^ (p.1 + p.2) := by
    rw [Finset.sum_sigma' (Finset.range (d + 1)) (fun k => Finset.range (k + 1))
      (fun k i => tpC (tpGet f.toTP i * tpGet g.toTP (k - i)) * a ^ k)]
    refine Finset.sum_bij (fun ⟨k, i⟩ _ => (i, k - i)) ?_ ?_ ?_ ?_
    · rintro ⟨k, i⟩ hki
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨k1, i1⟩ h1 ⟨k2, i2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hsub⟩
      have : k1 = k2 := by omega
      subst this; rfl
    · rintro ⟨i, j⟩ hij
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      refine ⟨⟨i + j, i⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp only [Nat.add_sub_cancel_left]
    · rintro ⟨k, i⟩ hki
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      have hik : i + (k - i) = k := by omega
      rw [hik]
  have hR_S : ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        (if i + j ≤ d then tpC (tpGet f.toTP i * tpGet g.toTP j) * a ^ (i + j) else 0) =
      ∑ p ∈ S, tpC (tpGet f.toTP p.1 * tpGet g.toTP p.2) * a ^ (p.1 + p.2) := by
    rw [← Finset.sum_product']
    exact (Finset.sum_filter (fun p : Nat × Nat => p.1 + p.2 ≤ d) _).symm
  rw [hL_S, hR_S]

lemma tpComp_pow {N : Nat} {hN : 1 ≤ N} {d : Nat} (f : TPRing N hN d) (k : Nat) {a : TPRing N hN d}
    (ha : a.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (⟨tpComp N hN d (f ^ k).toTP a.toTP⟩ : TPRing N hN d) =
      (⟨tpComp N hN d f.toTP a.toTP⟩ : TPRing N hN d) ^ k := by
  induction k with
  | zero => simp [tpComp_one]
  | succ k ih => rw [pow_succ, pow_succ, tpComp_mul _ _ ha, ih]

lemma tpComp_sum {N : Nat} {hN : 1 ≤ N} {d : Nat} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → TPRing N hN d) (a : TPRing N hN d) :
    (⟨tpComp N hN d (∑ i ∈ s, F i).toTP a.toTP⟩ : TPRing N hN d) =
      ∑ i ∈ s, ⟨tpComp N hN d (F i).toTP a.toTP⟩ := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [tpComp_as_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    change tpC (tpGet (tpZero N hN d) k) * a ^ k = 0
    rw [tpGet_zero, tpC_zero, zero_mul]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, tpComp_add, ih]

lemma tpComp_comp {N : Nat} {hN : 1 ≤ N} {d : Nat} (f a b : TPRing N hN d)
    (ha : a.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN)
    (hb : b.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (⟨tpComp N hN d (tpComp N hN d f.toTP a.toTP) b.toTP⟩ : TPRing N hN d) =
      ⟨tpComp N hN d f.toTP (tpComp N hN d a.toTP b.toTP)⟩ := by
  have h1 : (⟨tpComp N hN d f.toTP a.toTP⟩ : TPRing N hN d) =
      ∑ k ∈ Finset.range (d + 1), tpC (tpGet f.toTP k) * a ^ k := tpComp_as_sum f a
  have h2 : (⟨tpComp N hN d f.toTP (tpComp N hN d a.toTP b.toTP)⟩ : TPRing N hN d) =
      ∑ k ∈ Finset.range (d + 1), tpC (tpGet f.toTP k) * (⟨tpComp N hN d a.toTP b.toTP⟩ : TPRing N hN d) ^ k :=
    tpComp_as_sum f ⟨tpComp N hN d a.toTP b.toTP⟩
  rw [show tpComp N hN d f.toTP a.toTP = (⟨tpComp N hN d f.toTP a.toTP⟩ : TPRing N hN d).toTP from rfl]
  rw [h1, tpComp_sum, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tpComp_scale, tpComp_pow a k hb]

lemma tpVar_pow {N : Nat} {hN : 1 ≤ N} {d : Nat} {k : Nat} (hk : k < d + 1) :
    ((⟨tpVar N hN d⟩ : TPRing N hN d) ^ k).toTP =
      fun i => if i.val = k then zlocOne N hN else zlocZero N hN := by
  induction k with
  | zero =>
    funext i
    change tpOne N hN d i = if i.val = 0 then zlocOne N hN else zlocZero N hN
    rfl
  | succ k ih =>
    have hk' : k < d + 1 := Nat.lt_of_succ_lt hk
    have hih := ih hk'
    funext i
    change tpMul N hN d (tpVar N hN d) (tpPow N hN d (tpVar N hN d) k) i =
      if i.val = k + 1 then zlocOne N hN else zlocZero N hN
    rw [tpMul, zlocSum_eq_finset_sum]
    have hcongr : ∑ j ∈ Finset.range (i.val + 1),
          (if hj : j ≤ i.val then
            zlocMul N hN (tpVar N hN d ⟨j, Nat.lt_of_le_of_lt hj i.isLt⟩)
              (tpPow N hN d (tpVar N hN d) k ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
          else zlocZero N hN) =
        ∑ j ∈ Finset.range (i.val + 1),
          if j = 1 ∧ i.val = k + 1 then zlocOne N hN else zlocZero N hN := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [dif_pos hj_le]
      have hpow : tpPow N hN d (tpVar N hN d) k = ((⟨tpVar N hN d⟩ : TPRing N hN d) ^ k).toTP := rfl
      rw [hpow, hih]
      change (if j = 1 then zlocOne N hN else zlocZero N hN) *
          (if i.val - j = k then zlocOne N hN else zlocZero N hN) = _
      by_cases hj1 : j = 1
      · subst hj1
        have hiff : i.val - 1 = k ↔ i.val = k + 1 := by omega
        by_cases hik : i.val = k + 1
        · simp [hik, hiff, show zlocOne N hN = (1 : ZLoc N hN) from rfl]
        · simp [hik, hiff, show zlocZero N hN = (0 : ZLoc N hN) from rfl]
      · simp [hj1, show zlocZero N hN = (0 : ZLoc N hN) from rfl]
    rw [hcongr]
    by_cases hik : i.val = k + 1
    · simp only [hik, ↓reduceIte, and_true, show zlocZero N hN = (0 : ZLoc N hN) from rfl]
      rw [Finset.sum_ite_eq']
      have h1_mem : 1 ∈ Finset.range (i.val + 1) := Finset.mem_range.mpr (by omega)
      simp [h1_mem]
    · simp only [hik, ↓reduceIte, and_false, show zlocZero N hN = (0 : ZLoc N hN) from rfl]
      exact Finset.sum_const_zero

lemma tpComp_self_tpVar {N : Nat} {hN : 1 ≤ N} {d : Nat} (f : TPRing N hN d) :
    (⟨tpComp N hN d f.toTP (tpVar N hN d)⟩ : TPRing N hN d) = f := by
  rw [tpComp_as_sum]
  apply TPRing.ext
  funext i
  have hev : ∀ (s : Finset Nat) (F : Nat → TPRing N hN d),
      (∑ k ∈ s, F k).toTP i = ∑ k ∈ s, (F k).toTP i := by
    intro s F
    induction s using Finset.induction with
    | empty => simp; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : ∀ (p q : TPRing N hN d), (p + q).toTP i = p.toTP i + q.toTP i := fun _ _ => rfl
      rw [hadd, ih]
  rw [hev]
  have hcongr : ∑ k ∈ Finset.range (d + 1), (tpC (tpGet f.toTP k) * (⟨tpVar N hN d⟩ : TPRing N hN d) ^ k).toTP i =
      ∑ k ∈ Finset.range (d + 1), if k = i.val then f.toTP i else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k < d + 1 := Finset.mem_range.mp hk
    rw [tpC_mul]
    change tpGet f.toTP k * ((⟨tpVar N hN d⟩ : TPRing N hN d) ^ k).toTP i = _
    rw [tpVar_pow hkd]
    by_cases hki : k = i.val
    · subst hki; simp [tpGet, i.isLt, show zlocOne N hN = (1 : ZLoc N hN) from rfl]
    · have hik : i.val ≠ k := Ne.symm hki
      simp [hki, hik, show zlocZero N hN = (0 : ZLoc N hN) from rfl, mul_zero]
  rw [hcongr, Finset.sum_ite_eq']
  simp [i.isLt]

lemma tpComp_tpExp {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    (x b : TPRing N hN d) (hb : b.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (⟨tpComp N hN d (tpExp N hN d fi x.toTP) b.toTP⟩ : TPRing N hN d) =
      ⟨tpExp N hN d fi (tpComp N hN d x.toTP b.toTP)⟩ := by
  change (⟨tpComp N hN d (⟨tpExp N hN d fi x.toTP⟩ : TPRing N hN d).toTP b.toTP⟩ : TPRing N hN d) =
    ⟨tpExp N hN d fi (⟨tpComp N hN d x.toTP b.toTP⟩ : TPRing N hN d).toTP⟩
  rw [tpExp_as_sum fi x, tpExp_as_sum fi ⟨tpComp N hN d x.toTP b.toTP⟩, tpComp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tpComp_scale, tpComp_pow x k hb]

lemma tpComp_tpLog {N : Nat} {hN : 1 ≤ N} {d : Nat} (fi : FactInv N hN d)
    (u b : TPRing N hN d) (hb : b.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN) :
    (⟨tpComp N hN d (tpLog N hN d fi u.toTP) b.toTP⟩ : TPRing N hN d) =
      ⟨tpLog N hN d fi (tpComp N hN d u.toTP b.toTP)⟩ := by
  change (⟨tpComp N hN d (⟨tpLog N hN d fi u.toTP⟩ : TPRing N hN d).toTP b.toTP⟩ : TPRing N hN d) =
    ⟨tpLog N hN d fi (⟨tpComp N hN d u.toTP b.toTP⟩ : TPRing N hN d).toTP⟩
  rw [tpLog_as_sum fi u, tpLog_as_sum fi ⟨tpComp N hN d u.toTP b.toTP⟩, tpComp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    rw [tpComp_as_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    change tpC (tpGet (tpZero N hN d) j) * _ = 0
    rw [tpGet_zero, tpC_zero, zero_mul]
  · simp only [hk, ↓reduceIte, tpComp_scale, tpComp_pow u k hb]

lemma tpVar_zero_const {N : Nat} {hN : 1 ≤ N} {d : Nat} :
    (tpVar N hN d) ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
  simp [tpVar]

theorem part3_proof : Part3ProjSpaceChernIso := by
  constructor
  · intro N d hN fi
    let V : TPRing N hN d := ⟨tpVar N hN d⟩
    let A : TPRing N hN d := 1 - ⟨tpExp N hN d fi (-V).toTP⟩
    let B : TPRing N hN d := -⟨tpLog N hN d fi (-V).toTP⟩
    have hV0 : V.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := @tpVar_zero_const N hN d
    have hnegV0 : (-V).toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := tpNeg_zero_const hV0
    have hA0 : A.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
      change tpOne N hN d ⟨0, Nat.zero_lt_succ d⟩ - tpExp N hN d fi (-V).toTP ⟨0, Nat.zero_lt_succ d⟩ = 0
      rw [tpExp_const fi hnegV0]
      simp [tpOne]
    have hB0 : B.toTP ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN := by
      change -(tpLog N hN d fi (-V).toTP ⟨0, Nat.zero_lt_succ d⟩) = 0
      rw [tpLog_const fi hnegV0]
      exact neg_zero
    have hAB : (⟨tpComp N hN d A.toTP B.toTP⟩ : TPRing N hN d) = V := by
      change (⟨tpComp N hN d (1 - (⟨tpExp N hN d fi (-V).toTP⟩ : TPRing N hN d)).toTP B.toTP⟩ : TPRing N hN d) = V
      rw [tpComp_sub, tpComp_one, tpComp_tpExp fi (-V) B hB0]
      have hneg : tpComp N hN d (-V).toTP B.toTP = (-⟨tpComp N hN d V.toTP B.toTP⟩ : TPRing N hN d).toTP :=
        congrArg TPRing.toTP (tpComp_neg V B)
      rw [hneg, tpComp_var hB0]
      have hnegB : -B = ⟨tpLog N hN d fi (-V).toTP⟩ := by simp [B]
      have hexp : (⟨tpExp N hN d fi (-B).toTP⟩ : TPRing N hN d) = 1 + (-V) := by
        rw [hnegB]
        exact TPRing.ext (tpExp_log_eq_one_add fi (-V).toTP hnegV0)
      rw [hexp]
      ring
    have hBA : (⟨tpComp N hN d B.toTP A.toTP⟩ : TPRing N hN d) = V := by
      change (⟨tpComp N hN d (- (⟨tpLog N hN d fi (-V).toTP⟩ : TPRing N hN d)).toTP A.toTP⟩ : TPRing N hN d) = V
      rw [tpComp_neg, tpComp_tpLog fi (-V) A hA0]
      have hneg : tpComp N hN d (-V).toTP A.toTP = (-⟨tpComp N hN d V.toTP A.toTP⟩ : TPRing N hN d).toTP :=
        congrArg TPRing.toTP (tpComp_neg V A)
      rw [hneg, tpComp_var hA0]
      have hnegA : (-A).toTP = tpSub N hN d (tpExp N hN d fi (-V).toTP) (tpOne N hN d) := by
        refine congrArg TPRing.toTP (?_ : -A = (⟨tpExp N hN d fi (-V).toTP⟩ : TPRing N hN d) - 1)
        change -(1 - (⟨tpExp N hN d fi (-V).toTP⟩ : TPRing N hN d)) = ⟨tpExp N hN d fi (-V).toTP⟩ - 1
        ring
      have hlog : (⟨tpLog N hN d fi (-A).toTP⟩ : TPRing N hN d) = -V := by
        rw [hnegA]
        exact TPRing.ext (tpLog_exp_sub_one fi (-V).toTP hnegV0)
      rw [hlog, neg_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g
      exact congrArg TPRing.toTP (tpComp_add ⟨f⟩ ⟨g⟩ A)
    · intro f g
      exact congrArg TPRing.toTP (tpComp_mul ⟨f⟩ ⟨g⟩ hA0)
    · intro f
      change tpComp N hN d (tpComp N hN d f A.toTP) B.toTP = f
      refine congrArg TPRing.toTP (?_ : (⟨tpComp N hN d (tpComp N hN d f A.toTP) B.toTP⟩ : TPRing N hN d) = ⟨f⟩)
      change (⟨tpComp N hN d (tpComp N hN d (⟨f⟩ : TPRing N hN d).toTP A.toTP) B.toTP⟩ : TPRing N hN d) = ⟨f⟩
      rw [tpComp_comp ⟨f⟩ A B hA0 hB0, show tpComp N hN d A.toTP B.toTP = V.toTP from congrArg TPRing.toTP hAB,
        tpComp_self_tpVar ⟨f⟩]
    · intro g
      change tpComp N hN d (tpComp N hN d g B.toTP) A.toTP = g
      refine congrArg TPRing.toTP (?_ : (⟨tpComp N hN d (tpComp N hN d g B.toTP) A.toTP⟩ : TPRing N hN d) = ⟨g⟩)
      change (⟨tpComp N hN d (tpComp N hN d (⟨g⟩ : TPRing N hN d).toTP B.toTP) A.toTP⟩ : TPRing N hN d) = ⟨g⟩
      rw [tpComp_comp ⟨g⟩ B A hB0 hA0, show tpComp N hN d B.toTP A.toTP = V.toTP from congrArg TPRing.toTP hBA,
        tpComp_self_tpVar ⟨g⟩]
  · intro N d p hN hp _ hndvd u hu
    have h1 : 1 ≤ p := le_trans (by decide) hp.1
    obtain ⟨k, hk⟩ := (zloc_unit_iff_dvd_pow N p hN h1).mp ⟨u, hu⟩
    exact hndvd (dvd_of_dvd_pow hp hk)

end Part3

section Part4

lemma cycSum_xMinusOne (m : Nat) (hm : 2 ≤ m) (k : Nat) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    cycSum (fun j => if hj : j < m then cycXMinusOne m ⟨j, hj⟩ else 0) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simp [cycSum, cycXMinusOne, show 0 < m by omega, show 1 < m by omega]
    · have hk2' : 2 ≤ k := by omega
      rw [cycSum, ih hk2' (Nat.le_of_succ_le hkm)]
      by_cases hkm' : k < m
      · simp [cycXMinusOne, hkm', show k ≠ 1 by omega, show k ≠ 0 by omega]
      · simp [hkm']

theorem part4_proof : Part4ClassifyingStackObstruction := by
  intro m hm
  have hm1 : 1 ≤ m := Nat.le_trans (by decide) hm
  have hxm0 : cycXMinusOne m ≠ cycZero m := by
    intro h
    have h0 := congrFun h ⟨0, hm1⟩
    simp [cycXMinusOne, cycZero] at h0
  have hnm0 : cycNorm m ≠ cycZero m := by
    intro h
    have h0 := congrFun h ⟨0, hm1⟩
    simp [cycNorm, cycZero] at h0
  have hmul : cycMul m hm1 (cycXMinusOne m) (cycNorm m) = cycZero m := by
    funext i
    unfold cycMul cycZero
    have hcongr : (fun j => if hj : j < m then cycXMinusOne m ⟨j, hj⟩ * cycNorm m ⟨(i.val + m - j) % m, Nat.mod_lt _ hm1⟩ else 0) =
        (fun j => if hj : j < m then cycXMinusOne m ⟨j, hj⟩ else 0) := by
      funext j
      by_cases hj : j < m
      · simp [hj, cycNorm]
      · simp [hj]
    rw [hcongr]
    exact cycSum_xMinusOne m hm m hm (le_refl m)
  refine ⟨hxm0, hnm0, hmul, ?_⟩
  intro D zeroD mulD hdom φ hφ0 hφmul hinj
  have hprod : mulD (φ (cycXMinusOne m)) (φ (cycNorm m)) = zeroD := by
    rw [← hφmul, hmul, hφ0]
  rcases hdom _ _ hprod with h1 | h2
  · exact hxm0 (hinj _ _ (h1.trans hφ0.symm))
  · exact hnm0 (hinj _ _ (h2.trans hφ0.symm))

end Part4

end OMA.P_mo_352043

theorem OMA.solution : type_of% @OMA.S_mo_352043.main := by
  exact ⟨OMA.P_mo_352043.part1_proof, OMA.P_mo_352043.part2_proof,
    OMA.P_mo_352043.part3_proof, OMA.P_mo_352043.part4_proof⟩
