import OMAStatements.S_mo_168078
import Mathlib

open OMA.S_mo_168078

namespace OMA.P_mo_168078

theorem addZero (M : ZModData) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem shuffle (A : ShiftedAlg) (M : ZModData)
    (f : A.Carrier → A.Carrier → A.Carrier → M.Carrier)
    (p q r : Nat) (a b c : A.Carrier) :
    sh21Eval (A := A) (M := M) f q r p b c a =
      M.smul (koszulSign p (q + r)) (sh12Eval (A := A) (M := M) f p q r a b c) := by
  letI : Std.Associative M.add := ⟨M.add_assoc⟩
  letI : Std.Commutative M.add := ⟨M.add_comm⟩
  have h1 : koszulSign (q + r) p = koszulSign p (q + r) := by
    simp [koszulSign, and_comm]
  have h2 : koszulSign p (q + r) * koszulSign p q = koszulSign r p := by
    simp only [koszulSign]
    split <;> split <;> split <;> (first | rfl | omega)
  have h3 : koszulSign p (q + r) * koszulSign p (q + r) = 1 := by
    unfold koszulSign
    split <;> rfl
  simp only [sh12Eval, sh21Eval, M.smul_add, ← M.mul_smul, h1, h2, h3, M.one_smul]
  ac_rfl

theorem defect {A : ShiftedAlg} (hA : IsCInftyAlg2 A) (M : AInftyMod3 A)
    {r p q : Nat} {x : M.Carrier} {a b : A.Carrier}
    (hx : M.IsHomog r x) (ha : A.IsHomog p a) (hb : A.IsHomog q b) :
    M.add (M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)))
      (M.add (M.b1 (sh11Mod M p q x a b)) (sh11Mod M p q (M.b1 x) a b)) = M.zero := by
  letI : Std.Associative M.add := ⟨M.add_assoc⟩
  letI : Std.Commutative M.add := ⟨M.add_comm⟩
  let s := koszulSign p q
  let t := koszulSign r 1
  have hc := congrArg (fun z => M.smul t (M.b2 x z)) (hA ha hb)
  change M.smul t (M.b2 x (A.add (A.b2 a b) (A.smul s (A.b2 b a)))) = _ at hc
  simp only [M.b2_add_right, M.b2_smul_right, M.smul_add, M.b2_zero_right, M.smul_zero] at hc
  have hs := M.stasheff3 hx a b
  have hr := M.stasheff3 hx b a
  change M.add _ (M.add _ (M.smul t _)) = _ at hs hr
  have hsum := congrArg₂ M.add hs (congrArg (M.smul s) hr)
  simp only [M.smul_zero, M.zero_add] at hsum
  refine Eq.trans ?_ hsum
  calc
    _ = M.add _ M.zero := (addZero M.toGradedZMod.toZModData _).symm
    _ = _ := by
      rw [← hc]
      have hcomm (y : M.Carrier) : M.smul t (M.smul s y) = M.smul s (M.smul t y) := by
        rw [← M.mul_smul, ← M.mul_smul, Int.mul_comm]
      simp only [sh11Mod, M.b1_add, M.b1_smul, M.smul_add, hcomm]
      dsimp only [s]
      ac_rfl

def extAdd (a b : Ext2Carrier) : Ext2Carrier :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def extScale (k : Int) (a : Ext2Carrier) : Ext2Carrier :=
  (k * a.1, k * a.2.1, k * a.2.2.1, k * a.2.2.2)

def extAlg : ShiftedAlg where
  Carrier := Ext2Carrier
  zero := (0, 0, 0, 0)
  add := extAdd
  neg := extScale (-1)
  smul := extScale
  IsHomog := ext2IsHomog
  b2 := ext2BarMul
  add_assoc := by intros; simp [extAdd, add_assoc]
  zero_add := by rintro ⟨a, b, c, d⟩; simp [extAdd]
  add_comm := by intros; simp [extAdd, add_comm]
  add_neg := by intros; simp [extAdd, extScale]
  one_smul := by rintro ⟨a, b, c, d⟩; simp [extScale]
  neg_one_smul := by intros; rfl
  smul_zero := by intros; simp [extScale]
  smul_add := by intros; simp [extAdd, extScale, mul_add]
  mul_smul := by intros; simp [extScale, mul_assoc]
  b2_add_left := by
    intros; simp [extAdd, ext2BarMul] <;> (repeat' apply And.intro) <;> first | trivial | ring
  b2_add_right := by
    intros; simp [extAdd, ext2BarMul] <;> (repeat' apply And.intro) <;> first | trivial | ring
  b2_smul_left := by
    intros; simp [extScale, ext2BarMul] <;> (repeat' apply And.intro) <;> first | trivial | ring
  b2_smul_right := by
    intros; simp [extScale, ext2BarMul] <;> (repeat' apply And.intro) <;> first | trivial | ring

theorem extShuffle : IsCInftyAlg2 extAlg := by
  rintro p q ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb
  change ext2IsHomog p (a0, a1, a2, a3) at ha
  change ext2IsHomog q (b0, b1, b2, b3) at hb
  rcases p with _ | _ | _ | _ | p <;> rcases q with _ | _ | _ | _ | q <;>
    simp_all [extAlg, ext2IsHomog, extAdd, extScale, ext2BarMul, koszulSign] <;>
    (repeat' apply And.intro) <;> ring

def intMod (f : Ext2Carrier → Int) : AInftyMod3 extAlg where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  IsHomog := fun _ _ => True
  b1 := fun _ => 0
  b2 := fun _ _ => 0
  b3 := fun x a b => x * f a * f b
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  one_smul := one_mul
  neg_one_smul := neg_one_mul
  smul_zero := mul_zero
  smul_add := mul_add
  mul_smul := mul_assoc
  b1_add := by intros; simp
  b1_smul := by intros; simp
  b2_add_right := by intros; simp
  b2_smul_right := by intros; simp
  b2_zero_right := by intros; rfl
  stasheff1 := by intros; rfl
  stasheff2 := by intros; rfl
  stasheff3 := by intros; simp

theorem goodMod : IsCInftyMod3 (intMod Prod.fst) := by
  rintro p q ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb x
  change Int at x
  change ext2IsHomog p (a0, a1, a2, a3) at ha
  change ext2IsHomog q (b0, b1, b2, b3) at hb
  rcases p with _ | _ | _ | _ | p <;> rcases q with _ | _ | _ | _ | q <;>
    simp_all [ext2IsHomog, sh11Mod, intMod, koszulSign] <;> ring

end OMA.P_mo_168078

open OMA.P_mo_168078

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_168078.main := by
  refine ⟨shuffle, ?_, ?_⟩
  · intro A hA M
    refine ⟨defect hA M, ?_, ?_⟩
    · intro h r p q x a b hx ha hb
      have hb1 : M.b1 M.zero = M.zero := by
        have hz := M.b1_add M.zero M.zero
        rw [M.zero_add] at hz
        have hcancel := congrArg (fun y => M.add y (M.neg (M.b1 M.zero))) hz
        simpa only [M.add_assoc, M.add_neg, addZero] using hcancel.symm
      simpa only [h ha hb x, h ha hb (M.b1 x), hb1, M.zero_add, addZero]
        using defect hA M hx ha hb
    · intro h p q a b ha hb x
      simp only [sh11Mod, h, M.smul_zero, M.zero_add]
  · refine ⟨extAlg, rfl, ?_, ?_, extShuffle, ?_, ?_⟩
    · intros; rfl
    · intros; rfl
    · refine ⟨intMod Prod.fst, goodMod, (1 : Int), (1, 0, 0, 0), (1, 0, 0, 0), ?_⟩
      change (1 : Int) ≠ 0
      decide
    · refine ⟨intMod (fun a => a.2.1), ?_⟩
      intro h
      have hbad := @h 2 2 (0, 1, 0, 0) (0, 1, 0, 0) (by exact ⟨rfl, rfl⟩) (by exact ⟨rfl, rfl⟩) (1 : Int)
      exact (by decide : (2 : Int) ≠ 0) hbad
