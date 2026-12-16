import OMAStatements.S_mo_272663
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic

open OMA.S_mo_272663

namespace OMA.P_mo_272663

abbrev asRing {R : Type} (r : CRingInv6 R) : CommRing R :=
  letI : Add R := ⟨r.add⟩
  letI : Mul R := ⟨r.mul⟩
  letI : Neg R := ⟨r.neg⟩
  letI : Zero R := ⟨r.zero⟩
  letI : One R := ⟨r.one⟩
  CommRing.ofMinimalAxioms r.add_assoc r.zero_add r.neg_add r.mul_assoc
    r.mul_comm r.one_mul r.left_distrib

theorem add_eq {R : Type} (r : CRingInv6 R) (a b : R) :
    r.add a b = (letI := asRing r; a + b) := rfl

theorem mul_eq {R : Type} (r : CRingInv6 R) (a b : R) :
    r.mul a b = (letI := asRing r; a * b) := rfl

theorem neg_eq {R : Type} (r : CRingInv6 R) (a : R) :
    r.neg a = (letI := asRing r; -a) := rfl

theorem zero_eq {R : Type} (r : CRingInv6 R) :
    r.zero = (letI := asRing r; (0 : R)) := rfl

theorem one_eq {R : Type} (r : CRingInv6 R) :
    r.one = (letI := asRing r; (1 : R)) := rfl

theorem nat_eq {R : Type} (r : CRingInv6 R) (n : Nat) :
    natR r n = (letI := asRing r; (n : R)) := by
  letI := asRing r
  induction n with
  | zero => rfl
  | succ n ih => rw [natR, add_eq, ih, one_eq, Nat.cast_succ]

theorem int_eq {R : Type} (r : CRingInv6 R) (n : Int) :
    intR r n = (letI := asRing r; (n : R)) := by
  letI := asRing r
  cases n with
  | ofNat n =>
    change natR r n = ((n : ℤ) : R)
    rw [Int.cast_natCast]
    exact nat_eq r n
  | negSucc n => simp only [intR, neg_eq, nat_eq, Int.cast_negSucc, Nat.cast_succ]

theorem half {R : Type} (r : CRingInv6 R) :
    letI := asRing r
    (2 : R) * r.inv2 = 1 := by
  letI := asRing r
  have h : ((1 : R) + 1) * r.inv2 = 1 := r.two_mul_inv2
  linear_combination h

theorem third {R : Type} (r : CRingInv6 R) :
    letI := asRing r
    (3 : R) * r.inv3 = 1 := by
  letI := asRing r
  have h : ((1 : R) + 1 + 1) * r.inv3 = 1 := r.three_mul_inv3
  linear_combination h

end OMA.P_mo_272663

open OMA.P_mo_272663

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_272663.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R r w b
    letI := asRing r
    have h := half r
    cases w
    cases b
    simp only [hodgeStar2, projSD, projASD, form2Add, form2Neg, form2Smul,
      piASD, iotaASD, subR, Form2.mk.injEq, Vec3.mk.injEq,
      add_eq, mul_eq, neg_eq, zero_eq, one_eq]
    repeat' apply And.intro
    all_goals first | (ring; done) | grind
  · intro R r xi j hj
    letI := asRing r
    have h := half r
    simp only [form1Dot, add_eq, mul_eq, one_eq] at hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f
      simp only [sym1, sym0, form1Smul, piASD, wedge11, subR, Vec3.mk.injEq,
        add_eq, mul_eq, neg_eq, zero_eq]
      repeat' apply And.intro
      all_goals ring
    · intro f
      simp only [symHomotopy1, sym0, form1Dot, form1Smul, add_eq, mul_eq]
      linear_combination f * hj
    · intro a
      cases a
      simp only [sym0, sym1, symHomotopy1, symHomotopy2, form1Add, form1Dot,
        form1Smul, interior12, iotaASD, piASD, wedge11, subR, Form1.mk.injEq,
        add_eq, mul_eq, neg_eq, one_eq]
      repeat' apply And.intro
      all_goals grind
    · intro b
      cases b
      simp only [sym1, symHomotopy2, form1Smul, interior12, iotaASD, piASD,
        wedge11, subR, Vec3.mk.injEq, add_eq, mul_eq, neg_eq, one_eq]
      repeat' apply And.intro
      all_goals grind
  · intro R r
    letI := asRing r
    refine ⟨fun G s => by rw [G.dA_sq, G.Pminus_adF], ?_, ?_⟩
    · intro w
      constructor
      · intro hw
        have h0 := congrArg Vec3.v2 (hw ⟨r.zero, r.one, r.zero⟩)
        have h1 := congrArg Vec3.v0 (hw ⟨r.zero, r.zero, r.one⟩)
        have h2 := congrArg Vec3.v1 (hw ⟨r.one, r.zero, r.zero⟩)
        cases w
        simp only [su2Bracket, subR, add_eq, mul_eq, neg_eq, zero_eq, one_eq] at h0 h1 h2
        simp only [mul_one, mul_zero, neg_zero, add_zero] at h0 h1 h2
        simp only [Vec3.mk.injEq, zero_eq]
        exact ⟨h0, h1, h2⟩
      · rintro rfl s
        simp only [su2Bracket, subR, add_eq, mul_eq, neg_eq, zero_eq, zero_mul, neg_zero,
          add_zero]
    · intro G t a
      simp only [G.perturbedCurv_eq, G.Pminus_add, G.Pminus_smul]
  · intro R r b4
    letI := asRing r
    have h := half r
    have ht := third r
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [chSelfDualSymbol, p2ExpLin, p2Sub, p2Neg, p2Add, p2Mul, p2Const,
        add_eq, mul_eq, neg_eq, zero_eq, one_eq, Poly2Deg4.mk.injEq,
        zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_zero]
      repeat' apply And.intro
      all_goals first | (ring; done) | grind
    · simp only [chSelfDualSymbol, tdComplexTangent, p2ExpLin, p2ToddLin, p2Sub, p2Neg,
        p2Add, p2Mul, p2Const, p2Euler, p2Pontryagin1, add_eq, mul_eq, neg_eq, zero_eq,
        one_eq, Poly2Deg4.mk.injEq, zero_mul, mul_zero, one_mul, mul_one, zero_add,
        add_zero, neg_zero]
      repeat' apply And.intro
      all_goals first | (ring; done) | grind
    · intro c2
      simp only [chSU2Adjoint, chSU2Fund, cohomMul, subR, nat_eq, add_eq, mul_eq,
        neg_eq, one_eq, CohomEven4.mk.injEq, Nat.cast_ofNat]
      constructor <;> ring
    · intro b1 b2p b2m k
      simp only [chSU2Adjoint, chSU2Fund, cohomMul, ahsUntwistedClass, subR, nat_eq,
        int_eq, add_eq, mul_eq, neg_eq, one_eq, Nat.cast_ofNat, Int.cast_add, Int.cast_sub,
        Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      grind
