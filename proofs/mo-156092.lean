import OMAStatements.S_mo_156092
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_156092

namespace OMA.P_mo_156092

instance instAdd (R : OMA.S_mo_156092.CommRing) : Add R.Carrier := ⟨R.add⟩
instance instMul (R : OMA.S_mo_156092.CommRing) : Mul R.Carrier := ⟨R.mul⟩
instance instNeg (R : OMA.S_mo_156092.CommRing) : Neg R.Carrier := ⟨R.neg⟩
instance instZero (R : OMA.S_mo_156092.CommRing) : Zero R.Carrier := ⟨R.zero⟩
instance instOne (R : OMA.S_mo_156092.CommRing) : One R.Carrier := ⟨R.one⟩

instance instCR (R : OMA.S_mo_156092.CommRing) : _root_.CommRing R.Carrier :=
  _root_.CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => by
      show R.add (R.neg a) a = R.zero
      rw [R.add_comm]; exact R.add_neg_cancel a)
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

theorem add_eq (R : OMA.S_mo_156092.CommRing) (x y : R.Carrier) : R.add x y = x + y := rfl
theorem mul_eq (R : OMA.S_mo_156092.CommRing) (x y : R.Carrier) : R.mul x y = x * y := rfl
theorem neg_eq (R : OMA.S_mo_156092.CommRing) (x : R.Carrier) : R.neg x = -x := rfl
theorem zero_eq (R : OMA.S_mo_156092.CommRing) : R.zero = 0 := rfl
theorem one_eq (R : OMA.S_mo_156092.CommRing) : R.one = 1 := rfl

end OMA.P_mo_156092

open OMA.P_mo_156092

theorem OMA.solution : type_of% @OMA.S_mo_156092.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    have hmul : ∀ x y, InSOS R x → InSOS R y → InSOS R (R.mul x y) := by
      intro x y hx hy
      induction hx with
      | zero =>
        have e : R.mul R.zero y = R.zero := by
          simp only [mul_eq, zero_eq]; ring
        rw [e]; exact InSOS.zero
      | sq a =>
        induction hy with
        | zero =>
          have e : R.mul (R.mul a a) R.zero = R.zero := by
            simp only [mul_eq, zero_eq]; ring
          rw [e]; exact InSOS.zero
        | sq b =>
          have e : R.mul (R.mul a a) (R.mul b b) = R.mul (R.mul a b) (R.mul a b) := by
            simp only [mul_eq]; ring
          rw [e]; exact InSOS.sq _
        | add y1 y2 _ _ i1 i2 =>
          have e : R.mul (R.mul a a) (R.add y1 y2)
              = R.add (R.mul (R.mul a a) y1) (R.mul (R.mul a a) y2) := by
            simp only [mul_eq, add_eq]; ring
          rw [e]; exact InSOS.add _ _ i1 i2
      | add x1 x2 _ _ i1 i2 =>
        have e : R.mul (R.add x1 x2) y = R.add (R.mul x1 y) (R.mul x2 y) := by
          simp only [mul_eq, add_eq]; ring
        rw [e]; exact InSOS.add _ _ i1 i2
    have hone : InSOS R R.one := by
      have h := InSOS.sq (R := R) R.one
      rwa [R.one_mul] at h
    refine ⟨⟨InSOS.zero, hone, fun x y => InSOS.add x y, hmul, InSOS.sq⟩, ?_⟩
    intro T hT x hx
    obtain ⟨t0, _, ta, _, ts⟩ := hT
    induction hx with
    | zero => exact t0
    | sq x => exact ts x
    | add x y _ _ i1 i2 => exact ta _ _ i1 i2
  · rintro R ⟨h, hh⟩
    have hds : ∀ x : R.Carrier, ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v)) := by
      intro x
      refine ⟨R.mul (R.add x R.one) h, R.mul (R.add x (R.neg R.one)) h, ?_⟩
      simp only [add_eq, mul_eq, neg_eq, one_eq] at hh ⊢
      linear_combination (-x * (2 * h + 1)) * hh
    refine ⟨hds, fun T hT => ?_⟩
    obtain ⟨t0, t1, ta, tm, ts⟩ := hT
    simp only [Support, add_eq, mul_eq, neg_eq, zero_eq, one_eq] at *
    refine ⟨⟨t0, by rw [neg_zero]; exact t0⟩, ?_, ?_, ?_, ?_⟩
    · rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
      exact ⟨ta _ _ a1 b1, by rw [neg_add]; exact ta _ _ a2 b2⟩
    · rintro a ⟨a1, a2⟩
      exact ⟨a2, by rw [neg_neg]; exact a1⟩
    · rintro x a ⟨p, q⟩
      obtain ⟨u, v, rfl⟩ := hds x
      constructor
      · rw [show (u * u + -(v * v)) * a = u * u * a + v * v * (-a) by ring]
        exact ta _ _ (tm _ _ (ts u) p) (tm _ _ (ts v) q)
      · rw [show -((u * u + -(v * v)) * a) = u * u * (-a) + v * v * a by ring]
        exact ta _ _ (tm _ _ (ts u) q) (tm _ _ (ts v) p)
    · intro hn x
      obtain ⟨u, v, rfl⟩ := hds x
      rw [show u * u + -(v * v) = u * u + v * v * (-1) by ring]
      exact ta _ _ (ts u) (tm _ _ (ts v) hn)
  · rintro R P ⟨⟨t0, t1, ta, tm, ts⟩, hn1, hpr⟩
    simp only [Support, add_eq, mul_eq, neg_eq, zero_eq, one_eq] at *
    have tot : ∀ a, P a ∨ P (-a) := fun a => hpr a a (ts a)
    refine ⟨tot, fun h => hn1 h.2, ?_⟩
    rintro a b ⟨p, q⟩
    rcases tot a with ha | ha <;> rcases tot b with hb | hb
    · rcases hpr (-a) b (by rw [show -a * b = -(a * b) by ring]; exact q) with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨hb, h⟩
    · rcases hpr (-a) (-b) (by rw [show -a * -b = a * b by ring]; exact p) with h | h
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨by rwa [neg_neg] at h, hb⟩
    · rcases hpr a b p with h | h
      · exact Or.inl ⟨h, ha⟩
      · exact Or.inr ⟨hb, h⟩
    · rcases hpr a (-b) (by rw [show a * -b = -(a * b) by ring]; exact q) with h | h
      · exact Or.inl ⟨h, ha⟩
      · exact Or.inr ⟨by rwa [neg_neg] at h, hb⟩
  · intro A B φ
    have pre : ∀ T : B.Carrier → Prop, IsPreordering B T →
        IsPreordering A (fun a => T (φ.toFun a)) := by
      intro T hT
      obtain ⟨t0, t1, ta, tm, ts⟩ := hT
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show T (φ.toFun A.zero)
        rw [φ.map_zero]; exact t0
      · show T (φ.toFun A.one)
        rw [φ.map_one]; exact t1
      · intro x y hx hy
        show T (φ.toFun (A.add x y))
        rw [φ.map_add]; exact ta _ _ hx hy
      · intro x y hx hy
        show T (φ.toFun (A.mul x y))
        rw [φ.map_mul]; exact tm _ _ hx hy
      · intro x
        show T (φ.toFun (A.mul x x))
        rw [φ.map_mul]; exact ts _
    refine ⟨?_, pre, ?_⟩
    · intro a ha
      induction ha with
      | zero => rw [φ.map_zero]; exact InSOS.zero
      | sq x => rw [φ.map_mul]; exact InSOS.sq _
      | add x y _ _ i1 i2 => rw [φ.map_add]; exact InSOS.add _ _ i1 i2
    · rintro P ⟨hp, hn, hr⟩
      refine ⟨pre P hp, ?_, ?_⟩
      · show ¬ P (φ.toFun (A.neg A.one))
        rw [φ.map_neg, φ.map_one]; exact hn
      · intro a b h
        change P (φ.toFun (A.mul a b)) at h
        rw [φ.map_mul] at h
        show P (φ.toFun a) ∨ P (φ.toFun (A.neg b))
        rw [φ.map_neg]; exact hr _ _ h
