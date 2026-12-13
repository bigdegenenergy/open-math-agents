import OMAStatements.S_mo_331332
import Mathlib.Tactic.Abel

open OMA.S_mo_331332

theorem OMA.solution : type_of% @OMA.S_mo_331332.main := by
  intro R _ p hp hcomm
  let e : R := 1 - p
  have hep : e * p = 0 := by simp [e, sub_mul, hp]
  have he : e * e = e := by
    change e * (1 - p) = e
    rw [mul_sub, mul_one, hep, sub_zero]
  have hc (r : R) : e * r = r * e := by
    simp [e, sub_mul, mul_sub, hcomm r]
  refine ⟨he, hc, ?_⟩
  letI : Ring (Corner R e) := cornerRing e he hc
  change Nonempty ((idealCon p hcomm).Quotient ≃+* Corner R e)
  let con := idealCon p hcomm
  let project (x : R) : Corner R e := ⟨e * x, by rw [← mul_assoc, he]⟩
  let lift : con.Quotient → Corner R e := Quotient.lift project (by
    intro x y hxy
    change ∃ r : R, x - y = p * r at hxy
    obtain ⟨r, hr⟩ := hxy
    apply Subtype.ext
    change e * x = e * y
    apply sub_eq_zero.mp
    rw [← mul_sub, hr, ← mul_assoc, hep, zero_mul])
  refine ⟨{
    toFun := lift
    invFun := fun x => (x.val : con.Quotient)
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_
    map_add' := ?_ }⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro x
    change ((e * x : R) : con.Quotient) = (x : con.Quotient)
    apply con.eq.mpr
    change ∃ r : R, e * x - x = p * r
    refine ⟨-x, ?_⟩
    simp only [e, sub_mul, one_mul, mul_neg]
    abel
  · intro x
    exact Subtype.ext x.property
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y
    apply Subtype.ext
    change e * (x * y) = (e * x) * (e * y)
    calc
      e * (x * y) = e * (e * (x * y)) := by rw [← mul_assoc e e, he]
      _ = e * ((e * x) * y) := by rw [mul_assoc e x y]
      _ = e * ((x * e) * y) := by rw [hc x]
      _ = (e * x) * (e * y) := by rw [mul_assoc x e y, mul_assoc e x (e * y)]
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y
    apply Subtype.ext
    change e * (x + y) = e * x + e * y
    exact mul_add e x y
