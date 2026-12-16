import OMAStatements.S_mo_379064

open OMA.S_mo_379064

namespace OMA.P_mo_379064

private noncomputable def cup (q : ℂ) : Bend
  | (false, true) => -q ^ 2
  | (true, false) => 1
  | _ => 0

private noncomputable def cap (q : ℂ) : Bend
  | (false, true) => 1
  | (true, false) => q ^ 2
  | _ => 0

private noncomputable def crossing (q a b : ℂ) : Crossing :=
  a • (1 : Crossing) + b • cupCap (cup q) (cap q)

private theorem reducePow (q : ℂ) (hq : q ^ 4 = -1) (n : ℕ) :
    q ^ (n + 4) = -(q ^ n) := by
  rw [pow_add, hq, mul_neg_one]

private theorem bends (q : ℂ) (hq : q ^ 4 = -1) :
    snakeLeft (cup q) (cap q) = 1 ∧
    snakeRight (cup q) (cap q) = 1 ∧ loop (cup q) (cap q) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    cases a <;> cases b <;>
      simp [snakeLeft, cup, cap]; ring_nf; simp [hq]
  · ext a b
    cases a <;> cases b <;>
      simp [snakeRight, cup, cap]; ring_nf; simp [hq]
  · simp [loop, cup, cap, Fintype.sum_prod_type]

private theorem slide (q a b : ℂ) (hq : q ^ 4 = -1) :
    capLeft (cap q) (crossing q a b) = capRight (cap q) (crossing q b a) := by
  ext d v
  rcases v with ⟨v₁, v₂, v₃⟩
  cases d <;> cases v₁ <;> cases v₂ <;> cases v₃ <;>
    simp [capLeft, capRight, crossing, cupCap, cup, cap, Matrix.one_apply] <;>
    (try ring_nf) <;>
    simp (config := { failIfUnchanged := false }) [hq,
      show q ^ 6 = -q ^ 2 from reducePow q hq 2] <;> ring

private theorem curls (q a b : ℂ) (hq : q ^ 4 = -1) :
    curlLeft (cup q) (cap q) (crossing q a b) = b • (1 : Matrix Bool Bool ℂ) ∧
    curlRight (cup q) (cap q) (crossing q a b) = b • (1 : Matrix Bool Bool ℂ) := by
  constructor
  · ext i j
    cases i <;> cases j <;>
      simp [curlLeft, crossing, cupCap, cup, cap, Matrix.one_apply] <;>
      ring_nf <;> simp [hq]
  · ext i j
    cases i <;> cases j <;>
      simp [curlRight, crossing, cupCap, cup, cap, Matrix.one_apply] <;>
      ring_nf <;> simp [hq]

private theorem inverseCrossing (q a b : ℂ) (hq : q ^ 4 = -1)
    (hab : a * b = 1) (hsum : a ^ 2 + b ^ 2 = 0) :
    crossing q a b * crossing q b a = 1 := by
  ext u v
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
    simp [Matrix.mul_apply, crossing, cupCap, cup, cap, Matrix.one_apply,
      Fintype.sum_prod_type] <;>
    (try ring_nf) <;> (try simp [hq, hab]) <;>
    first
    | exact hsum
    | linear_combination hsum
    | linear_combination q ^ 2 * hsum
    | linear_combination hab - q ^ 2 * hsum

set_option maxHeartbeats 4000000 in
private theorem braid (q : ℂ) (hq : q ^ 4 = -1) :
    onLeft (crossing q q (-q ^ 3)) * onRight (crossing q q (-q ^ 3)) *
        onLeft (crossing q q (-q ^ 3)) =
      onRight (crossing q q (-q ^ 3)) * onLeft (crossing q q (-q ^ 3)) *
        onRight (crossing q q (-q ^ 3)) := by
  ext u v
  rcases u with ⟨u₁, u₂, u₃⟩
  rcases v with ⟨v₁, v₂, v₃⟩
  cases u₁ <;> cases u₂ <;> cases u₃ <;> cases v₁ <;> cases v₂ <;> cases v₃ <;>
    simp [Matrix.mul_apply, onLeft, onRight, crossing, cupCap, cup, cap,
      Matrix.one_apply, Fintype.sum_prod_type] <;>
    try ring_nf <;>
    simp (config := { failIfUnchanged := false })
      [show q ^ 5 = -q ^ 1 from reducePow q hq 1,
       show q ^ 7 = -q ^ 3 from reducePow q hq 3,
       show q ^ 9 = -q ^ 5 from reducePow q hq 5,
       show q ^ 11 = -q ^ 7 from reducePow q hq 7,
       show q ^ 13 = -q ^ 9 from reducePow q hq 9,
       show q ^ 15 = -q ^ 11 from reducePow q hq 11,
       show q ^ 17 = -q ^ 13 from reducePow q hq 13] <;> ring

private theorem skein (q a b : ℂ) :
    crossing q a b + crossing q b a = (a + b) • (1 + cupCap (cup q) (cap q)) := by
  ext u v
  simp [crossing]
  ring

end OMA.P_mo_379064

open OMA.P_mo_379064 in
theorem OMA.solution : type_of% @OMA.S_mo_379064.main := by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by decide)
  let t : ℂ := -q ^ 3
  have hqt : q * t = 1 := by
    dsimp [t]
    linear_combination -hq
  have htt : t * q = 1 := by simpa [mul_comm] using hqt
  have hq0 : q ≠ 0 := left_ne_zero_of_mul_eq_one hqt
  have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one htt
  have htinv : t⁻¹ = q := by
    apply inv_eq_of_mul_eq_one_right
    exact htt
  have hsum : q ^ 2 + t ^ 2 = 0 := by
    dsimp [t]
    linear_combination q ^ 2 * hq
  have hz : q + t ≠ 0 := by
    intro hz
    have hqq : q ^ 2 = -1 := by linear_combination q * hz - hqt
    have hbad : (-1 : ℂ) = 1 := by
      calc
        (-1 : ℂ) = q ^ 4 := hq.symm
        _ = (q ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hqq]; norm_num
    norm_num at hbad
  obtain ⟨hleft, hright, hloop⟩ := bends q hq
  obtain ⟨hcurlL, hcurlR⟩ := curls q q t hq
  obtain ⟨hcurlLi, hcurlRi⟩ := curls q t q hq
  refine ⟨q + t, t, 0, cup q, cap q, crossing q q t, crossing q t q,
    hz, ht0, ?_, hleft, hright, slide q q t hq, slide q t q hq,
    hcurlL, hcurlR, ?_, ?_, inverseCrossing q q t hq hqt hsum,
    inverseCrossing q t q hq htt (by simpa [add_comm] using hsum),
    braid q hq, skein q q t, hloop, ?_⟩
  · rw [htinv, add_comm t q, div_self hz, sub_self]
  · simpa [htinv] using hcurlLi
  · simpa [htinv] using hcurlRi
  · intro c heq
    have h := congrFun (congrFun heq (true, false)) (false, true)
    exact ht0 (by simpa [crossing, cupCap, cup, cap, Matrix.one_apply] using h)
