import OMAReductions.R_mo_510780_R1

open scoped BigOperators
open OMA.S_mo_510780 (sumFour additiveCharacter)

private theorem character_eq_std {c : ℕ} [NeZero c] (a : ZMod c) :
    additiveCharacter c a = ZMod.stdAddChar a := by
  calc
    additiveCharacter c a = ZMod.stdAddChar ((a.val : ℤ) : ZMod c) := by
      rw [ZMod.stdAddChar_coe]
      simp [additiveCharacter]
    _ = ZMod.stdAddChar a := by simp

-- Credit: @bigdegenenergy for the half-modulus shift.
theorem OMA.solution : OMA.R_mo_510780_R1.H1 := by
  classical
  intro n c hc hn hd
  obtain ⟨k, hk⟩ := hd
  let t : ZMod c := ((2 * k : ℕ) : ZMod c)
  have ht : t + t = 0 := by
    dsimp [t]
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact ⟨1, by omega⟩
  have ht_mul (a : ℕ) : t * (a + a : ℕ) = 0 := by
    rw [Nat.cast_add, mul_add, ← add_mul, ht, zero_mul]
  have htsq : t * t = 0 := by
    change t * ((2 * k : ℕ) : ZMod c) = 0
    rw [two_mul]
    exact ht_mul k
  have hnt : (n : ZMod c) * t = 0 := by
    obtain ⟨a, rfl⟩ := hn
    rw [mul_comm]
    exact ht_mul a
  have hu (v : (ZMod c)ˣ) : t * v.val = t := by
    have h2 : 2 ∣ c := ⟨2 * k, by omega⟩
    obtain ⟨a, ha⟩ := ((ZMod.val_coe_unit_coprime v).of_dvd_right h2).odd_of_right
    have hv : ((v.val.val : ℕ) : ZMod c) = v.val := ZMod.natCast_rightInverse _
    rw [← hv, ha, two_mul, Nat.cast_add, mul_add, ht_mul, Nat.cast_one, mul_one, zero_add]
  have hs : (1 + t) * (1 + t) = 1 := by
    calc
      (1 + t) * (1 + t) = 1 + (t + t) + t * t := by ring
      _ = 1 := by rw [ht, htsq, add_zero, add_zero]
  let u : (ZMod c)ˣ := ⟨1 + t, 1 + t, hs, hs⟩
  have hui : u⁻¹ = u := by
    apply Units.ext
    rfl
  have hshift (v : (ZMod c)ˣ) : (u * v).val = v.val + t := by
    change (1 + t) * v.val = v.val + t
    rw [add_mul, one_mul, hu]
  have hchar : ZMod.stdAddChar t = -1 := by
    have hval : t.val = 2 * k := by
      change (((2 * k : ℕ) : ZMod c)).val = 2 * k
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have hc0 := NeZero.ne c
      omega
    rw [← character_eq_std, additiveCharacter, hval]
    convert Complex.exp_pi_mul_I using 2
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
    apply (div_eq_iff hc0).2
    have hcast : (c : ℂ) = 2 * ((2 * k : ℕ) : ℂ) := by
      exact_mod_cast (show c = 2 * (2 * k) by omega)
    linear_combination -(Real.pi : ℂ) * Complex.I * hcast
  let F (x y z : (ZMod c)ˣ) : ℂ :=
    additiveCharacter c ((n : ZMod c) * x.val + y.val + z.val + ((x * y * z)⁻¹).val)
  have hneg (x y z : (ZMod c)ˣ) : F (u * x) y z = -F x y z := by
    have hi : (((u * x) * y * z)⁻¹) = u * ((x * y * z)⁻¹) := by
      rw [mul_assoc u x y, mul_assoc u (x * y) z, mul_inv_rev, hui, mul_comm]
    have hx : u.val * x.val = x.val + t := hshift x
    dsimp [F]
    rw [hi, hshift ((x * y * z)⁻¹), hx, mul_add, hnt, add_zero]
    simp only [character_eq_std, ← add_assoc]
    rw [AddChar.map_add_eq_mul, hchar, mul_neg, mul_one]
  have hsum := Equiv.sum_comp (Equiv.mulLeft u) (fun x => ∑ y, ∑ z, F x y z)
  change (∑ x, ∑ y, ∑ z, F (u * x) y z) = (∑ x, ∑ y, ∑ z, F x y z) at hsum
  simp only [hneg, Finset.sum_neg_distrib] at hsum
  change (∑ x, ∑ y, ∑ z, F x y z) = 0
  linear_combination -(1 / 2 : ℂ) * hsum
