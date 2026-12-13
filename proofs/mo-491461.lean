import OMAStatements.S_mo_491461
import Mathlib.Data.Int.GCD

open OMA.S_mo_491461

theorem OMA.solution : type_of% @OMA.S_mo_491461.main := by
  intro A _ m n hmn
  constructor
  · apply le_antisymm _ bot_le
    intro x hx
    change (m • x = 0) ∧ (n • x = 0) at hx
    have hg := gcd_nsmul_eq_zero.mpr hx
    rw [hmn.gcd_eq_one, one_nsmul] at hg
    exact AddSubgroup.mem_bot.mpr hg
  · apply le_antisymm
    · apply sup_le
      · intro x hx
        change m • x = 0 at hx
        change (m * n) • x = 0
        rw [mul_nsmul, hx, nsmul_zero]
      · intro x hx
        change n • x = 0 at hx
        change (m * n) • x = 0
        rw [mul_nsmul', hx, nsmul_zero]
    · intro x hx
      change (m * n) • x = 0 at hx
      have hm : n • x ∈ torsionSubgroup A m := by
        change m • (n • x) = 0
        rw [← mul_nsmul', hx]
      have hn : m • x ∈ torsionSubgroup A n := by
        change n • (m • x) = 0
        rw [← mul_nsmul, hx]
      have hb := Nat.gcd_eq_gcd_ab m n
      rw [hmn.gcd_eq_one] at hb
      have hx' : x = Nat.gcdA m n • (m • x) + Nat.gcdB m n • (n • x) := by
        calc
          x = (1 : ℤ) • x := (one_zsmul _).symm
          _ = _ := by rw [← Int.natCast_one, hb, add_zsmul, mul_zsmul',
            mul_zsmul', natCast_zsmul, natCast_zsmul]
      rw [hx', add_comm]
      exact AddSubgroup.add_mem_sup
        ((torsionSubgroup A m).zsmul_mem hm (Nat.gcdB m n))
        ((torsionSubgroup A n).zsmul_mem hn (Nat.gcdA m n))
