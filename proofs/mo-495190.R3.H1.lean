import OMAReductions.R_mo_495190_R3
import Mathlib

-- Credit: @bigdegenenergy

private lemma reduced_order_dvd {m n : ℕ} (h : m ∣ n) (q : ℕ) :
    orderOf (q : ZMod m) ∣ orderOf (q : ZMod n) := by
  simpa using orderOf_map_dvd (ZMod.castHom h (ZMod m)).toMonoidHom (q : ZMod n)

-- The order modulo 3 supplies the factor 2, and the square supplies the power of 3.
private lemma full_order_at_three_power (q j : ℕ)
    (hmod : orderOf (q : ZMod 3) = 2)
    (hsq : orderOf ((q : ZMod (3 ^ (j + 1))) ^ 2) = 3 ^ j) :
    orderOf (q : ZMod (3 ^ (j + 1))) = Nat.totient (3 ^ (j + 1)) := by
  have hd := reduced_order_dvd (dvd_pow_self 3 (Nat.succ_ne_zero j)) q
  rw [hmod] at hd
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) hd] at hsq
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3), ← hsq]
  exact (Nat.div_mul_cancel hd).symm

private lemma odd_order_at_double {q n : ℕ} (hq : Odd q) (hn : Odd n) :
    orderOf (q : ZMod (2 * n)) = orderOf (q : ZMod n) := by
  apply Nat.dvd_antisymm _ (reduced_order_dvd (dvd_mul_left n 2) q)
  apply orderOf_dvd_of_pow_eq_one
  let e := orderOf (q : ZMod n)
  have hm : q ^ e ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    simpa only [Nat.cast_pow, Nat.cast_one] using pow_orderOf_eq_one (q : ZMod n))
  have h2 : q ^ e ≡ 1 [MOD 2] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
    simpa using (hq.pow (n := e)).natCast_zmod_two)
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hn.coprime_two_left).mp ⟨h2, hm⟩
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem OMA.solution : OMA.R_mo_495190_R3.H1 := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hb : 3 ≤ (3 : ℕ) ^ (j + 1) :=
    Nat.le_of_dvd (by positivity) (dvd_pow_self 3 (Nat.succ_ne_zero j))
  have hp : Nat.Prime 3 := by decide
  refine ⟨by omega, ?_, by omega, ?_⟩
  · apply full_order_at_three_power 2 j
    · exact (orderOf_eq_prime_iff (p := 2)).mpr ⟨by decide, by decide⟩
    · change orderOf ((2 : ZMod (3 ^ (j + 1))) ^ 2) = _
      rw [show (2 : ZMod (3 ^ (j + 1))) ^ 2 = 1 + 3 by ring]
      exact ZMod.orderOf_one_add_prime hp (by decide) j
  · change orderOf ((5 : ℕ) : ZMod (2 * 3 ^ (j + 1))) = _
    have hodd : Odd ((3 : ℕ) ^ (j + 1)) := (by decide : Odd (3 : ℕ)).pow
    rw [odd_order_at_double (by decide : Odd (5 : ℕ)) hodd, Nat.totient_two_mul_of_odd hodd]
    apply full_order_at_three_power 5 j
    · exact (orderOf_eq_prime_iff (p := 2)).mpr ⟨by decide, by decide⟩
    · change orderOf ((5 : ZMod (3 ^ (j + 1))) ^ 2) = _
      rw [show (5 : ZMod (3 ^ (j + 1))) ^ 2 = 1 + 3 * (8 : ℤ) by push_cast; ring]
      exact ZMod.orderOf_one_add_mul_prime hp (by decide) 8 (by decide) j
