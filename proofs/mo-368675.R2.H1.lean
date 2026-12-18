import OMAReductions.R_mo_368675_R2
import Mathlib

/-! The even perfect case of the reduction, credited to @bigdegenenergy. -/

open ArithmeticFunction
open scoped BigOperators

private theorem three_divisors_bound {m d : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (h₁ : 1 < d) (h₂ : d < m) : 1 + d + m ≤ sigma 1 m := by
  have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr hm
    · exact Nat.mem_divisors.mpr ⟨hd, hm⟩
    · exact Nat.mem_divisors_self _ hm
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
    (fun i _ _ => Nat.zero_le i)
  simpa [sigma_one_apply, Finset.sum_insert, show 1 ≠ d by omega,
    show 1 ≠ m by omega, h₂.ne, Nat.add_assoc] using hsum

theorem OMA.solution : OMA.R_mo_368675_R2.H1 := by
  intro n hn he hperfect
  have hn0 : n ≠ 0 := by omega
  let a := n.factorization 2
  let m := n / 2 ^ a
  have hdecomp : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm : 0 < m := Nat.ordCompl_pos 2 hn0
  have hcop : Nat.Coprime (2 ^ a) m := (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left a
  have ha : a ≠ 0 := (Nat.prime_two.factorization_pos_of_dvd hn0 he.two_dvd).ne'
  let s := sigma 1 (2 ^ a)
  have hs : s + 1 = 2 * 2 ^ a := by
    dsimp [s]
    rw [sigma_one_apply_prime_pow Nat.prime_two, mul_comm 2, ← pow_succ]
    simpa using (geom_sum_mul_add (1 : ℕ) (a + 1))
  have hs1 : 1 < s := by
    have := Nat.one_lt_pow ha Nat.prime_two.one_lt
    omega
  have hprod : s * sigma 1 m = (s + 1) * m := by
    calc
      s * sigma 1 m = sigma 1 n := by
        rw [← hdecomp, isMultiplicative_sigma.map_mul_of_coprime hcop]
      _ = (s + 1) * m := by rw [hperfect, hs, mul_assoc, hdecomp]
  have hge : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors_self _ hm.ne')
  let t := sigma 1 m - m
  have hsum : sigma 1 m = m + t := by omega
  -- The perfectness identity gives a divisor t of the odd part m.
  have hmt : m = s * t := by
    dsimp [t]
    rw [Nat.mul_sub_left_distrib, hprod, add_mul, one_mul, Nat.add_sub_cancel_left]
  have ht1 : t = 1 := by
    have htpos : 0 < t := by
      by_contra! h
      have ht0 : t = 0 := by omega
      simp [ht0] at hmt
      omega
    have htm : t < m := by
      calc
        t = 1 * t := (one_mul t).symm
        _ < s * t := Nat.mul_lt_mul_of_pos_right hs1 htpos
        _ = m := hmt.symm
    by_contra h
    have hbound := three_divisors_bound hm.ne' (show t ∣ m from ⟨s, by simpa [mul_comm] using hmt⟩)
      (show 1 < t by omega) htm
    omega
  have hms : m = s := by simpa [ht1] using hmt
  have hp : m.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
    intro d hd hdm hdvd
    have hbound := three_divisors_bound hm.ne' hdvd (show 1 < d by omega) hdm
    omega
  have hnd : ¬m ∣ 2 ^ a := by
    intro hd
    have hg := Nat.dvd_gcd hd (dvd_refl m)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hg
    exact hp.ne_one hg
  refine ⟨m, hp, ?_⟩
  rw [← hdecomp, Nat.factorization_mul (by positivity) hm.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, hp.factorization_self, zero_add]
