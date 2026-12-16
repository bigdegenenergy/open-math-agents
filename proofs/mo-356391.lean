import OMAStatements.S_mo_356391
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_mo_356391

namespace OMA.P_mo_356391

theorem sum_zero (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → f k = 0) :
    natSumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show natSumInt n f + f n = 0
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]
    rfl

theorem sum_single (n : Nat) (f : Nat → Int) (k0 : Nat) (hk0 : k0 < n)
    (h : ∀ k, k < n → k ≠ k0 → f k = 0) : natSumInt n f = f k0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    show natSumInt n f + f n = f k0
    by_cases hn : n = k0
    · subst hn
      rw [sum_zero n f (fun k hk => h k (by omega) (by omega))]
      simp
    · rw [ih (by omega) (fun k hk hne => h k (by omega) hne), h n (by omega) hn]
      simp

theorem binom_eq (n k : Nat) : binom n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      show binom n k + binom n (k + 1) = Nat.choose (n + 1) (k + 1)
      rw [ih, ih, Nat.choose_succ_succ]

theorem toPrime {p : Nat} (hp : IsPrime p) : Nat.Prime p := Nat.prime_def.mpr hp

theorem not_dvd_choose {p m j : Nat} (hp : Nat.Prime p) (hm : m < p) (hj : j ≤ m) :
    ¬ ((p : Int) ∣ (Nat.choose m j : Int)) := by
  intro h
  have h1 : p ∣ Nat.choose m j := Int.natCast_dvd_natCast.mp h
  have h2 : p ∣ m.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hj]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h1 _) _
  have := (Nat.Prime.dvd_factorial hp).mp h2
  omega

theorem signPow_mul_ne {p : Int} {c : Int} (k : Nat) (hc : ¬ p ∣ c) :
    signPow k * c % p ≠ 0 := by
  intro h
  apply hc
  have h' : p ∣ signPow k * c := Int.dvd_of_emod_eq_zero h
  unfold signPow at h'
  split_ifs at h' with hk
  · simpa using h'
  · have : p ∣ -c := by simpa using h'
    exact (Int.dvd_neg).mp this

def DD : CMFrobData 2 where
  conj := fun x => ⟨(x.val + 2) % 4, by omega⟩
  frob := fun x => ⟨(x.val + 1) % 2 + 2 * (x.val / 2), by have := x.isLt; omega⟩
  conj_invol := by decide +kernel
  conj_ne := by decide +kernel
  frob_comm_conj := by decide +kernel

theorem DD_ff : ∀ x, DD.frob (DD.frob x) = x := by decide +kernel
theorem DD_c1 : ∀ x, x ≠ DD.conj x := by decide +kernel
theorem DD_c2 : ∀ x, DD.frob x ≠ DD.conj x := by decide +kernel

theorem DD_iter (k : Nat) (x : Fin (2 * 2)) :
    iterFrob DD k x = x ∨ iterFrob DD k x = DD.frob x := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    show DD.frob (iterFrob DD k x) = x ∨ DD.frob (iterFrob DD k x) = DD.frob x
    rcases ih with h | h
    · rw [h]; exact Or.inr rfl
    · rw [h]
      exact Or.inl (DD_ff x)

theorem iter_preserve {d : Nat} (D : CMFrobData d) (Φ : Fin (2 * d) → Bool)
    (h : IsOrdinary D Φ) (k : Nat) (x : Fin (2 * d)) : Φ (iterFrob D k x) = Φ x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Φ (D.frob (iterFrob D k x)) = Φ x
    rw [h, ih]

end OMA.P_mo_356391

open OMA.P_mo_356391 in
theorem OMA.solution : type_of% @OMA.S_mo_356391.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hp2
    have hP := toPrime hp
    have hp3 : p ≥ 3 := by have := hP.two_le; omega
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · unfold hasseGaussian
      simp only
      rw [sum_zero]
      · rfl
      · intro k hk
        rw [if_neg (by omega)]
    · unfold hasseGaussian
      simp only
      rw [sum_single _ _ ((p - 1) / 4) (by omega)]
      · rw [if_pos (by omega), binom_eq]
        exact signPow_mul_ne _ (not_dvd_choose hP (by omega) (by omega))
      · intro k hk hne
        rw [if_neg (by omega)]
  · intro p hp hp5
    have hP := toPrime hp
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · unfold hasseEisenstein
      simp only
      rw [sum_zero]
      · rfl
      · intro k hk
        rw [if_neg (by omega)]
    · unfold hasseEisenstein
      simp only
      rw [sum_single _ _ ((p - 1) / 3) (by omega)]
      · rw [if_pos (by omega), binom_eq]
        intro h
        exact not_dvd_choose hP (by omega) (by omega) (Int.dvd_of_emod_eq_zero h)
      · intro k hk hne
        rw [if_neg (by omega)]
  · intro d D Φ hΦ ⟨x, k, hk⟩ hord
    have h1 := iter_preserve D Φ hord k x
    rw [hk, hΦ x] at h1
    cases hx : Φ x <;> simp [hx] at h1
  · intro d D Φ h x
    rw [h x]
  · refine ⟨DD, ?_, ?_, ?_, ?_⟩
    · intro x k
      rcases DD_iter k x with h | h <;> rw [h]
      · exact DD_c1 x
      · exact DD_c2 x
    · decide +kernel
    · exact ⟨fun x => decide (x.val < 2), by unfold IsCMType; decide +kernel,
        by unfold IsOrdinary; decide +kernel⟩
    · exact ⟨fun x => decide (x.val = 0 ∨ x.val = 3), by unfold IsCMType; decide +kernel,
        by unfold IsOrdinary; decide +kernel⟩
