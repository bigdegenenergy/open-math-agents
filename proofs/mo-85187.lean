import OMAStatements.S_mo_85187
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_mo_85187

namespace OMA.P_mo_85187

theorem bezout (A B x : Int) :
    (27 * B - 18 * A * x) * cubicVal A B x +
    (6 * A * x * x - 9 * B * x + 4 * A * A) * cubicDeriv A x = redDisc A B := by
  unfold cubicVal cubicDeriv redDisc
  ring

theorem prime_of_custom {p : Nat} (hp : IsPrimeNat p) : p.Prime := by
  apply Nat.prime_iff.mpr
  refine ⟨by have := hp.1; omega, ?_, hp.2⟩
  simpa using (show p ≠ 1 by have := hp.1; omega)

theorem aux_factors (p k n : Nat) :
    ∃ e : Nat, n = stripPrimeAux p k n * p ^ e := by
  induction k generalizing n with
  | zero => exact ⟨0, by simp [stripPrimeAux]⟩
  | succ k ih =>
    rw [stripPrimeAux]
    split
    · rename_i h
      obtain ⟨e, he⟩ := ih (n / p)
      refine ⟨e + 1, ?_⟩
      rw [pow_succ, ← mul_assoc, ← he]
      exact (Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr h.2.2)).symm
    · exact ⟨0, by simp⟩

theorem aux_not_dvd {p : Nat} (hp : 2 ≤ p) (k n : Nat) (hn : n ≠ 0)
    (hk : n ≤ k) : ¬ p ∣ stripPrimeAux p k n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [stripPrimeAux]
    split
    · rename_i h
      have he := Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr h.2.2)
      have hn' : n / p ≠ 0 := by
        intro hz
        apply hn
        rw [hz, zero_mul] at he
        exact he.symm
      have hlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      exact ih _ hn' (by omega)
    · rename_i h
      exact fun hd => h ⟨hp, hn, Nat.dvd_iff_mod_eq_zero.mp hd⟩

theorem strip_dvd (S : List Nat) (n : Nat) : stripPrimes S n ∣ n := by
  induction S generalizing n with
  | nil => exact dvd_rfl
  | cons p S ih =>
    change stripPrimes S (stripPrime p n) ∣ n
    obtain ⟨e, he⟩ := aux_factors p n n
    exact (ih _).trans ⟨p ^ e, he⟩

theorem strip_zero (S : List Nat) : stripPrimes S 0 = 0 := by
  induction S with
  | nil => rfl
  | cons p S ih => exact ih

theorem strip_not_dvd (S : List Nat) (n : Nat) (hn : n ≠ 0)
    (hS : ∀ p ∈ S, 2 ≤ p) (q : Nat) (hq : q ∈ S) :
    ¬ q ∣ stripPrimes S n := by
  induction S generalizing n with
  | nil => simp at hq
  | cons p S ih =>
    change ¬ q ∣ stripPrimes S (stripPrime p n)
    have hp : 2 ≤ p := hS p (by simp)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact fun hd => aux_not_dvd hp n n hn le_rfl (hd.trans (strip_dvd S _))
    · have hn' : stripPrime p n ≠ 0 := by
        obtain ⟨e, he⟩ := aux_factors p n n
        intro hz
        change n = stripPrime p n * p ^ e at he
        simp [hz] at he
        exact hn he
      exact ih _ hn' (fun r hr => hS r (List.mem_cons_of_mem _ hr)) hq

theorem prime_mem (S : List Nat) (n q : Nat)
    (hS : ∀ p ∈ S, IsPrimeNat p) (hq : IsPrimeNat q) (hd : q ∣ n)
    (hs : stripPrimes S n = 1) : q ∈ S := by
  induction S generalizing n with
  | nil =>
    change n = 1 at hs
    exact ((prime_of_custom hq).not_dvd_one (hs ▸ hd)).elim
  | cons p S ih =>
    by_cases heq : q = p
    · simp [heq]
    · obtain ⟨e, he⟩ := aux_factors p n n
      rw [he] at hd
      rcases hq.2 _ _ hd with hd | hd
      · exact List.mem_cons_of_mem _ (ih _ (fun r hr => hS r (List.mem_cons_of_mem _ hr)) hd hs)
      · have hp := prime_of_custom (hS p (by simp))
        exact (heq ((Nat.dvd_prime_two_le hp hq.1).mp
          ((prime_of_custom hq).dvd_of_dvd_pow hd))).elim

theorem strip_complete (S : List Nat) (p n : Nat) (hp : p ∈ S)
    (hS : ∀ r ∈ S, IsPrimeNat r) (hs : stripPrimes S n = 1) :
    stripPrimes S (p * n) = 1 := by
  by_contra h
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h
  have hn : n ≠ 0 := by
    intro hz
    rw [hz, strip_zero] at hs
    cases hs
  have hmem : q ∈ S := by
    rcases hq.dvd_mul.mp (hd.trans (strip_dvd S _)) with hqp | hqn
    · rwa [(Nat.dvd_prime_two_le (prime_of_custom (hS p hp)) hq.two_le).mp hqp]
    · exact prime_mem S n q hS ⟨hq.two_le, fun _ _ => hq.dvd_mul.mp⟩ hqn hs
  exact strip_not_dvd S _ (Nat.mul_ne_zero (by have := (hS p hp).1; omega) hn)
    (fun r hr => (hS r hr).1) q hmem hd

end OMA.P_mo_85187

open OMA.P_mo_85187

theorem OMA.solution : type_of% @OMA.S_mo_85187.main := by
  refine ⟨bezout, ?_, ?_, strip_dvd, strip_not_dvd, prime_mem, ?_, strip_complete, ?_⟩
  · intro A B x m hx hd
    rw [← bezout A B x]
    exact Int.dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hd _)
  · intro A B u
    constructor <;> simp only [weierstrassDisc, redDisc, weierstrassC4] <;> ring
  · intro S
    exact Nat.dvd_one.mp (strip_dvd S 1)
  · exact ⟨by decide, by decide, by decide⟩
