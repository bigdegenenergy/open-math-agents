import OMAStatements.S_mo_390059
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

open OMA.S_mo_390059
open scoped BigOperators

namespace OMA.P_mo_390059

private theorem count_roots {p : ℕ} [Fact p.Prime] (x : ℕ)
    (hchar : ringChar (ZMod p) ≠ 2) :
    (countY p x : ℤ) = quadraticChar (ZMod p) ((x : ZMod p)^3 - x) + 1 := by
  let P (y : ℕ) := (y * y + x) % p = (x * x * x) % p
  letI : DecidablePred P := fun y => inferInstanceAs (Decidable (_ = _))
  have h (y : ℕ) : P y ↔ (y : ZMod p)^2 = (x : ZMod p)^3 - x := by
    rw [eq_sub_iff_add_eq]
    simpa [P, pow_succ] using (ZMod.natCast_eq_natCast_iff' (y*y+x) (x*x*x) p).symm
  have hc : countY p x = ((List.range p).toFinset.filter P).card := by
    rw [List.nodup_range.card_eq_countP]
    rfl
  rw [hc, ← quadraticChar_card_sqrts hchar, Set.toFinset_ofPred]
  congr 1
  apply Finset.card_nbij' (fun y : ℕ => (y : ZMod p)) ZMod.val
  · intro y hy
    simpa using (h y).mp (Finset.mem_filter.mp hy).2
  · intro y hy
    refine Finset.mem_filter.mpr ⟨by simpa using y.val_lt, (h _).mpr ?_⟩
    simpa using (Finset.mem_filter.mp hy).2
  · intro y hy
    exact ZMod.val_natCast_of_lt (by simpa using (Finset.mem_filter.mp hy).1)
  · intro y _
    exact ZMod.natCast_zmod_val y

private theorem trace_zero {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) : traceE p = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let f (x : ZMod p) := quadraticChar (ZMod p) (x^3 - x)
  have hneg (x : ZMod p) : f (-x) = -f x := by
    have hpoly : (-x)^3 - (-x) = -1 * (x^3 - x) := by ring
    dsimp [f]
    rw [hpoly, map_mul, quadraticChar_neg_one hchar, ZMod.card,
      ZMod.χ₄_nat_three_mod_four hm, neg_one_mul]
  have hs : ∑ x : ZMod p, f x = 0 := by
    have he := Equiv.sum_comp (Equiv.neg (ZMod p)) f
    change (∑ x : ZMod p, f (-x)) = _ at he
    simp only [hneg, Finset.sum_neg_distrib] at he
    omega
  unfold traceE countAffineE
  rw [← List.sum_toFinset _ List.nodup_range, Nat.cast_sum]
  have hsum : (∑ x ∈ (List.range p).toFinset, (countY p x : ℤ)) =
      ∑ x : ZMod p, (f x + 1) := by
    refine Finset.sum_nbij' (fun x => (x : ZMod p)) ZMod.val
      (fun _ _ => Finset.mem_univ _) (fun x _ => by simpa using x.val_lt)
      (fun x hx => ZMod.val_natCast_of_lt (by simpa using hx))
      (fun x _ => ZMod.natCast_zmod_val x) (fun x _ => count_roots x hchar)
  rw [hsum, Finset.sum_add_distrib, hs]
  simp [ZMod.card]

private theorem prime_factor_three (n : ℕ) (hn : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  revert hn
  refine Nat.recOnMul (by omega) (by omega) (fun p hp h => ⟨p, hp, h, dvd_rfl⟩) ?_ n
  intro a b ha hb h
  have ha4 := Nat.mod_lt a (by decide : 0 < 4)
  have hb4 := Nat.mod_lt b (by decide : 0 < 4)
  have hm : a % 4 = 3 ∨ b % 4 = 3 := by
    rw [Nat.mul_mod] at h
    interval_cases he : a % 4 <;> interval_cases hf : b % 4 <;> simp_all
  rcases hm with h | h
  · obtain ⟨p, hp, hp4, hd⟩ := ha h
    exact ⟨p, hp, hp4, hd.trans (dvd_mul_right a b)⟩
  · obtain ⟨p, hp, hp4, hd⟩ := hb h
    exact ⟨p, hp, hp4, hd.trans (dvd_mul_left b a)⟩

private theorem large_prime_three (N : ℕ) : ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ p % 4 = 3 := by
  have hpos := Nat.factorial_pos N
  have he : (4 * N.factorial - 1) + 1 = 4 * N.factorial := by omega
  obtain ⟨p, hp, hp4, hd⟩ := prime_factor_three (4 * N.factorial - 1) (by omega)
  refine ⟨p, ?_, hp, hp4⟩
  by_contra! h
  have hm := (hp.dvd_factorial.mpr h.le).trans (dvd_mul_left N.factorial 4)
  rw [← he] at hm
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hm)

private theorem bad_inert (p : ℕ) (hp : p.Prime) (hm : p % 4 = 3) :
    traceE p = 0 ∧ baseChangeCoeff p false (traceE p) = -2 * (p : ℤ) ∧
      ¬ IsLOrdinary p (baseChangeCoeff p false (traceE p)) := by
  have h := trace_zero hp hm
  have hc : baseChangeCoeff p false (traceE p) = -2 * (p : ℤ) := by
    rw [h]
    simp [baseChangeCoeff, neg_mul]
  exact ⟨h, hc, fun hn => hn (hc ▸ ⟨-2, by ring⟩)⟩

end OMA.P_mo_390059

open OMA.P_mo_390059

theorem OMA.solution : type_of% @OMA.S_mo_390059.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, bad_inert, ?_, ?_⟩
  · intro l a hl ha
    have hl' : (5 : ℤ) ≤ l := by exact_mod_cast hl
    refine ⟨fun h e => h (e ▸ dvd_zero _), fun ha0 hd => ?_⟩
    obtain ⟨k, rfl⟩ := hd
    have hk : (1 : ℤ) ≤ |k| := by
      have := abs_pos.mpr (right_ne_zero_of_mul ha0)
      omega
    have hab : (l : ℤ) ≤ |(l : ℤ) * k| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg l)]
      exact le_mul_of_one_le_right (Int.natCast_nonneg l) hk
    have hs : (l : ℤ)^2 ≤ ((l : ℤ) * k)^2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (Int.natCast_nonneg l)] using hab)
    nlinarith [mul_pos (show (0 : ℤ) < l by omega) (show (0 : ℤ) < l - 4 by omega)]
  · intro l a hl ha
    have hl' : (0 : ℤ) < l := by exact_mod_cast hl
    change ¬ ¬ ((l : ℤ) ∣ a) ↔ _
    rw [not_not]
    constructor
    · rintro ⟨k, rfl⟩
      have hsq : ((l : ℤ) * k)^2 ≤ (2 * (l : ℤ))^2 := by nlinarith
      have hab := sq_le_sq.mp hsq
      rw [abs_mul, abs_of_pos hl', abs_of_nonneg (by positivity : 0 ≤ 2 * (l : ℤ)),
        mul_comm 2] at hab
      have hk := abs_le.mp ((mul_le_mul_iff_right₀ hl').mp hab)
      have : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [mul_comm]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨-2, by ring⟩
      · exact ⟨-1, by ring⟩
      · exact dvd_zero _
      · exact dvd_rfl
      · exact ⟨2, by ring⟩
  · intro l split a hl
    letI : Fact l.Prime := ⟨hl⟩
    cases split <;> simp [IsLOrdinary, baseChangeCoeff, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_mul, ZMod.natCast_self]
  · intro l a ha
    have hlo : (0 : ℤ) ≤ l := Int.natCast_nonneg l
    refine ⟨ha, ?_⟩
    simp only [baseChangeCoeff, Bool.false_eq_true, if_false]
    have hs : (a*a - 2 * (l : ℤ))^2 ≤ (2 * (l : ℤ))^2 :=
      sq_le_sq' (by nlinarith [sq_nonneg a]) (by linarith)
    nlinarith
  · intro N
    obtain ⟨p, hN, hp, hm⟩ := large_prime_three N
    exact ⟨p, hN, hp, hm, (bad_inert p hp hm).2.2⟩
  · simp only [baseChangeCoeff, if_true, IsLOrdinary]
    decide +kernel
