import OMAStatements.S_mo_342611
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_342611

namespace OMA.P_mo_342611

lemma kron4_reduce (n : Nat) : kronNeg4 (n % 12) = kronNeg4 n := by
  unfold kronNeg4
  have h2 : n % 12 % 2 = n % 2 := by omega
  have h4 : n % 12 % 4 = n % 4 := by omega
  rw [h2, h4]

lemma kron3_reduce (n : Nat) : kronNeg3 (n % 12) = kronNeg3 n := by
  unfold kronNeg3
  have h3 : n % 12 % 3 = n % 3 := by omega
  rw [h3]

lemma genus_reduce (p q : Nat) : genusNum p q % 12 = genusNum (p % 12) (q % 12) % 12 := by
  have hp : Int.ModEq 12 (p : Int) ((p % 12 : Nat) : Int) :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq p 12).symm
  have hq : Int.ModEq 12 (q : Int) ((q % 12 : Nat) : Int) :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq q 12).symm
  unfold genusNum e2Pair e3Pair
  rw [kron4_reduce, kron4_reduce, kron3_reduce, kron3_reduce]
  exact (((((hp.sub_right 1).mul (hq.sub_right 1)).add_left 12).sub_right _).sub_right _).eq

lemma prime_residues (p : Nat) (hp : isPrimeNat p) :
    p % 12 = 2 ∨ p % 12 = 3 ∨ p % 12 = 1 ∨
    p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : 2 < p → p % 2 ≠ 0 := hp.2 2 (by decide)
  have h3 : 3 < p → p % 3 ≠ 0 := hp.2 3 (by decide)
  have := hp.1
  by_cases h : p ≤ 3
  · omega
  · have := h2 (by omega)
    have := h3 (by omega)
    omega

lemma genus_mod (p q : Nat) (hp : isPrimeNat p) (hq : isPrimeNat q) (hlt : p < q) :
    genusNum p q % 12 = 0 := by
  have h2 : q % 12 ≠ 2 := by
    have h : 2 < q := by have := hp.1; omega
    have := hq.2 2 (by decide) h
    omega
  rw [genus_reduce]
  rcases prime_residues p hp with hP | hP | hP | hP | hP | hP <;>
    rcases prime_residues q hq with hQ | hQ | hQ | hQ | hQ | hQ <;>
    first | (rw [hP, hQ]; decide) | (exfalso; exact h2 hQ)

lemma small_prime (p : Nat) (hp : isPrimeNat p) (h : p ≤ 17) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
  have := hp.1
  interval_cases p <;>
    first
    | decide
    | exact False.elim (hp.2 2 (by decide) (by decide) (by decide))
    | exact False.elim (hp.2 3 (by decide) (by decide) (by decide))

lemma genus_zero (p q : Nat) (hp : isPrimeNat p) (hq : isPrimeNat q) (hlt : p < q) :
    genusNum p q = 0 ↔ (p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 5) ∨ (p = 2 ∧ q = 11) := by
  constructor
  · intro hz
    have h4 (n : Nat) : kronNeg4 n = 0 ∨ kronNeg4 n = 1 ∨ kronNeg4 n = -1 := by
      unfold kronNeg4
      split <;> simp_all
      split <;> simp_all
    have h3 (n : Nat) : kronNeg3 n = 0 ∨ kronNeg3 n = 1 ∨ kronNeg3 n = -1 := by
      unfold kronNeg3
      split <;> simp_all
      split <;> simp_all
    have he2 : e2Pair p q ≤ 4 := by
      unfold e2Pair
      rcases h4 p with hP | hP | hP <;> rcases h4 q with hQ | hQ | hQ <;>
        rw [hP, hQ] <;> decide
    have he3 : e3Pair p q ≤ 4 := by
      unfold e3Pair
      rcases h3 p with hP | hP | hP <;> rcases h3 q with hQ | hQ | hQ <;>
        rw [hP, hQ] <;> decide
    have hprod : (q : Int) - 1 ≤ ((p : Int) - 1) * ((q : Int) - 1) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (show 1 ≤ (p : Int) - 1 by have := hp.1; omega)
          (show 0 ≤ (q : Int) - 1 by have := hq.1; omega))
    unfold genusNum at hz
    have hq17 : q ≤ 17 := by omega
    rcases small_prime p hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases small_prime q hq hq17 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; exact (by decide : genusNum _ _ ≠ 0) hz) |
        (exfalso; revert hz; decide) | omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

lemma conic_zero (a b x y z : Int) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : x * x + a * y * y + b * z * z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hy := mul_le_mul_of_nonneg_right ha (mul_self_nonneg y)
  have hz := mul_le_mul_of_nonneg_right hb (mul_self_nonneg z)
  refine ⟨mul_self_eq_zero.mp ?_, mul_self_eq_zero.mp ?_, mul_self_eq_zero.mp ?_⟩ <;>
    nlinarith only [h, hy, hz, mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]

end OMA.P_mo_342611

open OMA.P_mo_342611

theorem OMA.solution : type_of% @OMA.S_mo_342611.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨genus_mod, genus_zero, by decide, by decide, by decide⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b x y z
    simp only [qMul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro a b x y
    constructor
    · rcases x with ⟨x0, x1, x2, x3⟩
      simp [qConj]
    · simp only [qMul, qConj, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
  · intro a b x y
    simp only [qNrd, qMul]
    ring
  · intro x y z h
    apply conic_zero 1 3 x y z (by decide) (by decide)
    simpa only [one_mul] using h
  · intro x y z
    exact conic_zero 2 5 x y z (by decide) (by decide)
  · intro x y z h
    apply conic_zero 1 11 x y z (by decide) (by decide)
    simpa only [one_mul] using h
  · intro a b c x0 y0 z0 s t h
    dsimp [stereoConic]
    linear_combination (a * s * s + b * t * t)^2 * h
  · rintro ⟨x, y⟩
    simp [hypInv, alInv]
  · intro c6 c4 c2 c0 x y h
    simp only [onBielliptic, hypInv, alInv] at h ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h
    · linear_combination h
    · linear_combination h
    · linear_combination (x * x) * h
