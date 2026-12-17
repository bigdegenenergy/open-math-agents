import OMAReductions.R_mo_142292_R1
import Mathlib

-- Credit: @bigdegenenergy.

namespace OMA.Mo142292H1

private def A : Matrix (Fin 2) (Fin 2) ℤ := !![5, -18; 1, -4]

-- Track three times the lower entry to keep the two formulas integral.
private theorem column (n : ℕ) :
    (A ^ n) 0 0 = 2 * (2 : ℤ) ^ n - (-1 : ℤ) ^ n ∧
    3 * (A ^ n) 1 0 = (2 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  induction n with
  | zero => norm_num [Matrix.one_apply]
  | succ n ih =>
    obtain ⟨h₀, h₁⟩ := ih
    rw [pow_succ' A, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
    change
      5 * (A ^ n) 0 0 + (-18) * (A ^ n) 1 0 =
        2 * (2 : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1) ∧
      3 * ((A ^ n) 0 0 + (-4) * (A ^ n) 1 0) =
        (2 : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1)
    rw [pow_succ (2 : ℤ), pow_succ (-1 : ℤ)]
    constructor <;> linarith

private theorem fermat_entry (k : ℕ) (hk : 1 ≤ k) :
    (A ^ (2 ^ k - 1)) 0 0 = (Nat.fermatNumber k : ℤ) := by
  have hpos : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
  have heven : Even ((2 : ℕ) ^ k) :=
    Nat.even_pow.mpr ⟨by decide, by omega⟩
  have hodd : Odd ((2 : ℕ) ^ k - 1) :=
    Nat.Even.sub_odd hpos heven (by decide)
  have hexp : (2 : ℕ) ^ k - 1 + 1 = 2 ^ k := by omega
  rw [(column _).1, hodd.neg_one_pow, ← pow_succ' (2 : ℤ), hexp]
  simp [Nat.fermatNumber]

private theorem prime_congruence (k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime)
    (hd : p ∣ Nat.fermatNumber k) : p ≡ 1 [MOD 2 ^ (k + 1)] := by
  by_cases h : k = 1
  · subst k
    rw [Nat.fermatNumber_one] at hd
    have h5 : Nat.Prime 5 := by decide
    have hp5 := (h5.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
    subst p
    decide
  · obtain ⟨a, ha⟩ := Nat.fermat_primeFactors_one_lt k p (by omega) hp hd
    have hm : (2 : ℕ) ^ (k + 1) ∣ 2 ^ (k + 2) := ⟨2, by rw [pow_succ]⟩
    have hc : p ≡ 1 [MOD 2 ^ (k + 2)] := by
      rw [ha, Nat.mul_modulus_add_modEq_iff]
    exact hc.of_dvd hm

end OMA.Mo142292H1

theorem OMA.solution : OMA.R_mo_142292_R1.H1 := by
  intro k hk
  have he := OMA.Mo142292H1.fermat_entry k hk
  refine ⟨he, ?_⟩
  intro p hp hd
  change (p : ℤ) ∣ (OMA.Mo142292H1.A ^ (2 ^ k - 1)) 0 0 at hd
  rw [he] at hd
  exact OMA.Mo142292H1.prime_congruence k p hk hp (by exact_mod_cast hd)
