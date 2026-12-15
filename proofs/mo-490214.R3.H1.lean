import OMAReductions.R_mo_490214_R3
import Mathlib.Tactic.Linarith

/- Credit: @bigdegenenergy. -/

open Polynomial
open OMA.S_mo_490214 (faulhaber)

private theorem eval_faulhaber (n : ℕ) (x : ℚ) :
    (faulhaber n).eval x = ((↑(n + 1) : ℚ)⁻¹) *
      ((Polynomial.bernoulli (n + 1)).eval (x + 1) -
        (Polynomial.bernoulli (n + 1)).eval 1) := by
  simp only [faulhaber, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]

private theorem even_cubic_dvd (n : ℕ) (hn : 1 < n) (he : n % 2 = 0) :
    (X - C (0 : ℚ)) * (X - C (-1)) * (X - C (-1 / 2)) ∣ faulhaber n := by
  have ho : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
  have b0 : (Polynomial.bernoulli (n + 1)).eval 0 = 0 := by
    rw [Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd ho (by omega)]
  have b1 : (Polynomial.bernoulli (n + 1)).eval 1 = 0 := by
    rw [Polynomial.bernoulli_eval_one, bernoulli'_eq_zero_of_odd ho (by omega)]
  have bh : (Polynomial.bernoulli (n + 1)).eval (1 / 2) = 0 := by
    have h := Polynomial.bernoulli_eval_one_sub (n + 1) (1 / 2)
    rw [show (1 - 1 / 2 : ℚ) = 1 / 2 by norm_num, ho.neg_one_pow, neg_one_mul] at h
    linarith
  have factor (x : ℚ) (hx : (Polynomial.bernoulli (n + 1)).eval (x + 1) = 0) :
      X - C x ∣ faulhaber n := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_faulhaber, hx, b1,
      sub_self, mul_zero]
  have d0 := factor 0 (by simpa only [zero_add] using b1)
  have d1 := factor (-1) (by simpa only [neg_add_cancel] using b0)
  have dh := factor (-1 / 2) (by
    rw [show (-1 / 2 + 1 : ℚ) = 1 / 2 by norm_num, bh])
  have cp (a b : ℚ) (hab : a ≠ b) : IsCoprime (X - C a) (X - C b) :=
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  exact ((cp 0 (-1 / 2) (by norm_num)).mul_left (cp (-1) (-1 / 2) (by norm_num))).mul_dvd
    ((cp 0 (-1) (by norm_num)).mul_dvd d0 d1) dh

private theorem faulhaber_two_degree : (faulhaber 2).natDegree ≤ 3 := by
  have hb : (Polynomial.bernoulli 3).natDegree ≤ 3 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_bernoulli, if_neg (not_le_of_gt hi)]
  unfold faulhaber
  apply (natDegree_C_mul_le _ _).trans
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  change ((Polynomial.bernoulli 3).comp (X + 1)).natDegree ≤ 3
  rw [natDegree_comp, show (X + 1 : ℚ[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]
  exact hb

private theorem faulhaber_two_ne_zero : faulhaber 2 ≠ 0 := by
  have hv : (faulhaber 2).eval 1 = 1 := by
    rw [eval_faulhaber]
    change (3 : ℚ)⁻¹ * ((Polynomial.bernoulli 3).eval (1 + 1) -
      (Polynomial.bernoulli 3).eval 1) = 1
    rw [Polynomial.bernoulli_eval_one_add]
    simp
  intro h
  rw [h, eval_zero] at hv
  exact zero_ne_one hv

theorem OMA.solution : OMA.R_mo_490214_R3.H1 := by
  intro n hn he
  let p : ℚ[X] := (X - C 0) * (X - C (-1)) * (X - C (-1 / 2))
  have hp : p.natDegree = 3 := by
    dsimp only [p]
    rw [((monic_X_sub_C (0 : ℚ)).mul (monic_X_sub_C (-1))).natDegree_mul
      (monic_X_sub_C (-1 / 2)), (monic_X_sub_C (0 : ℚ)).natDegree_mul (monic_X_sub_C (-1))]
    simp only [natDegree_X_sub_C]
  have ha : Associated p (faulhaber 2) :=
    associated_of_dvd_of_natDegree_le (even_cubic_dvd 2 (by decide) (by decide))
      faulhaber_two_ne_zero (hp ▸ faulhaber_two_degree)
  have hd : faulhaber 2 ∣ faulhaber n :=
    ha.symm.dvd.trans (even_cubic_dvd n (by omega) he)
  exact (associated_gcd_left_iff.mpr hd).symm
