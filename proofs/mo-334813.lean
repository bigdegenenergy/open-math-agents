import OMAStatements.S_mo_334813
import Mathlib.Tactic

open OMA.S_mo_334813

theorem OMA.solution : type_of% @OMA.S_mo_334813.main := by
  intro M n A d G hn hA hG
  constructor
  · intro lam hlam p q hd
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam.le _), Real.mul_rpow hlam.le hd.le]
    calc
      _ ≤ lam ^ ((2 : ℝ) - n) * (A * d p q ^ ((2 : ℝ) - n)) :=
        mul_le_mul_of_nonneg_left (hG p q hd) (Real.rpow_nonneg hlam.le _)
      _ = _ := by ring
  · intro C u d' hC hu huLower hDist p q hd
    let k : ℝ := (n : ℝ) - 2
    have hnReal : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : 0 < k := by dsimp [k]; linarith
    have hExp : (2 : ℝ) - n = -k := by dsimp [k]; ring
    rw [hExp]
    change _ ≤ C ^ (2 * k) * A * d' p q ^ (-k)
    have hInv (x : M) : (u x)⁻¹ ≤ C ^ (k / 2) := by
      have h := Real.rpow_le_rpow (inv_nonneg.mpr hC.le) (huLower x)
        (show 0 ≤ k / 2 by positivity)
      change (C⁻¹) ^ (k / 2) ≤ ((u x) ^ (2 / k)) ^ (k / 2) at h
      have hCancel : 2 / k * (k / 2) = 1 := by field_simp [hk.ne']
      rw [Real.inv_rpow hC.le, ← Real.rpow_mul (hu x).le, hCancel, Real.rpow_one] at h
      simpa only [inv_inv] using (inv_le_inv₀ (hu x) (by positivity)).2 h
    have hd' : 0 < d' p q :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) hd) (hDist p q hd).1
    have hScaled : C⁻¹ * d' p q ≤ d p q := by
      calc
        _ ≤ C⁻¹ * (C * d p q) :=
          mul_le_mul_of_nonneg_left (hDist p q hd).2 (inv_nonneg.mpr hC.le)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    have hPow : d p q ^ (-k) ≤ C ^ k * d' p q ^ (-k) := by
      have h := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hC) hd') hScaled
        (neg_nonpos.mpr hk.le)
      rwa [Real.mul_rpow (inv_nonneg.mpr hC.le) hd'.le, ← Real.rpow_neg_eq_inv_rpow,
        neg_neg] at h
    have hBase : |G p q| ≤ A * (C ^ k * d' p q ^ (-k)) := by
      refine le_trans (hG p q hd) ?_
      rw [hExp]
      exact mul_le_mul_of_nonneg_left hPow hA
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hu p).le),
      abs_of_nonneg (inv_nonneg.mpr (hu q).le)]
    calc
      _ ≤ (C ^ (k / 2) * C ^ (k / 2)) * (A * (C ^ k * d' p q ^ (-k))) :=
        mul_le_mul (mul_le_mul (hInv p) (hInv q) (inv_nonneg.mpr (hu q).le) (by positivity))
          hBase (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hC, show k / 2 + k / 2 = k by ring]
        calc
          _ = (C ^ k * C ^ k) * A * d' p q ^ (-k) := by ring
          _ = _ := by rw [← Real.rpow_add hC, show k + k = 2 * k by ring]
