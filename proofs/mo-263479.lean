import OMAStatements.S_mo_263479
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_263479

theorem OMA.solution : type_of% @OMA.S_mo_263479.main := by
  constructor
  · intro lam c S s t Λ hlam hst hΛ
    have split (x : ℝ) (hx : 0 < x) : x ^ t = x ^ (t - s) * x ^ s := by
      rw [← Real.rpow_add hx, sub_add_cancel]
    constructor
    · calc
        _ ≤ ∑ k ∈ S.filter (fun k => lam k ≤ Λ),
            (1 + Λ) ^ (t - s) * ((1 + lam k) ^ s * (c k) ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            have hx : 0 < 1 + lam k := by linarith [hlam k]
            rw [split _ hx, mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hx.le
                (add_le_add_right (Finset.mem_filter.mp hk).2 1) (sub_nonneg.mpr hst))
              (mul_nonneg (Real.rpow_nonneg hx.le _) (sq_nonneg _))
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro k _ _
            exact mul_nonneg
              (Real.rpow_nonneg (by linarith [hlam k]) _) (sq_nonneg _)
    · intro k₀ hk₀ heq
      have hfilter : k₀ ∈ S.filter (fun k => lam k ≤ Λ) :=
        Finset.mem_filter.mpr ⟨hk₀, heq.le⟩
      dsimp only
      rw [Finset.sum_eq_single_of_mem k₀ hfilter (by intro k _ hk; simp [hk]),
        Finset.sum_eq_single_of_mem k₀ hk₀ (by intro k _ hk; simp [hk])]
      simpa [heq] using split (1 + Λ) (by linarith)
  · intro d p s n hd hp hs hn
    let t : ℝ := d * (1 / 2 - 1 / p)
    change ((1 + n ^ 2) ^ (t - s)) ^ (1 / 2 : ℝ) ≤
      2 ^ ((t - s) / 2) * n ^ (t - s)
    have hn0 : 0 ≤ n := by linarith
    have ht : 0 ≤ t := mul_nonneg hd
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp))
    have hbase : 1 + n ^ 2 ≤ 2 * n ^ 2 := by
      have hsq : 1 ≤ n ^ 2 := by nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hn)]
      linarith
    have hpow : (n ^ 2) ^ ((t - s) / 2) = n ^ (t - s) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hn0]
      congr 1
      ring
    rw [← Real.rpow_mul (by positivity), ← div_eq_mul_one_div]
    calc
      _ ≤ (2 * n ^ 2) ^ ((t - s) / 2) :=
        Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ = _ := by rw [Real.mul_rpow (by norm_num) (sq_nonneg n), hpow]
