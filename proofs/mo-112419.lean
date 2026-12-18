import OMAStatements.S_mo_112419

open OMA.S_mo_112419

namespace OMA.P_mo_112419

lemma lambert (x : ℝ) (hx : |x| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) =
      x / (1 - x) ^ 2 := by
  have hx' : ‖x‖ < 1 := hx
  let f : ℕ+ × ℕ+ → ℝ := fun p ↦ (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))
  have hf : Summable f := by
    have hb := (summable_prod_mul_pow 1 hx').prod_symm
    apply Summable.of_norm_bounded hb.norm
    intro p
    have ht : (Nat.totient p.1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_le (p.1 : ℕ)
    simpa [f, pow_one, Nat.mul_comm (p.2 : ℕ) (p.1 : ℕ)] using
      mul_le_mul_of_nonneg_right ht (norm_nonneg (x ^ ((p.1 : ℕ) * (p.2 : ℕ))))
  have hrow (n : ℕ+) :
      (∑' m : ℕ+, f (n, m)) =
        (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) := by
    have hn : ‖x ^ (n : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx' (NeZero.ne _)
    simp only [f, pow_mul]
    rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ (Nat.totient n : ℝ) * (x ^ (n : ℕ)) ^ m)]
    simp_rw [pow_succ', ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hn, div_eq_mul_inv]
  have hs : Summable (fun p ↦ f (sigmaAntidiagonalEquivProd p)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  have hgroup (n : ℕ+) :
      (∑' p : (n : ℕ).divisorsAntidiagonal, f (sigmaAntidiagonalEquivProd ⟨n, p⟩)) =
        ((n : ℕ) : ℝ) * x ^ (n : ℕ) := by
    calc
      _ = ∑ p ∈ (n : ℕ).divisorsAntidiagonal, (Nat.totient p.1 : ℝ) * x ^ (p.1 * p.2) := by
        rw [tsum_fintype, Finset.univ_eq_attach,
          ← (n : ℕ).divisorsAntidiagonal.sum_attach
            (fun p : ℕ × ℕ ↦ (Nat.totient p.1 : ℝ) * x ^ (p.1 * p.2))]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      _ = ∑ d ∈ (n : ℕ).divisors, (Nat.totient d : ℝ) * x ^ (n : ℕ) := by
        rw [Nat.sum_divisorsAntidiagonal (fun a b ↦ (Nat.totient a : ℝ) * x ^ (a * b))]
        exact Finset.sum_congr rfl fun d hd ↦ by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
  calc
    _ = ∑' p : ℕ+ × ℕ+, f p := by rw [hf.tsum_prod]; exact tsum_congr fun n ↦ (hrow n).symm
    _ = ∑' n : ℕ+, ((n : ℕ) : ℝ) * x ^ (n : ℕ) := by
      rw [← sigmaAntidiagonalEquivProd.tsum_eq f, hs.tsum_sigma]
      exact tsum_congr hgroup
    _ = _ := by
      have h := hasSum_coe_mul_geometric_of_norm_lt_one hx'
      simpa only [← tsum_zero_pnat_eq_tsum_nat h.summable, Nat.cast_zero, zero_mul, zero_add]
        using h.tsum_eq

end OMA.P_mo_112419

theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  refine ⟨OMA.P_mo_112419.lambert, ?_⟩
  calc
    _ = ∑' n : ℕ+, (Nat.totient n : ℝ) * ((2 : ℝ)⁻¹) ^ (n : ℕ) /
        (1 - ((2 : ℝ)⁻¹) ^ (n : ℕ)) := by
      apply tsum_congr
      intro n
      have hpow : (2 : ℝ) ^ (n : ℕ) ≠ 0 := by positivity
      have hsub : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (NeZero.ne _)).ne'
      rw [inv_pow]
      field_simp
      <;> ring
    _ = _ := (OMA.P_mo_112419.lambert (2 : ℝ)⁻¹ (by norm_num)).trans (by norm_num)
