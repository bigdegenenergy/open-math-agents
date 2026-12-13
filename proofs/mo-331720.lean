import OMAStatements.S_mo_331720
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt

open OMA.S_mo_331720
open ArithmeticFunction

namespace OMA.P_mo_331720

theorem twist_norm (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ = 1 := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hc, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im, Complex.log_im]

theorem higher_power {n : ℕ} (hn : ¬ n.Prime) (h : IsPrimePow n) :
    n.minFac.Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ n.minFac ^ k = n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 h
  rw [hp.pow_minFac hk.ne']
  refine ⟨hp, k, ?_, rfl⟩
  by_contra hlt
  have he : k = 1 := by omega
  exact hn (by simpa [he] using hp)

theorem untwisted (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  let s := (Finset.Icc 1 N).filter (fun n => ¬ n.Prime)
  let u := s.filter IsPrimePow
  let v := Finset.Icc 1 N.sqrt
  have hu : ∀ n ∈ u, n ≤ N ∧ n.minFac.Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ n.minFac ^ k = n := by
    intro n hn
    obtain ⟨hs, hpow⟩ := Finset.mem_filter.mp hn
    obtain ⟨hi, hnp⟩ := Finset.mem_filter.mp hs
    exact ⟨(Finset.mem_Icc.mp hi).2, higher_power hnp hpow⟩
  have hmaps : ∀ n ∈ u, n.minFac ∈ v := by
    intro n hn
    obtain ⟨hle, hp, k, hk, he⟩ := hu n hn
    exact Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt'.mpr
      ((Nat.pow_le_pow_right hp.pos hk).trans (he.le.trans hle))⟩
  have hfilter : (∑ n ∈ u, Λ n) = ∑ n ∈ s, Λ n :=
    Finset.sum_filter_of_ne fun _ _ h => vonMangoldt_ne_zero_iff.mp h
  change (∑ n ∈ s, Λ n) ≤ _
  rw [← hfilter, ← Finset.sum_fiberwise_of_maps_to hmaps (fun n => Λ n)]
  have hfiber (p : ℕ) (hp : p ∈ v) :
      (∑ n ∈ u.filter (fun n => n.minFac = p), Λ n) ≤ Real.log (N : ℝ) := by
    have hp0 : 0 < p := (Finset.mem_Icc.mp hp).1
    have hpow0 : p ^ Nat.log p N ≠ 0 := pow_ne_zero _ hp0.ne'
    calc
      _ ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, Λ n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨hnu, hnp⟩ := Finset.mem_filter.mp hn
          obtain ⟨hle, hprime, k, _, he⟩ := hu n hnu
          rw [hnp] at hprime he
          have hk := Nat.le_log_of_pow_le hprime.one_lt (he.le.trans hle)
          exact Nat.mem_divisors.mpr ⟨he ▸ pow_dvd_pow p hk, hpow0⟩
        · intro n _ _
          exact vonMangoldt_nonneg
      _ = Real.log (↑(p ^ Nat.log p N) : ℝ) := vonMangoldt_sum
      _ ≤ Real.log (N : ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast Nat.pos_of_ne_zero hpow0
        · exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
  calc
    _ ≤ ∑ _p ∈ v, Real.log (N : ℝ) := Finset.sum_le_sum hfiber
    _ = (N.sqrt : ℝ) * Real.log (N : ℝ) := by simp [v, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg N)
      have hsquare : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_sqrt'.mp (le_refl N.sqrt)
      simpa only [Real.sqrt_sq (Nat.cast_nonneg N.sqrt)] using Real.sqrt_le_sqrt hsquare

end OMA.P_mo_331720

open OMA.P_mo_331720

theorem OMA.solution : type_of% @OMA.S_mo_331720.main := by
  have htwist (N : ℕ) (t : ℝ) :
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
          (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    rw [norm_mul, twist_norm n hn0 t, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact ⟨htwist, untwisted, fun N t hN => (htwist N t).trans (untwisted N hN)⟩
