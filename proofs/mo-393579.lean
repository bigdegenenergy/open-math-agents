import OMAStatements.S_mo_393579

open OMA.S_mo_393579
open Real Filter Asymptotics Finset MeasureTheory Chebyshev
open ArithmeticFunction hiding log
open scoped Topology Interval

namespace OMA.P_mo_393579

theorem estimate (h : type_of% @OMA.S_mo_393579.main) :
    ∀ᶠ x : ℝ in atTop,
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / log x| ≤ x / log x ^ 3 := by
  obtain ⟨B, hB, h⟩ := h 3 (by norm_num)
  obtain ⟨X, hX⟩ := h 1 one_pos 1 one_pos
  have hsmall := (isLittleO_log_rpow_rpow_atTop B (s := 1 / 2) (by norm_num)).bound one_pos
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (exp 1), hsmall] with x hx hx2 hlog hs
  have hp : 0 < log x := log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    ← sqrt_eq_rpow] at hs
  have hb : 1 ≤ sqrt x * log x ^ (-B) := by
    rw [rpow_neg hp.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).2 (by simpa using hs)
  have hc : 1 ≤ log (log x) := by
    simpa using log_le_log (exp_pos 1) hlog
  have he := hX x hx {1} (by simpa using hc)
    (by simpa using hb) (fun _ => 0) (fun _ => x) (by simpa using hx2)
  simpa [err, count, Nat.mod_one, Nat.primesLE_card_eq_primeCounting, rpow_natCast] using he

theorem psi_bound (h : type_of% @OMA.S_mo_393579.main) :
    ∀ᶠ x : ℝ in atTop, psi x ≤ x - x / (16 * log x) := by
  have half : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have small := (isLittleO_log_rpow_rpow_atTop 2 (s := 1 / 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 64 by norm_num)
  filter_upwards [estimate h, half.eventually (estimate h),
    half.eventually (tendsto_log_atTop.eventually_ge_atTop (32 : ℝ)),
    eventually_ge_atTop (4 : ℝ), small] with x hx hh hl hx4 hs
  have hpos : 0 < x := by positivity
  have hp : 0 < log x := log_pos (by linarith)
  have hq : 0 < log (x / 2) := by linarith
  have hlx : log (x / 2) ≤ log x := log_le_log (by positivity) (by linarith)
  have h32 : 32 ≤ log x := hl.trans hlx
  have hupper : (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x ≤ x + x / (32 * log x) := by
    have hb := (abs_le.mp hx).2
    have hd : 32 * log x ≤ log x ^ 2 := by nlinarith
    calc
      _ ≤ (x / log x + x / log x ^ 3) * log x := by gcongr; linarith
      _ = x + x / log x ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have hlower : x / (4 * log x) ≤ (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := by
    have hb := (abs_le.mp hh).1
    have hsq : 2 ≤ log (x / 2) ^ 2 := by nlinarith
    have hc : x / (4 * log (x / 2)) ≤ (x / 2) / log (x / 2) - (x / 2) / log (x / 2) ^ 3 := by
      field_simp
      nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hsq)]
    exact le_trans (by gcongr) (hc.trans (by linarith))
  have hmono : Monotone (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) :=
    fun a b hab => by
      change (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ)
      exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono hab)
  have hi (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simp_rw [div_eq_mul_inv]
    exact (hmono.monotoneOn (Set.Icc a b)).integrableOn_isCompact isCompact_Icc |>.mul_continuousOn
      (show ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a b) from
        continuousOn_id.inv₀ fun t ht => (ha.trans_le ht.1).ne') isCompact_Icc
  have hsplit : (∫ t in 2..x / 2, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) +
      (∫ t in x / 2..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) =
      ∫ t in 2..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t :=
    intervalIntegral.integral_add_adjacent_intervals (hi _ _ (by norm_num) (by linarith))
      (hi _ _ (by positivity) (by linarith))
  have hnon : 0 ≤ ∫ t in 2..x / 2, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht => div_nonneg (by positivity) (by linarith [ht.1])
  have hint : x / (8 * log x) ≤ ∫ t in x / 2..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t := by
    have he := intervalIntegral.integral_mono_on (show x / 2 ≤ x by linarith)
      (intervalIntegrable_const (c := 1 / (4 * log x))) (hi _ _ (by positivity) (by linarith))
      (fun t ht => by
        calc
          _ = (x / (4 * log x)) / x := by field_simp
          _ ≤ _ := div_le_div₀ (by positivity) (hlower.trans (hmono ht.1))
            (by linarith [ht.1]) ht.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at he
    convert he using 1 <;> ring
  have ht := theta_eq_primeCounting_mul_log_sub_integral (show 2 ≤ x by linarith)
  rw [← hsplit] at ht
  have hs' : log x ^ 2 ≤ sqrt x / 64 := by
    rw [← sqrt_eq_rpow, rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sqrt_nonneg x)] at hs
    linarith
  have hd : psi x - theta x ≤ x / (32 * log x) := by
    have ha := (le_abs_self (psi x - theta x)).trans (abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x))
    have hsqrt := Real.sq_sqrt hpos.le
    have hm := mul_le_mul_of_nonneg_left hs' (sqrt_nonneg x)
    have hmul : sqrt x * (sqrt x / 64) = x / 64 := by
      rw [← mul_div_assoc, ← pow_two, hsqrt]
    rw [hmul] at hm
    apply ha.trans
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  linarith [show x / (8 * log x) = 4 * (x / (32 * log x)) by ring,
    show x / (16 * log x) = 2 * (x / (32 * log x)) by ring]


theorem weighted_lower (n : ℕ) (hn : 0 < n) :
    log n - 1 ≤ ∑ k ∈ Icc 0 n, (k : ℝ)⁻¹ * vonMangoldt k := by
  have fact (m : ℕ) : (∑ k ∈ Ioc 0 m, log (k : ℝ)) = log (m.factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← insert_Ioc_right_eq_Ioc_add_one (by omega : 0 ≤ m), sum_insert (by simp),
        ih, Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have hd (k : ℕ) (hk : k ∈ Ioc 0 n) :
      k.divisors = (Ioc 0 n).filter fun j => j ∣ k := by
    rw [mem_Ioc] at hk
    ext j
    rw [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hk.1, (Nat.le_of_dvd hk.1 h).trans hk.2⟩, h⟩
    · exact fun h => ⟨h.2, hk.1.ne'⟩
  have hsum : log (n.factorial : ℝ) ≤
      n * ∑ k ∈ Icc 0 n, (k : ℝ)⁻¹ * vonMangoldt k := by
    rw [← fact, ← add_sum_Ioc_eq_sum_Icc (f := fun k : ℕ => (k : ℝ)⁻¹ * vonMangoldt k) (Nat.zero_le n)]
    simp only [Nat.cast_zero, inv_zero, zero_mul, zero_add, mul_sum]
    calc
      _ = ∑ j ∈ Ioc 0 n, ((n / j : ℕ) : ℝ) * vonMangoldt j := by
        calc
          _ = ∑ k ∈ Ioc 0 n, ∑ j ∈ Ioc 0 n, if j ∣ k then vonMangoldt j else 0 := by
            refine sum_congr rfl fun k hk => ?_
            rw [← vonMangoldt_sum, hd k hk, sum_filter]
          _ = _ := by rw [sum_comm]; simp_rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        rw [← mul_assoc, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right Nat.cast_div_le vonMangoldt_nonneg
  have hs := Stirling.le_log_factorial_stirling hn.ne'
  have hl : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  have hp : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.two_le_pi])
  apply (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n by exact_mod_cast hn))
  nlinarith

theorem weighted_eq (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Icc 0 n, (k : ℝ)⁻¹ * vonMangoldt k) =
      (n : ℝ)⁻¹ * psi n + ∫ t in 2..n, psi t / t ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc 2 (n : ℝ)) := by
    have hi : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc 2 (n : ℝ)) :=
      (continuous_id.pow 2).continuousOn.inv₀
        fun t ht => pow_ne_zero 2 (ne_of_gt (show 0 < t by linarith [ht.1]))
    exact hi.neg
  nth_rw 1 [← Nat.floor_natCast (R := ℝ) n]
  rw [sum_mul_eq_sub_integral_mul₁ vonMangoldt
    (by simp) (by simp) (f := fun t : ℝ => t⁻¹) (b := (n : ℝ))]
  · simp_rw [← psi_eq_sum_Icc, ← intervalIntegral.integral_of_le hn', deriv_inv, neg_mul,
      intervalIntegral.integral_neg, sub_neg_eq_add, div_eq_mul_inv, mul_comm]
  · intro t ht
    exact differentiableAt_inv (by linarith [ht.1])
  · rw [deriv_inv']
    exact hc.integrableOn_Icc

theorem contradiction_of_bound (h : ∀ᶠ x : ℝ in atTop, psi x ≤ x - x / (16 * log x)) : False := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  let a : ℝ := max 2 M
  have ha : 2 ≤ a := le_max_left _ _
  have hb : M ≤ a := le_max_right _ _
  let C := ∫ t in 2..a, psi t / t ^ 2
  have hg : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hge : ∀ᶠ n : ℕ in atTop, a ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop a
  obtain ⟨n, hn, hlarge⟩ := (hge.and (hg.eventually_gt_atTop (16 * (C + 2 - log a) + log (log a)))).exists
  have hn' : 2 ≤ n := by exact_mod_cast ha.trans hn
  have hi (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun t => psi t / t ^ 2) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    simp_rw [div_eq_mul_inv]
    apply ((psi_mono.monotoneOn (Set.Icc u v)).integrableOn_isCompact isCompact_Icc).mul_continuousOn _ isCompact_Icc
    exact (continuous_id.pow 2).continuousOn.inv₀
      fun t ht => pow_ne_zero 2 (ne_of_gt (show 0 < t by linarith [ht.1]))
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a n := by
    apply ContinuousOn.intervalIntegrable
    fun_prop (disch := grind [Set.uIcc_of_le hn])
  have hlog : IntervalIntegrable (fun t : ℝ => t⁻¹ / log t) volume a n := by
    apply ContinuousOn.intervalIntegrable
    fun_prop (disch := grind [Set.uIcc_of_le hn, Real.log_pos])
  have hi' := intervalIntegral.integral_mono_on hn (hi _ _ ha hn)
    (hinv.sub (hlog.const_mul (1 / 16))) (fun t ht => by
      have hp : 0 < t := by linarith [ht.1]
      have hlogt : 0 < log t := log_pos (by linarith [ht.1])
      have hs := div_le_div_of_nonneg_right (hM t (hb.trans ht.1)) (sq_nonneg t)
      refine hs.trans_eq ?_
      change (t - t / (16 * log t)) / t ^ 2 = t⁻¹ - 1 / 16 * (t⁻¹ / log t)
      field_simp)
  rw [intervalIntegral.integral_sub hinv (hlog.const_mul _), intervalIntegral.integral_const_mul,
    integral_inv_of_pos (by linarith) (by linarith [ha.trans hn]),
    log_div (by positivity) (by linarith : a ≠ 0),
    integral_inv_div_log (by linarith) (by linarith [ha.trans hn])] at hi'
  have hw := weighted_lower n (by omega)
  rw [weighted_eq n hn', ← intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ (by norm_num) ha) (hi _ _ ha hn)] at hw
  have hψ : (n : ℝ)⁻¹ * psi n ≤ 1 := by
    have hh := hM n (hb.trans hn)
    have hp : 0 < (n : ℝ) := by linarith [ha.trans hn]
    rw [← div_eq_inv_mul, div_le_iff₀ hp, one_mul]
    exact hh.trans (sub_le_self _ (by positivity))
  change log (n : ℝ) - 1 ≤ (n : ℝ)⁻¹ * psi n + (C + _) at hw
  linarith

end OMA.P_mo_393579

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393579.main) := by
  intro h
  exact OMA.P_mo_393579.contradiction_of_bound (OMA.P_mo_393579.psi_bound h)
