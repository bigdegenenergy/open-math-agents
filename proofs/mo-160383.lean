import OMAStatements.S_mo_160383

open Filter Real
open scoped Topology

namespace OMA.P_mo_160383

open OMA.S_mo_160383

private theorem invNatLimit :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem logSuccLimit :
    Tendsto (fun n : ℕ => log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ((tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp h).congr ?_
  intro n
  dsimp
  rw [pow_one, one_mul, add_neg_cancel_right]

private theorem errorLimit {e : ℕ → ℝ} {m : ℕ → ℕ} {C D : ℝ}
    (hm : ∀ n, m n ≤ n) (hD : 0 ≤ D)
    (he : ∀ j, |e j| ≤ C + D * log ((j : ℝ) + 1)) :
    Tendsto (fun n : ℕ => e (m n) / n) atTop (𝓝 0) := by
  have hC : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using invNatLimit.const_mul C
  have hu : Tendsto (fun n : ℕ => (C + D * log ((n : ℝ) + 1)) / n) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      hC.add (logSuccLimit.const_mul D)
  refine squeeze_zero_norm ?_ hu
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (he _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hD) C)
  exact log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ (hm n))

private theorem indexLe (θ : ℝ) (hθ : θ ≤ 1) (n : ℕ) : index n θ ≤ n := by
  unfold index
  rw [← Nat.lt_succ_iff, Nat.floor_lt' (Nat.succ_ne_zero n)]
  have h : (n : ℝ) * θ ≤ (n : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg n)
  push_cast
  linarith

private theorem indexLimit (θ : ℝ) (hθ : 0 ≤ θ) :
    Tendsto (fun n : ℕ => (index n θ : ℝ) / n) atTop (𝓝 θ) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ invNatLimit
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow := Nat.lt_floor_add_one ((n : ℝ) * θ + 1 / 2)
  have hhigh := Nat.floor_le (show 0 ≤ (n : ℝ) * θ + 1 / 2 by positivity)
  rw [Real.dist_eq, abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
  change θ ≤ (index n θ : ℝ) / n + (n : ℝ)⁻¹ ∧ _
  rw [← one_div]
  constructor
  · rw [← add_div, le_div_iff₀ hn']
    unfold index
    linarith
  · have h : 1 / (n : ℝ) + θ = (1 + θ * n) / n := by
      field_simp
    rw [h, div_le_div_iff_of_pos_right hn']
    unfold index
    linarith

private noncomputable def facError (n : ℕ) : ℝ :=
  log (n.factorial : ℝ) - ((n : ℝ) * log n - n)

private theorem facErrorBound (n : ℕ) : |facError n| ≤ 1 + (1 / 2) * log ((n : ℝ) + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [facError]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := (zero_lt_one.trans_le hnR).ne'
  have hLog := log_nonneg hnR
  have hFormula := Stirling.log_stirlingSeq_formula n
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0,
    log_div hn0 (exp_ne_zero _), log_exp, mul_sub, mul_one] at hFormula
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hLower := Stirling.log_stirlingSeq_bounded_by_constant k
  have hUpper := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  change log (Stirling.stirlingSeq (k + 1)) ≤ log (Stirling.stirlingSeq 1) at hUpper
  rw [Stirling.stirlingSeq_one, log_div (exp_ne_zero _) (by positivity),
    log_exp, log_sqrt (by norm_num)] at hUpper
  norm_num at hLower
  have hNext : log ((k + 1 : ℕ) : ℝ) ≤ log (((k + 1 : ℕ) : ℝ) + 1) :=
    log_le_log (by positivity) (by linarith)
  unfold facError
  rw [abs_of_nonneg (by linarith only [hFormula, hLower, hLog])]
  linarith only [hFormula, hUpper, hNext]

private noncomputable def scaledFactorial (n m : ℕ) : ℝ :=
  (log (m.factorial : ℝ) - (m : ℝ) * log n) / n

private theorem scaledFactorialLimit {m : ℕ → ℕ} {x : ℝ} (hm : ∀ n, m n ≤ n)
    (hx : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => scaledFactorial n (m n)) atTop (𝓝 (x * log x - x)) := by
  have hCont := (continuous_mul_log.continuousAt (x := x).tendsto.comp hx).sub hx
  have hErr := errorLimit hm (by norm_num : (0 : ℝ) ≤ 1 / 2) facErrorBound
  refine (add_zero (x * log x - x) ▸ hCont.add hErr).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  change (m n : ℝ) / n * log ((m n : ℝ) / n) - (m n : ℝ) / n +
    facError (m n) / n = scaledFactorial n (m n)
  rcases eq_or_ne (m n) 0 with h | h
  · simp [h, facError, scaledFactorial]
  have hm0 : (m n : ℝ) ≠ 0 := by exact_mod_cast h
  rw [log_div hm0 hn0]
  unfold facError scaledFactorial
  ring

private noncomputable def gammaError (n : ℕ) : ℝ :=
  log (Gamma ((n : ℝ) / 2 + 1)) - log (n.factorial : ℝ) / 2 + (n : ℝ) / 2 * log 2

private theorem logFactorialSucc (n : ℕ) :
    log ((n + 1).factorial : ℝ) = log ((n : ℝ) + 1) + log (n.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]

private theorem gammaErrorStep (n : ℕ) :
    gammaError (n + 2) = gammaError n + (log ((n : ℝ) + 2) - log ((n : ℝ) + 1)) / 2 := by
  have harg : ((n + 2 : ℕ) : ℝ) / 2 + 1 = ((n : ℝ) / 2 + 1) + 1 := by push_cast; ring
  have hpos : 0 < (n : ℝ) / 2 + 1 := by positivity
  unfold gammaError
  rw [harg, Gamma_add_one hpos.ne', log_mul hpos.ne' (Gamma_pos_of_pos hpos).ne',
    logFactorialSucc (n + 1), logFactorialSucc n]
  have harg' : (n : ℝ) / 2 + 1 = ((n : ℝ) + 2) / 2 := by ring
  rw [harg', log_div (by positivity) (by norm_num)]
  push_cast
  have hcast : (n : ℝ) + 1 + 1 = n + 2 := by ring
  rw [hcast]
  ring

/-- The two-step increments are bounded by differences of successive log terms. -/
private theorem gammaErrorBound (n : ℕ) :
    |gammaError n| ≤ |gammaError 1| + (1 / 2) * log ((n : ℝ) + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gammaError, Gamma_one]
  | one =>
    norm_num only [Nat.cast_one]
    exact le_add_of_nonneg_right (by positivity)
  | more n ih _ =>
    have hmono : log ((n : ℝ) + 1) ≤ log ((n : ℝ) + 2) :=
      log_le_log (by positivity) (by linarith)
    have hmono' : log ((n : ℝ) + 2) ≤ log (((n + 2 : ℕ) : ℝ) + 1) := by
      apply log_le_log (by positivity)
      push_cast
      linarith
    rw [gammaErrorStep]
    refine (abs_add_le _ _).trans ?_
    have hd : 0 ≤ (log ((n : ℝ) + 2) - log ((n : ℝ) + 1)) / 2 := by linarith only [hmono]
    rw [abs_of_nonneg hd]
    linarith only [ih, hmono']

private theorem chooseLog (n k : ℕ) (hk : k ≤ n) :
    log (n.choose k : ℝ) = log (n.factorial : ℝ) - log (k.factorial : ℝ) -
      log ((n - k).factorial : ℝ) := by
  rw [Nat.cast_choose ℝ hk, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

private theorem unitBallLog (n : ℕ) :
    log (unitBallVolume n) = (n : ℝ) / 2 * log (2 * π) -
      log (n.factorial : ℝ) / 2 - gammaError n := by
  have h : 0 < (n : ℝ) / 2 + 1 := by positivity
  unfold unitBallVolume gammaError
  rw [log_div (by positivity) (Gamma_pos_of_pos h).ne', log_pow, log_sqrt pi_nonneg,
    log_mul (by norm_num) pi_ne_zero]
  ring

private theorem chooseScaled (n k : ℕ) (hk : k ≤ n) :
    log (n.choose k : ℝ) / n =
      scaledFactorial n n - scaledFactorial n k - scaledFactorial n (n - k) := by
  rw [chooseLog n k hk]
  unfold scaledFactorial
  rw [Nat.cast_sub hk]
  ring

private theorem cubeScaled (A : ℝ) (hA : 0 < A) (n k : ℕ) (hk : k ≤ n) :
    log (cubeVolume A n k) / n = log (n.choose k : ℝ) / n +
      ((k : ℝ) / n) * log (2 * A) := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [cubeVolume, log_mul hc.ne' (by positivity), log_pow]
  ring

private theorem ballScaled (lam : ℝ) (hlam : 0 < lam) (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    log (ballVolume lam n k) / n = log (n.choose k : ℝ) / n +
      ((k : ℝ) / n) / 2 * log (2 * π * lam) -
      (scaledFactorial n n - scaledFactorial n (n - k)) / 2 -
      gammaError n / n + gammaError (n - k) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hv (m : ℕ) : 0 < unitBallVolume m := by
    unfold unitBallVolume
    exact div_pos (by positivity) (Gamma_pos_of_pos (by positivity))
  rw [ballVolume, log_mul (mul_pos hc (div_pos (hv _) (hv _))).ne' (by positivity),
    log_mul hc.ne' (div_pos (hv _) (hv _)).ne', log_div (hv _).ne' (hv _).ne',
    unitBallLog, unitBallLog, log_pow, log_sqrt (by positivity),
    log_mul hlam.ne' hn'.ne', log_mul (by positivity : (2 * π : ℝ) ≠ 0) hlam.ne']
  unfold scaledFactorial
  rw [Nat.cast_sub hk]
  ring

theorem solutionAux : type_of% @OMA.S_mo_160383.main := by
  intro A lam θ hA hlam hθ₀ hθ₁
  let k : ℕ → ℕ := fun n => index n θ
  let j : ℕ → ℕ := fun n => n - k n
  have hk : ∀ n, k n ≤ n := indexLe θ hθ₁
  have hj : ∀ n, j n ≤ n := fun n => Nat.sub_le n (k n)
  have hkLim : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 θ) := indexLimit θ hθ₀
  have hid : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (div_self (by exact_mod_cast Nat.ne_of_gt hn)).symm
  have hjLim : Tendsto (fun n : ℕ => (j n : ℝ) / n) atTop (𝓝 (1 - θ)) := by
    apply (hid.sub hkLim).congr
    intro n
    dsimp [j]
    rw [Nat.cast_sub (hk n), sub_div]
  have hFacId : Tendsto (fun n : ℕ => scaledFactorial n n) atTop (𝓝 (-1)) := by
    simpa using scaledFactorialLimit (fun n => le_rfl (a := n)) hid
  have hFacK := scaledFactorialLimit hk hkLim
  have hFacJ := scaledFactorialLimit hj hjLim
  have hChoose : Tendsto (fun n : ℕ => log (n.choose (k n) : ℝ) / n) atTop (𝓝 (entropy θ)) := by
    have h := ((hFacId.sub hFacK).sub hFacJ).congr (fun n => (chooseScaled n (k n) (hk n)).symm)
    convert h using 1
    congr 1
    unfold entropy
    ring
  constructor
  · exact (hChoose.add (hkLim.mul_const _)).congr (fun n => (cubeScaled A hA n (k n) (hk n)).symm)
  · have hGammaId := errorLimit (fun n : ℕ => le_rfl (a := n))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) gammaErrorBound
    have hGammaJ := errorLimit hj (by norm_num : (0 : ℝ) ≤ 1 / 2) gammaErrorBound
    have h := (((hChoose.add ((hkLim.div_const 2).mul_const (log (2 * π * lam)))).sub
      ((hFacId.sub hFacJ).div_const 2)).sub hGammaId).add hGammaJ
    have h' := h.congr' (show ∀ᶠ n : ℕ in atTop, _ from by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact (ballScaled lam hlam n (k n) hn (hk n)).symm)
    convert h' using 1
    congr 1
    have hLog : log (2 * π * exp 1 * lam) = log (2 * π * lam) + 1 := by
      rw [show 2 * π * exp 1 * lam = (2 * π * lam) * exp 1 by ring,
        log_mul (by positivity) (exp_ne_zero _), log_exp]
    rw [hLog]
    ring

end OMA.P_mo_160383

theorem OMA.solution : type_of% @OMA.S_mo_160383.main :=
  OMA.P_mo_160383.solutionAux
