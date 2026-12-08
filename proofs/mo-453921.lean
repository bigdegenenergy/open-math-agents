import OMAStatements.S_mo_453921

open OMA.S_mo_453921
open Complex MeasureTheory Filter Set intervalIntegral Asymptotics

namespace OMA.P_mo_453921

noncomputable def J (a w : ℂ) (l r : ℝ) : ℂ :=
  ∫ x in l..r, exp (a * x) * (x : ℂ) ^ (w - 1)

noncomputable def B (a w : ℂ) (l r : ℝ) : ℂ :=
  exp (a * r) * (r : ℂ) ^ w - exp (a * l) * (l : ℂ) ^ w

lemma ibp (a w : ℂ) (l r : ℝ) (hl : 0 < l) (hr : l ≤ r) (hw : w ≠ 0) :
    w * J a w l r = B a w l r - a * J a (w+1) l r := by
  have hx : ∀ x ∈ Set.uIcc l r, 0 < x := by
    rw [uIcc_of_le hr]
    exact fun x h => hl.trans_le h.1
  have hc (z : ℂ) : ContinuousOn (fun x : ℝ => (x : ℂ) ^ z) (Set.uIcc l r) :=
    fun x h => (continuousAt_ofReal_cpow_const x z (Or.inr (hx x h).ne')).continuousWithinAt
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => exp (a * y)) (a * exp (a*x)) x := by
    simpa [mul_comm] using (((hasDerivAt_id x).ofReal_comp).const_mul a).cexp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hd x) (fun x h => hasDerivAt_ofReal_cpow_const (hx x h).ne' hw)
    ((continuous_const.mul (by fun_prop : Continuous (fun x : ℝ => exp (a*x)))).intervalIntegrable _ _)
    ((continuousOn_const.mul (hc (w-1))).intervalIntegrable)
  have hleft : (∫ x in l..r, exp (a*x) * (w * (x:ℂ)^(w-1))) = w * J a w l r := by
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro x _
    dsimp only
    ring
  have hright : (∫ x in l..r, (a*exp (a*x)) * (x:ℂ)^w) = a * J a (w+1) l r := by
    unfold J
    rw [add_sub_cancel_right, ← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro x _
    dsimp only
    ring
  change (∫ x in l..r, exp (a*x) * (w * (x:ℂ)^(w-1))) = B a w l r -
      (∫ x in l..r, (a*exp (a*x)) * (x:ℂ)^w) at h
  rw [hleft, hright] at h
  exact h

lemma F_eq (σ α t : ℝ) :
    F σ α (σ + (t : ℂ) * I) =
      J ((2 * Real.pi * α : ℝ) * I) ((t : ℂ)*I) 1 3 +
      J ((2 * Real.pi * α : ℝ) * I) ((t : ℂ)*I) 2 6 := by
  unfold F J
  dsimp
  congr 1 <;> apply integral_congr <;> intro x hx
  all_goals
    have hx0 : 0 < x := by
      rw [uIcc_of_le (by norm_num)] at hx
      linarith [hx.1]
    dsimp only
    rw [Complex.ofReal_cpow hx0.le]
    have hpow : (x : ℂ)^((-σ:ℝ):ℂ) * (x : ℂ)^(σ+(t:ℂ)*I-1) =
        (x : ℂ)^((t:ℂ)*I-1) := by
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne')]
      congr 1
      push_cast
      ring
    calc
      _ = exp (((2 * Real.pi * α * x : ℝ) : ℂ) * I) *
          ((x : ℂ)^((-σ:ℝ):ℂ) * (x : ℂ)^(σ+(t:ℂ)*I-1)) := by ring
      _ = _ := by rw [hpow]; congr 1; push_cast; ring

lemma power_norm (t x : ℝ) (hx : 0 < x) :
    ‖(x : ℂ) ^ ((t : ℂ)*I)‖ = 1 := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma power_add (t : ℝ) (ht : (2 : ℂ)^((t : ℂ)*I) = 1) :
    (6 : ℂ)^((t : ℂ)*I) = (3 : ℂ)^((t : ℂ)*I) := by
  have h := Complex.mul_cpow_ofReal_nonneg (a := (2:ℝ)) (b := (3:ℝ)) (by norm_num) (by norm_num) ((t : ℂ)*I)
  norm_num at h
  rw [h, ht, one_mul]

lemma exp_norm (a : ℂ) (ha : a.re = 0) (x : ℝ) :
    ‖exp (a*x)‖ = 1 := by
  simp [norm_exp, mul_re, ha]

lemma J_bound (a : ℂ) (ha : a.re = 0) (t l r : ℝ) (hl : 0 < l) (hr : l ≤ r) :
    ‖J a (((t:ℂ)*I)+1+1) l r‖ ≤ r * (r-l) := by
  unfold J
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := r) ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  · intro x hx
    rw [uIoc_of_le hr] at hx
    rw [norm_mul, exp_norm a ha, one_mul, norm_cpow_eq_rpow_re_of_pos (hl.trans hx.1)]
    simpa using hx.2

lemma B_bound (a : ℂ) (ha : a.re = 0) (t l r : ℝ) (hl : 0 < l) (hr : l ≤ r) :
    ‖B a (((t:ℂ)*I)+1) l r‖ ≤ r+l := by
  unfold B
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul, norm_mul, exp_norm a ha, exp_norm a ha, one_mul, one_mul,
    norm_cpow_eq_rpow_re_of_pos hl, norm_cpow_eq_rpow_re_of_pos (hl.trans_le hr)]
  simp

lemma phase (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (x : ℂ)^(((-(2*Real.pi*(n:ℝ))/Real.log 2 : ℝ):ℂ)*I) =
    exp (((Real.log x * (-(2*Real.pi)/Real.log 2) : ℝ) : ℂ) * I) ^ n := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, ← exp_nat_mul]
  congr 1
  push_cast
  ring

noncomputable def z : ℂ := exp (((Real.log 3 * (-(2*Real.pi)/Real.log 2) : ℝ) : ℂ) * I)

lemma z_norm : ‖z‖ = 1 := by
  unfold z
  rw [norm_exp, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  simp

lemma z_ne : z ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h
  have he := congrArg Complex.im hm
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im, I_re, I_im,
    show (2 : ℂ).re = 2 from rfl, show (2 : ℂ).im = 0 from rfl,
    mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at he
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := Real.pi_pos
  have h3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_pow 2 2
    norm_num at h
    rw [← h]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have he' : -(Real.log 3) = (m:ℝ) * Real.log 2 := by
    have he'': Real.log 3 * (-(2*Real.pi)) = (m:ℝ)*(2*Real.pi)*Real.log 2 := (div_eq_iff h2.ne').mp (by simpa only [mul_div_assoc] using he)
    have he''' : (2 * Real.pi) * (-(Real.log 3) - (m:ℝ)*Real.log 2) = 0 := by linear_combination he''
    exact sub_eq_zero.mp ((mul_eq_zero.mp he''').resolve_left (by positivity))
  have hm1 : (m:ℝ) < -1 := by
    by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_right hc h2.le]
  have hm2 : -2 < (m:ℝ) := by
    by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_right hc h2.le]
  have h1 : m < -1 := by exact_mod_cast hm1
  have h2' : -2 < m := by exact_mod_cast hm2
  omega

lemma good : ∃ᶠ n : ℕ in atTop, 6 < n ∧ ‖z-1‖ / 2 ≤ ‖z^n-1‖ := by
  rw [frequently_atTop']
  intro N
  let n := max 6 N + 1
  have hn : N < n := by dsimp [n]; omega
  have hn6 : 6 < n := by dsimp [n]; omega
  by_cases h : ‖z-1‖ / 2 ≤ ‖z^n-1‖
  · exact ⟨n, hn, hn6, h⟩
  refine ⟨n+1, by omega, by omega, ?_⟩
  have hh := norm_sub_le (z^(n+1)-1) (z^n-1)
  have e : z^(n+1)-1-(z^n-1) = z^n*(z-1) := by rw [pow_succ]; ring
  rw [e, norm_mul, norm_pow, z_norm, one_pow, one_mul] at hh
  linarith

lemma two_phase (n : ℕ) :
    (2 : ℂ)^(((-(2*Real.pi*(n:ℝ))/Real.log 2 : ℝ):ℂ)*I) = 1 := by
  rw [← Complex.ofReal_ofNat, phase n 2 (by norm_num)]
  have h : Real.log 2 * (-(2*Real.pi)/Real.log 2) = -(2*Real.pi) := by
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  rw [h]
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  simp

lemma exp_endpoints :
    exp ((Real.pi : ℂ)*I*1) = -1 ∧ exp ((Real.pi : ℂ)*I*3) = -1 ∧
    exp ((Real.pi : ℂ)*I*2) = 1 ∧ exp ((Real.pi : ℂ)*I*6) = 1 := by
  have h (n : ℕ) : exp ((Real.pi : ℂ)*I*n) = (-1:ℂ)^n := by
    rw [mul_comm _ (n:ℂ), Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  exact ⟨by simpa using h 1, by simpa using (h 3).trans (by norm_num),
    by simpa using (h 2).trans (by norm_num), by simpa using (h 6).trans (by norm_num)⟩

lemma twisted (t : ℝ) (ht : t ≠ 0) (h2 : (2:ℂ)^((t:ℂ)*I)=1) :
    ‖J ((Real.pi:ℂ)*I) ((t:ℂ)*I) 1 3 + J ((Real.pi:ℂ)*I) ((t:ℂ)*I) 2 6‖ * |t|^2
      ≤ (12 + Real.pi * 30) * Real.pi := by
  let a : ℂ := (Real.pi:ℂ)*I
  let w : ℂ := (t:ℂ)*I
  have ha : a.re = 0 := by simp [a, mul_re]
  have han : ‖a‖ = Real.pi := by simp [a, abs_of_pos Real.pi_pos]
  have hwn : ‖w‖ = |t| := by simp [w]
  have hw : w ≠ 0 := by simp [w, ht]
  have hw1 : w+1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [w, mul_re] at this
  have hn1 : |t| ≤ ‖w+1‖ := by simpa [w, mul_im] using Complex.abs_im_le_norm (w+1)
  have hb : B a w 1 3 + B a w 2 6 = 0 := by
    obtain ⟨h1,h3,h2',h6⟩ := exp_endpoints
    unfold B
    push_cast
    change exp (a*3)* (3:ℂ)^w - exp (a*1)*(1:ℂ)^w + (exp (a*6)*(6:ℂ)^w-exp (a*2)*(2:ℂ)^w) = 0
    rw [show exp (a*3) = -1 from h3, show exp (a*1) = -1 from h1,
      show exp (a*6) = 1 from h6, show exp (a*2) = 1 from h2', power_add t h2, h2, one_cpow]
    ring
  have hi := ibp a w 1 3 (by norm_num) (by norm_num) hw
  have hj := ibp a w 2 6 (by norm_num) (by norm_num) hw
  have hi' := ibp a (w+1) 1 3 (by norm_num) (by norm_num) hw1
  have hj' := ibp a (w+1) 2 6 (by norm_num) (by norm_num) hw1
  have hA : w*(J a w 1 3 + J a w 2 6) = -(a*(J a (w+1) 1 3 + J a (w+1) 2 6)) := by
    linear_combination hi + hj + hb
  have hB : (w+1)*(J a (w+1) 1 3 + J a (w+1) 2 6) =
      B a (w+1) 1 3 + B a (w+1) 2 6 - a*(J a (w+1+1) 1 3 + J a (w+1+1) 2 6) := by
    linear_combination hi' + hj'
  have hc := congrArg norm hA
  have hc' : |t| * ‖J a w 1 3 + J a w 2 6‖ = Real.pi * ‖J a (w+1) 1 3 + J a (w+1) 2 6‖ := by
    calc
      _ = ‖w‖ * ‖J a w 1 3 + J a w 2 6‖ := congrArg (fun x => x * ‖J a w 1 3 + J a w 2 6‖) hwn.symm
      _ = ‖w * (J a w 1 3 + J a w 2 6)‖ := (norm_mul _ _).symm
      _ = ‖-(a*(J a (w+1) 1 3 + J a (w+1) 2 6))‖ := hc
      _ = ‖a*(J a (w+1) 1 3 + J a (w+1) 2 6)‖ := norm_neg _
      _ = ‖a‖ * ‖J a (w+1) 1 3 + J a (w+1) 2 6‖ := norm_mul _ _
      _ = _ := congrArg (fun x => x * ‖J a (w+1) 1 3 + J a (w+1) 2 6‖) han
  have hd := congrArg norm hB
  rw [norm_mul] at hd
  have he := norm_sub_le (B a (w+1) 1 3 + B a (w+1) 2 6) (a*(J a (w+1+1) 1 3 + J a (w+1+1) 2 6))
  rw [← hd] at he
  have ha_norm : ‖a*(J a (w+1+1) 1 3 + J a (w+1+1) 2 6)‖ = Real.pi * ‖J a (w+1+1) 1 3 + J a (w+1+1) 2 6‖ := 
    (norm_mul _ _).trans (congrArg (fun x => x * ‖J a (w+1+1) 1 3 + J a (w+1+1) 2 6‖) han)
  rw [ha_norm] at he
  have hB1 := B_bound a ha t 1 3 (by norm_num) (by norm_num)
  have hB2 := B_bound a ha t 2 6 (by norm_num) (by norm_num)
  have hJ1 := J_bound a ha t 1 3 (by norm_num) (by norm_num)
  have hJ2 := J_bound a ha t 2 6 (by norm_num) (by norm_num)
  have hBsum := norm_add_le (B a (w+1) 1 3) (B a (w+1) 2 6)
  have hJsum := norm_add_le (J a (w+1+1) 1 3) (J a (w+1+1) 2 6)
  change ‖B a (w+1) 1 3‖ ≤ _ at hB1
  change ‖B a (w+1) 2 6‖ ≤ _ at hB2
  change ‖J a (w+1+1) 1 3‖ ≤ _ at hJ1
  change ‖J a (w+1+1) 2 6‖ ≤ _ at hJ2
  norm_num at hB1 hB2 hJ1 hJ2
  have hD : |t| * ‖J a (w+1) 1 3 + J a (w+1) 2 6‖ ≤ 12+Real.pi*30 :=
    calc
      _ ≤ ‖w+1‖ * ‖J a (w+1) 1 3 + J a (w+1) 2 6‖ := mul_le_mul_of_nonneg_right hn1 (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show ‖J a (w+1+1) 1 3 + J a (w+1+1) 2 6‖ ≤ 30 by linarith) Real.pi_pos.le]
  change ‖J a w 1 3 + J a w 2 6‖ * _ ≤ _
  calc
    _ = Real.pi * (|t| * ‖J a (w+1) 1 3 + J a (w+1) 2 6‖) := by linear_combination |t| * hc'
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hD Real.pi_pos.le]

lemma untwisted (t : ℝ) (ht : t ≠ 0) (h2 : (2:ℂ)^((t:ℂ)*I)=1) :
    |t| * ‖J 0 ((t:ℂ)*I) 1 3 + J 0 ((t:ℂ)*I) 2 6‖ = 2 * ‖(3:ℂ)^((t:ℂ)*I)-1‖ := by
  let w : ℂ := (t:ℂ)*I
  have hw : w ≠ 0 := by simp [w, ht]
  have hi := ibp 0 w 1 3 (by norm_num) (by norm_num) hw
  have hj := ibp 0 w 2 6 (by norm_num) (by norm_num) hw
  simp [B, power_add t h2, h2, w] at hi hj
  have h : w * (J 0 w 1 3 + J 0 w 2 6) = 2*((3:ℂ)^w-1) := by dsimp [w]; linear_combination hi + hj
  have hn := congrArg norm h
  simpa [norm_mul, w] using hn

end OMA.P_mo_453921

open OMA.P_mo_453921

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_453921.main := by
  intro σ
  obtain ⟨u, hu, hg⟩ := extraction_of_frequently_atTop good
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp
    have hp := Real.pi_pos
    have hl := Real.log_pos (show (1:ℝ)<2 by norm_num)
    have hl' := Real.log_two_lt_d9
    have hn : (6:ℝ) < u k := by exact_mod_cast (hg k).1
    apply (lt_div_iff₀ (by positivity)).2
    rw [← neg_div, neg_neg]
    apply (lt_div_iff₀ hl).2
    have h1 : Real.log 2 < 1 := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hp
    have h3 := mul_lt_mul_of_pos_left hn hp
    nlinarith
  · have hl := Real.log_pos (show (1:ℝ)<2 by norm_num)
    have hh : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
    refine (hh.const_mul_atTop (show 0 < 2 / Real.log 2 by positivity)).congr ?_
    intro k
    dsimp
    field_simp [hl.ne', Real.pi_ne_zero]
    <;> ring
  · apply isBigO_iff.mpr
    refine ⟨(12+Real.pi*30)*Real.pi, Eventually.of_forall fun k => ?_⟩
    dsimp
    let t : ℝ := -(2*Real.pi*(u k:ℝ))/Real.log 2
    have ht : t ≠ 0 := by
      have hn : (0:ℝ) < u k := by exact_mod_cast (show 0 < u k by have := (hg k).1; omega)
      have hl := Real.log_pos (show (1:ℝ)<2 by norm_num)
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn.ne')) hl.ne'
    change ‖F σ (1/2) (σ+(t:ℂ)*I)‖ ≤ (12+Real.pi*30)*Real.pi * |(|t|^2)⁻¹|
    rw [F_eq]
    have ha : ((2*Real.pi*(1/2) : ℝ):ℂ)*I = (Real.pi:ℂ)*I := by push_cast; ring
    rw [ha]
    have h := twisted t ht (two_phase (u k))
    rw [abs_of_nonneg (by positivity)]
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < |t|^2)).mpr h
  · apply isBigO_iff.mpr
    refine ⟨‖z-1‖⁻¹, Eventually.of_forall fun k => ?_⟩
    dsimp
    let t : ℝ := -(2*Real.pi*(u k:ℝ))/Real.log 2
    have ht : t ≠ 0 := by
      have hn : (0:ℝ) < u k := by exact_mod_cast (show 0 < u k by have := (hg k).1; omega)
      have hl := Real.log_pos (show (1:ℝ)<2 by norm_num)
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hn.ne')) hl.ne'
    have hz : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr z_ne)
    change |(|t|)⁻¹| ≤ _ * ‖F σ 0 (σ+(t:ℂ)*I)‖
    rw [F_eq]
    simp only [mul_zero, ofReal_zero, zero_mul]
    have h := untwisted t ht (two_phase (u k))
    have hp : (3:ℂ)^((t:ℂ)*I) = z^(u k) := by
      simpa [t,z] using phase (u k) 3 (by norm_num)
    rw [hp] at h
    have hh := (hg k).2
    rw [abs_of_nonneg (by positivity)]
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hz).2
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (abs_pos.mpr ht)).2
    rw [mul_comm _ |t|, h]
    linarith
