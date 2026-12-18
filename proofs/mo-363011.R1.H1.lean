import OMAReductions.R_mo_363011_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/- Credit: @bigdegenenergy, for the bounded-denominator reduction and the two rational gaps. -/

private lemma exp_quartic_bound (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.exp x - (1 + x + x^2 / 2 + x^3 / 6 + x^4 / 24)| ≤ x^5 / 100 := by
  have h := Real.exp_bound (x := x) (n := 5) (by rwa [abs_of_nonneg hx]) (by decide)
  rw [abs_of_nonneg hx] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 1; ring_nf

private lemma omega_interval (w : ℝ) (hw : 0 < w) (he : w * Real.exp w = 1) :
    (0.56 : ℝ) < w ∧ w < 0.57 := by
  have hL : (0.56 : ℝ) * Real.exp 0.56 < 1 := by
    have h := (abs_le.mp (exp_quartic_bound 0.56 (by norm_num) (by norm_num))).2
    norm_num at h
    linarith
  have hU : (1 : ℝ) < 0.57 * Real.exp 0.57 := by
    have h := (abs_le.mp (exp_quartic_bound 0.57 (by norm_num) (by norm_num))).1
    norm_num at h
    linarith
  constructor
  · by_contra! hn
    have hm := mul_le_mul hn (Real.exp_le_exp.mpr hn) (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 0.56)
    rw [he] at hm
    linarith
  · by_contra! hn
    have hm := mul_le_mul hn (Real.exp_le_exp.mpr hn) (Real.exp_nonneg _) hw.le
    rw [he] at hm
    linarith

private lemma first_gap (w : ℝ) (ha : (0.56 : ℝ) < w) (hb : w < 0.57) :
    (2 : ℝ) / 5 < Real.exp (-(Real.pi * w) / 2) ∧
      Real.exp (-(Real.pi * w) / 2) < 3 / 7 := by
  have hL : (0.87 : ℝ) < Real.pi * w / 2 := by
    have h := mul_lt_mul Real.pi_gt_d2 ha.le (by norm_num : (0 : ℝ) < 0.56) Real.pi_pos.le
    linarith
  have hU : Real.pi * w / 2 < 0.9 := by
    have h := mul_lt_mul Real.pi_lt_d2 hb.le (by linarith : 0 < w) (by norm_num : (0 : ℝ) ≤ 3.15)
    linarith
  have hLo : (7 : ℝ) / 3 < Real.exp 0.87 := by
    have h := (abs_le.mp (exp_quartic_bound 0.87 (by norm_num) (by norm_num))).1
    norm_num at h ⊢
    linarith
  have hHi : Real.exp 0.9 < (5 : ℝ) / 2 := by
    have h := (abs_le.mp (exp_quartic_bound 0.9 (by norm_num) (by norm_num))).2
    norm_num at h ⊢
    linarith
  have hEL := hLo.trans (Real.exp_lt_exp.mpr hL)
  have hEU := (Real.exp_lt_exp.mpr hU).trans hHi
  rw [neg_div, Real.exp_neg, inv_eq_one_div]
  constructor
  · apply (lt_div_iff₀ (Real.exp_pos _)).2
    linarith
  · apply (div_lt_iff₀ (Real.exp_pos _)).2
    linarith

private lemma second_gap (w : ℝ) (ha : (0.56 : ℝ) < w) (hb : w < 0.57) :
    (13 : ℝ) / 9 < Real.rpow 2 w ∧ Real.rpow 2 w < 3 / 2 := by
  have hL : (0.38 : ℝ) < Real.log 2 * w := by
    have hlog : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h := mul_lt_mul Real.log_two_gt_d9 ha.le (by norm_num : (0 : ℝ) < 0.56) hlog
    linarith
  have hU : Real.log 2 * w < 0.4 := by
    have h := mul_lt_mul Real.log_two_lt_d9 hb.le (by linarith : 0 < w)
      (by norm_num : (0 : ℝ) ≤ 0.6931471808)
    linarith
  have hLo : (13 : ℝ) / 9 < Real.exp 0.38 := by
    have h := (abs_le.mp (exp_quartic_bound 0.38 (by norm_num) (by norm_num))).1
    norm_num at h ⊢
    linarith
  have hHi : Real.exp 0.4 < (3 : ℝ) / 2 := by
    have h := (abs_le.mp (exp_quartic_bound 0.4 (by norm_num) (by norm_num))).2
    norm_num at h ⊢
    linarith
  change (13 : ℝ) / 9 < (2 : ℝ) ^ w ∧ (2 : ℝ) ^ w < 3 / 2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hLo.trans (Real.exp_lt_exp.mpr hL), (Real.exp_lt_exp.mpr hU).trans hHi⟩

private lemma gap_cross (q : ℚ) (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hl : (a : ℝ) / (b : ℝ) < (q : ℝ)) (hu : (q : ℝ) < (c : ℝ) / (d : ℝ)) :
    a * (q.den : ℤ) < q.num * b ∧ q.num * d < c * (q.den : ℤ) := by
  have hq : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [Rat.cast_def] at hl hu
  have hl' := (div_lt_div_iff₀ hb' hq).mp hl
  have hu' := (div_lt_div_iff₀ hq hd').mp hu
  exact ⟨by exact_mod_cast hl', by exact_mod_cast hu'⟩

theorem OMA.solution : OMA.R_mo_363011_R1.H1 := by
  intro w hw he q hden
  obtain ⟨ha, hb⟩ := omega_interval w hw he
  have hden' : (q.den : ℤ) ≤ 10 := by exact_mod_cast hden
  constructor
  · intro h
    obtain ⟨hl, hu⟩ := first_gap w ha hb
    rw [h] at hl hu
    obtain ⟨h₁, h₂⟩ := gap_cross q 2 5 3 7 (by decide) (by decide)
      (by norm_num; exact hl) (by norm_num; exact hu)
    omega
  · intro h
    obtain ⟨hl, hu⟩ := second_gap w ha hb
    rw [h] at hl hu
    obtain ⟨h₁, h₂⟩ := gap_cross q 13 9 3 2 (by decide) (by decide)
      (by norm_num; exact hl) (by norm_num; exact hu)
    omega
