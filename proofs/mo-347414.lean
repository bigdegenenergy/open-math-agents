import OMAStatements.S_mo_347414
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_347414

namespace OMA.P_mo_347414

theorem log_bound (n : ℕ) (x : ℝ) : |conformalLogFactor n x| ≤ 1 / ((n : ℝ) + 1) := by
  have h : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  unfold conformalLogFactor
  rw [abs_mul, abs_of_nonneg h]
  calc
    _ ≤ (1 / ((n : ℝ) + 1)) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) h
    _ = _ := mul_one _

theorem curvature_formula (n : ℕ) (x : ℝ) :
    conformalGaussCurvature n x =
      Real.exp (-2 * conformalLogFactor n x) * ((n : ℝ) + 1)^3 *
        Real.sin (((n : ℝ) + 1)^2 * x) := by
  let a : ℝ := (n : ℝ) + 1
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have hlinear (z : ℝ) : HasDerivAt (fun t : ℝ => a^2 * t) (a^2) z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (a^2)
  have hfirst : deriv (conformalLogFactor n) = fun z => a * Real.cos (a^2 * z) := by
    funext z
    change deriv (fun t : ℝ => (1 / a) * Real.sin (a^2 * t)) z = _
    rw [((hlinear z).sin.const_mul (1 / a)).deriv]
    field_simp [ha] <;> ring
  have hsecond : deriv (deriv (conformalLogFactor n)) x =
      -(a^3 * Real.sin (a^2 * x)) := by
    rw [hfirst, ((hlinear x).cos.const_mul a).deriv]
    ring
  rw [conformalGaussCurvature, hsecond]
  change -Real.exp (-2 * conformalLogFactor n x) * -(a^3 * Real.sin (a^2 * x)) = _
  rw [neg_mul_neg, mul_assoc]

theorem distortion {X : Type*} (d : X → X → ℝ) (ds : ℕ → X → X → ℝ)
    (D : ℝ) (ε : ℕ → ℝ) (hD : 0 ≤ D) (hd : ∀ x y, 0 ≤ d x y)
    (hdiam : ∀ x y, d x y ≤ D)
    (hs : ∀ n x y, (1 - ε n) * d x y ≤ ds n x y ∧ ds n x y ≤ (1 + ε n) * d x y)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X, |ds n x y - d x y| < δ := by
  intro δ hδ
  have hD1 : 0 < D + 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε (δ / (D + 1)) (div_pos hδ hD1)
  refine ⟨N, fun n hn x y => ?_⟩
  have he : |ε n| < δ / (D + 1) := by
    simpa only [Real.dist_eq, sub_zero] using hN n hn
  have hprod : |ε n| * (D + 1) < δ := (lt_div_iff₀ hD1).mp he
  have heprod := mul_le_mul_of_nonneg_right (le_abs_self (ε n)) (hd x y)
  have hbound := mul_le_mul_of_nonneg_left (show d x y ≤ D + 1 by linarith [hdiam x y])
    (abs_nonneg (ε n))
  obtain ⟨hl, hu⟩ := hs n x y
  apply abs_lt.mpr
  constructor <;> linarith only [hl, hu, heprod, hbound, hprod]

theorem conformal_uniform :
    ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      |Real.exp (2 * conformalLogFactor n x) - 1| < δ := by
  intro δ hδ
  have hc : ContinuousAt Real.exp (0 : ℝ) := Real.continuous_exp.continuousAt
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp hc δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
  refine ⟨N, fun n hn x => ?_⟩
  have hncast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) + 1 := by positivity
  have hnr : 2 / r < (n : ℝ) + 1 := by linarith
  have hratio : 2 / ((n : ℝ) + 1) < r := by
    have hm := (div_lt_iff₀ hr).mp hnr
    exact (div_lt_iff₀ ha).mpr (by linarith)
  have hsmall : dist (2 * conformalLogFactor n x) (0 : ℝ) < r := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [log_bound n x, hratio, show 2 / ((n : ℝ) + 1) =
      2 * (1 / ((n : ℝ) + 1)) by ring]
  simpa only [Real.dist_eq, Real.exp_zero] using h hsmall

theorem curvature_unbounded :
    ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (∃ x : ℝ, M < conformalGaussCurvature n x) ∧
      (∃ y : ℝ, conformalGaussCurvature n y < -M) := by
  intro M
  have he : 0 < Real.exp (-2) := Real.exp_pos _
  obtain ⟨N, hN⟩ := exists_nat_gt (M / Real.exp (-2))
  refine ⟨N, fun n hn => ?_⟩
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfreq : a^2 ≠ 0 := by positivity
  have hncast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hgrowth : M < Real.exp (-2) * a^3 := by
    have hpow : a ≤ a^3 := le_self_pow₀ ha (by decide)
    have hlt : M / Real.exp (-2) < a^3 := by dsimp [a] at hpow ⊢; linarith
    simpa only [mul_comm] using (div_lt_iff₀ he).mp hlt
  have hlarge (x : ℝ) : M < Real.exp (-2 * conformalLogFactor n x) * a^3 := by
    have hu : conformalLogFactor n x ≤ 1 :=
      (le_abs_self _).trans ((log_bound n x).trans ((div_le_iff₀ (by positivity)).mpr (by simpa [a] using ha)))
    have hexp : Real.exp (-2) ≤ Real.exp (-2 * conformalLogFactor n x) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hgrowth.trans_le (mul_le_mul_of_nonneg_right hexp (by positivity))
  let z := (Real.pi / 2) / a^2
  have hz : a^2 * z = Real.pi / 2 := by
    dsimp [z]
    field_simp [hfreq]
  have hzneg : a^2 * (-z) = -(Real.pi / 2) := by rw [mul_neg, hz]
  constructor
  · refine ⟨z, ?_⟩
    rw [curvature_formula]
    change M < Real.exp (-2 * conformalLogFactor n z) * a^3 * Real.sin (a^2 * z)
    simpa only [hz, Real.sin_pi_div_two, mul_one] using hlarge z
  · refine ⟨-z, ?_⟩
    rw [curvature_formula]
    change Real.exp (-2 * conformalLogFactor n (-z)) * a^3 * Real.sin (a^2 * (-z)) < -M
    rw [hzneg, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one]
    exact neg_lt_neg (hlarge (-z))

end OMA.P_mo_347414

theorem OMA.solution : type_of% @OMA.S_mo_347414.main := by
  open OMA.P_mo_347414 in
  exact ⟨distortion, conformal_uniform, curvature_unbounded⟩
