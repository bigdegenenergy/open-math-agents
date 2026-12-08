import OMAStatements.S_mo_196438

open OMA.S_mo_196438
open MeasureTheory ProbabilityTheory Complex Set Finset
open scoped ENNReal NNReal

namespace OMA.P_mo_196438

lemma exp_rem (z : ℂ) (hz : z.re ≤ 0) : ‖cexp z - 1 - z‖ ≤ ‖z‖ ^ 2 / 2 := by
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => cexp ((x : ℂ) * z)) (cexp ((s : ℂ) * z) * z) s := by
    convert (((hasDerivAt_id (s : ℂ)).mul_const z).cexp).comp_ofReal using 1 <;> simp [mul_comm]
  have hn (s : ℝ) (hs : 0 ≤ s) : ‖cexp ((s : ℂ) * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    simpa using mul_nonpos_of_nonneg_of_nonpos hs hz
  have hfirst (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖cexp ((s : ℂ) * z) - 1‖ ≤ s * ‖z‖ := by
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun x : ℝ => cexp ((x : ℂ) * z) - 1)
      (a := 0) (b := 1) (B := fun x : ℝ => x * ‖z‖)
      (by fun_prop) (fun x _ => ((hd x).sub_const 1).hasDerivWithinAt)
      (by simp) (fun x => by simpa using (hasDerivAt_id x).mul_const ‖z‖)
      (fun x hx => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hn x hx.1))
    exact h hs
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun x : ℝ => cexp ((x : ℂ) * z) - 1 - (x : ℂ) * z)
    (a := 0) (b := 1) (B := fun x : ℝ => x ^ 2 * ‖z‖ ^ 2 / 2)
    (by fun_prop)
    (fun x _ => (((hd x).sub_const 1).sub (((hasDerivAt_id (x : ℂ)).mul_const z).comp_ofReal)).hasDerivWithinAt)
    (by simp)
    (fun x => (((hasDerivAt_id x).pow 2).mul_const (‖z‖ ^ 2)).div_const 2)
    (by
      intro x hx
      simp only [id_eq, one_mul, Nat.cast_ofNat]
      rw [← sub_one_mul, norm_mul]
      have hh := mul_le_mul_of_nonneg_right (hfirst x ⟨hx.1, hx.2.le⟩) (norm_nonneg z)
      nlinarith)
  simpa using h (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)

lemma pow_diff (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show a ^ n * a - b ^ n * b =
      (a ^ n - b ^ n) * a + b ^ n * (a - b) by ring]
    calc
      _ ≤ ‖(a ^ n - b ^ n) * a‖ + ‖b ^ n * (a - b)‖ := norm_add_le _ _
      _ ≤ n * ‖a - b‖ + ‖a - b‖ := by
        simp only [norm_mul, norm_pow]
        exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) ha).trans ih)
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb))
      _ = _ := by push_cast; ring

lemma char_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (t : ℝ) :
    ‖charFun (P.map X) t - 1‖ ≤ |t| * |∫ ω, X ω ∂P| + t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 := by
  let f : Ω → ℂ := fun x => cexp ((t : ℂ) * X x * I)
  let g : Ω → ℂ := fun x => (t : ℂ) * X x * I
  have hXm := hX.aestronglyMeasurable
  have hf : Integrable f P := Integrable.of_bound (by dsimp [f]; fun_prop) 1 (ae_of_all _ fun x => by simp [f, Complex.norm_exp])
  have hg : Integrable g P := ((hX.integrable (by norm_num)).ofReal.const_mul (t : ℂ)).mul_const I
  have hchar : charFun (P.map X) t = ∫ x, f x ∂P := by
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  have hgint : (∫ x, g x ∂P) = (t : ℂ) * (∫ x, X x ∂P : ℝ) * I := by
    simp only [g, integral_mul_const, integral_const_mul, integral_complex_ofReal]
  have hnorm : ‖∫ x, f x - 1 - g x ∂P‖ ≤ t ^ 2 * (∫ x, X x ^ 2 ∂P) / 2 := by
    have hh := norm_integral_le_of_norm_le
      (f := fun x => f x - 1 - g x)
      ((hX.integrable_sq.const_mul (t ^ 2)).div_const 2)
      (ae_of_all _ fun x => by
        have hr := exp_rem (g x) (by simp [g])
        simpa [f, g, norm_mul, mul_pow, sq_abs] using hr)
    simpa [integral_div, integral_const_mul] using hh
  have hfi : Integrable (fun x => f x - 1) P := hf.sub (integrable_const _)
  rw [integral_sub hfi hg, integral_sub hf (integrable_const (1 : ℂ)),
    integral_const, probReal_univ, one_smul, ← hchar] at hnorm
  calc
    _ ≤ ‖charFun (P.map X) t - 1 - (∫ x, g x ∂P)‖ + ‖∫ x, g x ∂P‖ := by
      convert norm_add_le (charFun (P.map X) t - 1 - (∫ x, g x ∂P)) (∫ x, g x ∂P) using 1 <;> abel
    _ ≤ _ := by
      rw [hgint] at hnorm
      rw [hgint, norm_mul, norm_mul]
      simp only [norm_real, Real.norm_eq_abs, norm_I, mul_one]
      linarith

end OMA.P_mo_196438

open OMA.P_mo_196438

theorem OMA.solution : type_of% @OMA.S_mo_196438.main := by
  classical
  intro Ω _ P _ Y hi hd n hn
  let X (k : ℕ) : Ω → ℝ := fun ω => ∑ j ∈ range k, Y j ω
  have hm (j : ℕ) : AEMeasurable (Y j) P := (hd j).aemeasurable_fst
  have hXm (k : ℕ) : AEMeasurable (X k) P := by
    dsimp [X]; fun_prop
  let μ (k : ℕ) := P.map (X k)
  letI (k : ℕ) : IsProbabilityMeasure (μ k) := Measure.isProbabilityMeasure_map (hXm k)
  letI : IsProbabilityMeasure (P.map (Y 0)) := Measure.isProbabilityMeasure_map (hm 0)
  have hc (k : ℕ) (t : ℝ) : charFun (μ k) t = charFun (P.map (Y 0)) t ^ k := by
    have h := congrFun ((hi.restrict (range k)).charFun_map_fun_finsetSum_eq_prod (fun i _ => hm i)) t
    simpa [μ, X, Finset.prod_apply, (hd _).map_eq] using h
  let w (k : ℕ) : ℝ := Real.exp (-(n : ℝ)) * (n : ℝ) ^ k / k.factorial
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hws : HasSum w 1 := by simpa [w] using hasSum_one_poissonMeasure (n : ℝ≥0)
  let ρ := Measure.sum (fun k => ENNReal.ofReal (w k) • μ k)
  haveI hp : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hws.summable, hws.tsum_eq, ENNReal.ofReal_one]⟩
  have hρ (t : ℝ) : charFun ρ t = cexp (n * (charFun (P.map (Y 0)) t - 1)) := by
    rw [charFun_apply_real, integral_sum_measure (by
      apply Integrable.of_bound (C := 1) (by fun_prop)
      exact ae_of_all _ fun x => by simp [Complex.norm_exp])]
    simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hw _), ← charFun_apply_real, hc, Complex.real_smul]
    calc
      _ = ∑' k : ℕ, (Real.exp (-(n : ℝ)) : ℂ) * ((n * charFun (P.map (Y 0)) t) ^ k / k.factorial) := by
        congr with k
        simp [w, mul_pow]; ring
      _ = _ := by rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq, ← Complex.exp_eq_exp_ℂ, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨ρ, hp, hρ, fun t => ?_⟩
  let a := charFun (P.map (Y 0)) t
  have ha : ‖a‖ ≤ 1 := norm_charFun_le_one t
  have har : (a - 1).re ≤ 0 := by simpa using (Complex.re_le_norm a).trans ha
  have he : ‖cexp (a - 1)‖ ≤ 1 := by rw [Complex.norm_exp, ← Real.exp_zero]; exact Real.exp_le_exp.mpr har
  have hgen : ‖charFun ρ t - charFun (μ n) t‖ ≤ (n / 2 : ℝ) * ‖a - 1‖ ^ 2 := by
    rw [hρ, hc, Complex.exp_nat_mul]
    exact (pow_diff _ _ he ha n).trans (by have h := mul_le_mul_of_nonneg_left (exp_rem (a - 1) har) (Nat.cast_nonneg n); simpa [sub_sub_cancel_left, show cexp (a - 1) - 1 - (a - 1) = cexp (a - 1) - a by ring, mul_div_assoc, div_mul_eq_mul_div] using h)
  refine ⟨hgen, fun h0 => ?_⟩
  have hY (i : ℕ) : MemLp (Y i) 2 P := (hd i).memLp_iff.mpr h0
  have hL : MemLp (X n) 2 P := by exact memLp_finsetSum _ (fun i _ => hY i)
  have hm1 : (∫ ω, X n ω ∂P) = n * ∫ ω, Y 0 ω ∂P := by
    dsimp [X]
    rw [integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp_rw [(hd _).integral_eq]
    simp
  have hv : variance (X n) P = n * variance (Y 0) P := by
    rw [show X n = ∑ i ∈ range n, Y i by ext; simp [X], IndepFun.variance_sum (fun i _ => hY i) (fun i _ j _ hij => hi.indepFun hij)]
    simp_rw [(hd _).variance_eq]
    simp
  rw [variance_eq_sub hL, variance_eq_sub h0, hm1] at hv
  simp only [Pi.pow_apply] at hv
  have hsecond : (n : ℝ) * (∫ ω, Y 0 ω ^ 2 ∂P) ≤ ∫ ω, X n ω ^ 2 ∂P := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_nonneg (mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hn')) (sq_nonneg (∫ ω, Y 0 ω ∂P))
    nlinarith
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hb := char_bound P (Y 0) h0 t
  have hh : n * ‖a - 1‖ ≤ |t| * |∫ ω, X n ω ∂P| + t ^ 2 * (∫ ω, X n ω ^ 2 ∂P) / 2 := by
    have hnabs : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
    rw [hm1, abs_mul (n : ℝ), hnabs]
    have h1 := mul_le_mul_of_nonneg_left hb hnp.le
    have h2 := mul_le_mul_of_nonneg_left hsecond (sq_nonneg t)
    dsimp [a]
    nlinarith
  refine hgen.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) * ‖a - 1‖) hh 2
  nlinarith
