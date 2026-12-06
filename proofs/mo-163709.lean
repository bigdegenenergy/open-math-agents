import OMAStatements.S_mo_163709

open OMA.S_mo_163709 Filter MeasureTheory
open scoped Topology Real

namespace OMA.P_mo_163709

private lemma quad_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  linarith

private lemma exp_sub_quad_bound {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have h := Real.exp_bound hu (by norm_num : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  have hcoeff : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ)) ≤ 1 := by
    norm_num [Nat.factorial]
  have hu3 : 0 ≤ |u| ^ 3 := by positivity
  calc
    |Real.exp u - (1 + u + u ^ 2 / 2)|
        ≤ |u| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ))) := by
          simpa [add_assoc] using h
    _ ≤ |u| ^ 3 * 1 := mul_le_mul_of_nonneg_left hcoeff hu3
    _ = |u| ^ 3 := mul_one _

private lemma h_lower_bound {c : ℝ} (hc : 0 < c) (u : ℝ) :
    min 1 c / 2 * u ^ 2 ≤ (Real.exp u - 1) + (Real.exp (-c * u) - 1) / c := by
  by_cases hu : 0 ≤ u
  · have h1 : 1 + u + u ^ 2 / 2 ≤ Real.exp u := quad_le_exp_of_nonneg hu
    have h2 : -c * u + 1 ≤ Real.exp (-c * u) := Real.add_one_le_exp (-c * u)
    have h3 : -u ≤ (Real.exp (-c * u) - 1) / c := by
      rw [le_div_iff₀ hc]
      linarith
    have hmin : min 1 c / 2 ≤ 1 / 2 := by
      have : min 1 c ≤ 1 := min_le_left 1 c
      linarith
    have hsq : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith
  · push_neg at hu
    have hcu : 0 ≤ -c * u := by nlinarith
    have h1 : 1 + (-c * u) + (-c * u) ^ 2 / 2 ≤ Real.exp (-c * u) :=
      quad_le_exp_of_nonneg hcu
    have h2 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have h3 : -u + c * u ^ 2 / 2 ≤ (Real.exp (-c * u) - 1) / c := by
      rw [le_div_iff₀ hc]
      have hsq : (-c * u) ^ 2 = c ^ 2 * u ^ 2 := by ring
      rw [hsq] at h1
      nlinarith
    have hmin : min 1 c / 2 ≤ c / 2 := by
      have : min 1 c ≤ c := min_le_right 1 c
      linarith
    have hsq : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith

private lemma integrable_exp_abs_sub_mul_sq {K B : ℝ} (hB : 0 < B) :
    Integrable (fun x : ℝ => Real.exp (K * |x| - B * x ^ 2)) := by
  have hg : Integrable (fun x : ℝ => Real.exp (K ^ 2 / (2 * B)) * Real.exp (-(B / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < B / 2)).const_mul _
  refine hg.mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ B / 2 * (|x| - K / B) ^ 2 := by positivity
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have hcalc : K ^ 2 / (2 * B) + -(B / 2) * x ^ 2 - (K * |x| - B * x ^ 2) =
        B / 2 * (|x| - K / B) ^ 2 := by
      field_simp [hB.ne']
      nlinarith [hx2]
    linarith

private lemma integrable_momentFn {A c d t : ℝ} (hA : 0 < A) (hc : 0 < c) (ht : 0 < t) :
    Integrable (fun x : ℝ => momentFn A c d t x) := by
  set m : ℝ := min t c / 2
  have hm : 0 < m := by positivity
  have hB : 0 < A * m := by positivity
  refine (integrable_exp_abs_sub_mul_sq (K := |d|) hB).mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by unfold momentFn; fun_prop))
  · filter_upwards with x
    unfold momentFn
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hdx : d * x ≤ |d| * |x| := by
      calc d * x ≤ |d * x| := le_abs_self _
      _ = |d| * |x| := abs_mul d x
    have hquad : m * x ^ 2 ≤ t * Real.exp x + Real.exp (-c * x) / c := by
      by_cases hx : 0 ≤ x
      · have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := quad_le_exp_of_nonneg hx
        have h2 : 0 ≤ Real.exp (-c * x) / c := div_nonneg (Real.exp_nonneg _) hc.le
        have hmin : m ≤ t / 2 := by
          dsimp only [m]
          have : min t c ≤ t := min_le_left t c
          linarith
        nlinarith [sq_nonneg x]
      · push_neg at hx
        have hcx : 0 ≤ -c * x := by nlinarith
        have h1 : 1 + (-c * x) + (-c * x) ^ 2 / 2 ≤ Real.exp (-c * x) :=
          quad_le_exp_of_nonneg hcx
        have h2 : c * x ^ 2 / 2 ≤ Real.exp (-c * x) / c := by
          rw [le_div_iff₀ hc]
          have hsq : (-c * x) ^ 2 = c ^ 2 * x ^ 2 := by ring
          rw [hsq] at h1
          nlinarith
        have h3 : 0 ≤ t * Real.exp x := mul_nonneg ht.le (Real.exp_nonneg _)
        have hmin : m ≤ c / 2 := by
          dsimp only [m]
          have : min t c ≤ c := min_le_right t c
          linarith
        nlinarith [sq_nonneg x]
    nlinarith

private lemma momentFn_mul_kernel_pow (A c d x : ℝ) (k : ℕ) :
    momentFn A c d 1 x * (kernel A x) ^ k = momentFn A c d ((k + 1 : ℕ) : ℝ) x := by
  unfold momentFn kernel
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

private lemma part1 {μ A c d z : ℝ} (hA : 0 < A) (hc : 0 < c) (hz : |μ * z| < 1) :
    HasSum (fun n : ℕ => coeff μ A c d n * z ^ n) (generating μ A c d z) := by
  let F : ℕ → ℝ → ℝ := fun n x =>
    match n with
    | 0 => 0
    | k + 1 => momentFn A c d 1 x * (μ * z) * (μ * z * kernel A x) ^ k
  let bound : ℕ → ℝ → ℝ := fun n x =>
    match n with
    | 0 => 0
    | k + 1 => momentFn A c d 1 x * |μ * z| ^ (k + 1)
  have hker_pos : ∀ x, 0 < kernel A x := fun x => Real.exp_pos _
  have hker_le : ∀ x, kernel A x ≤ 1 := fun x => by
    unfold kernel
    rw [Real.exp_le_one_iff]
    have : 0 < A * Real.exp x := mul_pos hA (Real.exp_pos x)
    linarith
  have hint_eq : ∀ n : ℕ, (∫ x : ℝ, F n x) = coeff μ A c d n * z ^ n := by
    intro n
    cases n with
    | zero =>
      simp [F, coeff]
    | succ k =>
      have hrew : (fun x : ℝ => F (k + 1) x) =
          fun x : ℝ => (μ * z) ^ (k + 1) * momentFn A c d ((k + 1 : ℕ) : ℝ) x := by
        ext x
        dsimp only [F]
        rw [← momentFn_mul_kernel_pow A c d x k, mul_pow]
        ring
      rw [hrew, integral_const_mul]
      simp only [coeff, Nat.succ_ne_zero, ↓reduceIte, moment, mul_pow]
      ring
  have hsum : HasSum (fun n : ℕ => ∫ x : ℝ, F n x) (generating μ A c d z) := by
    unfold generating
    refine hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro n
      cases n with
      | zero => exact aestronglyMeasurable_const
      | succ k =>
        exact Continuous.aestronglyMeasurable (by dsimp only [F]; unfold momentFn kernel; fun_prop)
    · intro n
      filter_upwards with x
      cases n with
      | zero => simp [F, bound]
      | succ k =>
        dsimp only [F, bound]
        have hmom_pos : 0 < momentFn A c d 1 x := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul (momentFn A c d 1 x * (μ * z)),
          abs_mul (momentFn A c d 1 x), abs_pow, abs_mul (μ * z),
          abs_of_pos hmom_pos, abs_of_pos (hker_pos x), mul_pow]
        have hkp : (kernel A x) ^ k ≤ 1 := pow_le_one₀ (hker_pos x).le (hker_le x)
        have h1 : momentFn A c d 1 x * |μ * z| * (|μ * z| ^ k * (kernel A x) ^ k) ≤
            momentFn A c d 1 x * |μ * z| * (|μ * z| ^ k * 1) := by
          have hnn : 0 ≤ momentFn A c d 1 x * |μ * z| := by
            unfold momentFn; positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hkp (by positivity)) hnn
        calc
          momentFn A c d 1 x * |μ * z| * (|μ * z| ^ k * (kernel A x) ^ k)
              ≤ momentFn A c d 1 x * |μ * z| * (|μ * z| ^ k * 1) := h1
          _ = momentFn A c d 1 x * |μ * z| ^ (k + 1) := by ring
    · filter_upwards with x
      rw [← summable_nat_add_iff 1]
      dsimp only [bound]
      have hgeom : Summable (fun k : ℕ => |μ * z| ^ k) :=
        summable_geometric_of_lt_one (abs_nonneg _) hz
      have hrew : (fun k : ℕ => momentFn A c d 1 x * |μ * z| ^ (k + 1)) =
          fun k : ℕ => (momentFn A c d 1 x * |μ * z|) * |μ * z| ^ k := by
        ext k; ring
      rw [hrew]
      exact hgeom.mul_left _
    · have htsum : (fun x : ℝ => ∑' n : ℕ, bound n x) =
          fun x : ℝ => (|μ * z| * (1 - |μ * z|)⁻¹) * momentFn A c d 1 x := by
        ext x
        have hgeom : HasSum (fun k : ℕ => |μ * z| ^ k) (1 - |μ * z|)⁻¹ :=
          hasSum_geometric_of_lt_one (abs_nonneg _) hz
        have hshift : HasSum (fun n : ℕ => bound n x)
            ((|μ * z| * (1 - |μ * z|)⁻¹) * momentFn A c d 1 x) := by
          rw [← hasSum_nat_add_iff' 1]
          simp only [Finset.sum_range_one, bound, sub_zero]
          have hmul := hgeom.mul_left (momentFn A c d 1 x * |μ * z|)
          have hrew : (fun k : ℕ => momentFn A c d 1 x * |μ * z| ^ (k + 1)) =
              fun k : ℕ => momentFn A c d 1 x * |μ * z| * |μ * z| ^ k := by
            ext k; ring
          have hsum_eq : (|μ * z| * (1 - |μ * z|)⁻¹) * momentFn A c d 1 x =
              momentFn A c d 1 x * |μ * z| * (1 - |μ * z|)⁻¹ := by ring
          rw [hrew, hsum_eq]
          exact hmul
        exact hshift.tsum_eq
      rw [htsum]
      exact (integrable_momentFn hA hc zero_lt_one).const_mul _
    · filter_upwards with x
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, F, sub_zero]
      have habs : |μ * z * kernel A x| < 1 := by
        rw [abs_mul, abs_of_pos (hker_pos x)]
        calc |μ * z| * kernel A x ≤ |μ * z| * 1 :=
              mul_le_mul_of_nonneg_left (hker_le x) (abs_nonneg _)
        _ = |μ * z| := mul_one _
        _ < 1 := hz
      have hgeom : HasSum (fun k : ℕ => (μ * z * kernel A x) ^ k) (1 - μ * z * kernel A x)⁻¹ :=
        hasSum_geometric_of_abs_lt_one habs
      have hmul := hgeom.mul_left (momentFn A c d 1 x * (μ * z))
      rw [div_eq_mul_inv]
      exact hmul
  simpa only [hint_eq] using hsum

private lemma part2 {μ A c d : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hc : 0 < c)
    (n : ℕ) (hn : 0 < n) : 0 < coeff μ A c d n := by
  have hn0 : n ≠ 0 := hn.ne'
  simp only [coeff, hn0, ↓reduceIte]
  have ht : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmom : 0 < moment A c d (n : ℝ) := by
    unfold moment
    refine integral_pos_of_integrable_nonneg_nonzero (x := 0) ?_ ?_ ?_ ?_
    · unfold momentFn; fun_prop
    · exact integrable_momentFn hA hc ht
    · intro x; exact Real.exp_nonneg _
    · exact (Real.exp_pos _).ne'
  exact mul_pos (pow_pos hμ n) hmom

private lemma rescaled_moment_eq {ρ σ g : ℝ}
    (hρ0 : 0 < ρ) (hσ0 : 0 < σ) (hσ1 : σ < 1) {t : ℝ} (ht : 0 < t) :
    let c := σ / (1 - σ)
    let A := (-Real.log ρ) * σ
    let d := -(c + 1) * (g + σ / 2)
    let s := t ^ (-(σ / 2))
    moment A c d t / (t ^ g * ρ ^ (t ^ σ)) =
      ∫ v : ℝ, Real.exp (d * (s * v) - A * (s⁻¹ ^ 2) *
        ((Real.exp (s * v) - 1) + (Real.exp (-c * (s * v)) - 1) / c)) := by
  intro c A d s
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hc_pos : 0 < c := div_pos hσ0 h1σ
  have hc1 : c + 1 = (1 - σ)⁻¹ := by
    dsimp only [c]; field_simp [h1σ.ne']; ring
  have hc1_pos : 0 < c + 1 := by linarith
  have hcc1 : c / (c + 1) = σ := by
    rw [hc1]; dsimp only [c]; field_simp [h1σ.ne']
  have h1cc1 : 1 - 1 / (c + 1) = σ := by
    have : 1 - 1 / (c + 1) = c / (c + 1) := by field_simp [hc1_pos.ne']; ring
    rw [this, hcc1]
  have hinv_c : 1 + 1 / c = σ⁻¹ := by
    dsimp only [c]; field_simp [hσ0.ne', h1σ.ne']; ring
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht _
  have hs_inv_sq : s⁻¹ ^ 2 = t ^ σ := by
    dsimp only [s]
    rw [← Real.rpow_neg ht.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  set x0 : ℝ := -Real.log t / (c + 1)
  have hchange : moment A c d t = s * ∫ v : ℝ, momentFn A c d t (x0 + s * v) := by
    unfold moment
    rw [← integral_add_left_eq_self (fun x => momentFn A c d t x) x0]
    have hmul := Measure.integral_comp_mul_left (fun u => momentFn A c d t (x0 + u)) s
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs_pos)] at hmul
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  have htx0 : t * Real.exp x0 = t ^ σ := by
    rw [Real.rpow_def_of_pos ht]
    calc
      t * Real.exp x0 = Real.exp (Real.log t) * Real.exp (-Real.log t / (c + 1)) := by
        rw [Real.exp_log ht]
      _ = Real.exp (Real.log t + -Real.log t / (c + 1)) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log t * (1 - 1 / (c + 1))) := by congr 1; ring
      _ = Real.exp (Real.log t * σ) := by rw [h1cc1]
  have hcx0 : Real.exp (-c * x0) = t ^ σ := by
    rw [Real.rpow_def_of_pos ht]
    congr 1
    dsimp only [x0]
    calc
      -c * (-Real.log t / (c + 1)) = Real.log t * (c / (c + 1)) := by ring
      _ = Real.log t * σ := by rw [hcc1]
  have hpref : s * Real.exp (d * x0 - A * t ^ σ * (1 + 1 / c)) = t ^ g * ρ ^ (t ^ σ) := by
    have hdx0 : d * x0 = (g + σ / 2) * Real.log t := by
      dsimp only [d, x0]
      field_simp [hc1_pos.ne']
    have hAterm : -A * t ^ σ * (1 + 1 / c) = Real.log ρ * t ^ σ := by
      rw [hinv_c]
      dsimp only [A]
      field_simp [hσ0.ne']
    rw [Real.rpow_def_of_pos ht g, Real.rpow_def_of_pos hρ0 (t ^ σ)]
    dsimp only [s]
    rw [Real.rpow_def_of_pos ht (-(σ / 2)), ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hdx0]
    have hAterm' : -(A * t ^ σ * (1 + 1 / c)) = Real.log ρ * t ^ σ := by linarith
    linarith
  have hint_pt : ∀ v : ℝ, s * momentFn A c d t (x0 + s * v) =
      (t ^ g * ρ ^ (t ^ σ)) * Real.exp (d * (s * v) - A * (s⁻¹ ^ 2) *
        ((Real.exp (s * v) - 1) + (Real.exp (-c * (s * v)) - 1) / c)) := by
    intro v
    rw [← hpref, mul_assoc]
    congr 1
    unfold momentFn
    rw [← Real.exp_add]
    congr 1
    have he1 : t * Real.exp (x0 + s * v) = t ^ σ * Real.exp (s * v) := by
      rw [Real.exp_add, ← mul_assoc, htx0]
    have he2 : Real.exp (-c * (x0 + s * v)) = t ^ σ * Real.exp (-c * (s * v)) := by
      rw [mul_add, Real.exp_add, hcx0]
    rw [he1, he2, hs_inv_sq]
    ring
  rw [hchange, ← integral_const_mul]
  simp_rw [hint_pt]
  rw [integral_const_mul]
  have hden : t ^ g * ρ ^ (t ^ σ) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos ht g) (Real.rpow_pos_of_pos hρ0 _)).ne'
  rw [mul_div_cancel_left₀ _ hden]

private lemma part3 {μ ρ σ g : ℝ}
    (hμ : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    let c := σ / (1 - σ)
    let A := (-Real.log ρ) * σ
    let d := -(c + 1) * (g + σ / 2)
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => coeff μ A c d n /
      (μ ^ n * ((n : ℝ) ^ g * ρ ^ ((n : ℝ) ^ σ)))) atTop (𝓝 C) := by
  intro c A d
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hc_pos : 0 < c := div_pos hσ0 h1σ
  have hA_pos : 0 < A := mul_pos (neg_pos.mpr (Real.log_neg hρ0 hρ1)) hσ0
  set b : ℝ := A * ((1 + c) / 2)
  have hb_pos : 0 < b := by positivity
  refine ⟨√(Real.pi / b), by positivity, ?_⟩
  have hC_eq : √(Real.pi / b) = ∫ v : ℝ, Real.exp (-b * v ^ 2) := (integral_gaussian b).symm
  rw [hC_eq]
  let s : ℕ → ℝ := fun n => ((n : ℝ)) ^ (-(σ / 2))
  let F : ℕ → ℝ → ℝ := fun n v =>
    Real.exp (d * (s n * v) - A * ((s n)⁻¹ ^ 2) *
      ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c))
  have hs_tendsto : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(σ / 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by positivity : 0 < σ / 2)
    exact h1.comp tendsto_natCast_atTop_atTop
  have hev_eq : (fun n : ℕ => coeff μ A c d n / (μ ^ n * ((n : ℝ) ^ g * ρ ^ ((n : ℝ) ^ σ))))
      =ᶠ[atTop] (fun n : ℕ => ∫ v : ℝ, F n v) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have ht : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [coeff, hn0, ↓reduceIte]
    rw [mul_div_mul_left _ _ (pow_pos hμ n).ne']
    exact rescaled_moment_eq hρ0 hσ0 hσ1 ht
  rw [tendsto_congr' hev_eq]
  set m : ℝ := min 1 c / 2
  have hm_pos : 0 < m := by positivity
  let bound : ℝ → ℝ := fun v => Real.exp (|d| * |v| - (A * m) * v ^ 2)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · filter_upwards with n
    exact Continuous.aestronglyMeasurable (by dsimp only [F]; fun_prop)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have ht1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have ht0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hs_pos : 0 < s n := Real.rpow_pos_of_pos ht0 _
    have hs_le1 : s n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    filter_upwards with v
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hd_le : d * (s n * v) ≤ |d| * |v| := by
      calc d * (s n * v) ≤ |d * (s n * v)| := le_abs_self _
      _ = |d| * (|s n| * |v|) := by rw [abs_mul d, abs_mul (s n)]
      _ = |d| * (s n * |v|) := by rw [abs_of_pos hs_pos]
      _ ≤ |d| * (1 * |v|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le1 (abs_nonneg v)) (abs_nonneg d)
      _ = |d| * |v| := by ring
    have hh : m * (s n * v) ^ 2 ≤
        (Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c :=
      h_lower_bound hc_pos (s n * v)
    have hmul_hh : m * v ^ 2 ≤
        (s n)⁻¹ ^ 2 * ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c) := by
      have hsq : (s n)⁻¹ ^ 2 * (m * (s n * v) ^ 2) = m * v ^ 2 := by
        field_simp [hs_pos.ne']
      calc m * v ^ 2 = (s n)⁻¹ ^ 2 * (m * (s n * v) ^ 2) := hsq.symm
      _ ≤ (s n)⁻¹ ^ 2 * ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
    nlinarith
  · exact integrable_exp_abs_sub_mul_sq (by positivity : 0 < A * m)
  · filter_upwards with v
    dsimp only [F]
    have hlim_exp : Tendsto (fun n : ℕ => d * (s n * v) - A * ((s n)⁻¹ ^ 2) *
        ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c))
        atTop (𝓝 (-b * v ^ 2)) := by
      have h1 : Tendsto (fun n : ℕ => d * (s n * v)) atTop (𝓝 0) := by
        simpa using (hs_tendsto.mul_const v).const_mul d
      have h2 : Tendsto (fun n : ℕ => (s n)⁻¹ ^ 2 *
          ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c))
          atTop (𝓝 (((1 + c) / 2) * v ^ 2)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero_norm' (a := fun n => (1 + c ^ 2) * |v| ^ 3 * s n) ?_ ?_
        · have hsv : Tendsto (fun n : ℕ => |s n * v|) atTop (𝓝 0) := by
            simpa using (hs_tendsto.mul_const v).abs
          have hcsv : Tendsto (fun n : ℕ => |-c * (s n * v)|) atTop (𝓝 0) := by
            simpa using ((hs_tendsto.mul_const v).const_mul (-c)).abs
          filter_upwards [eventually_ge_atTop 1, hsv.eventually (gt_mem_nhds zero_lt_one),
            hcsv.eventually (gt_mem_nhds zero_lt_one)] with n hn hle1 hle2
          have ht0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hs_pos : 0 < s n := Real.rpow_pos_of_pos ht0 _
          have hb1 := exp_sub_quad_bound hle1.le
          have hb2 := exp_sub_quad_bound hle2.le
          have hdiff : (s n)⁻¹ ^ 2 *
              ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c) -
              ((1 + c) / 2) * v ^ 2 =
              (s n)⁻¹ ^ 2 * ((Real.exp (s n * v) - (1 + s n * v + (s n * v) ^ 2 / 2)) +
              (Real.exp (-c * (s n * v)) - (1 + (-c * (s n * v)) + (-c * (s n * v)) ^ 2 / 2)) / c) := by
            field_simp [hs_pos.ne', hc_pos.ne']
            ring
          rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, hdiff, abs_mul,
            abs_of_pos (by positivity : 0 < (s n)⁻¹ ^ 2)]
          have htri := abs_add_le
            (Real.exp (s n * v) - (1 + s n * v + (s n * v) ^ 2 / 2))
            ((Real.exp (-c * (s n * v)) - (1 + (-c * (s n * v)) + (-c * (s n * v)) ^ 2 / 2)) / c)
          rw [abs_div, abs_of_pos hc_pos] at htri
          have habs1 : |s n * v| ^ 3 = s n ^ 3 * |v| ^ 3 := by
            rw [abs_mul, abs_of_pos hs_pos, mul_pow]
          have habs2 : |-c * (s n * v)| ^ 3 = c ^ 3 * s n ^ 3 * |v| ^ 3 := by
            rw [abs_mul, abs_neg, abs_of_pos hc_pos, abs_mul, abs_of_pos hs_pos]
            ring
          have hbound_sum : |Real.exp (s n * v) - (1 + s n * v + (s n * v) ^ 2 / 2)| +
              |Real.exp (-c * (s n * v)) - (1 + (-c * (s n * v)) + (-c * (s n * v)) ^ 2 / 2)| / c ≤
              (1 + c ^ 2) * |v| ^ 3 * s n ^ 3 := by
            have hb2' : |Real.exp (-c * (s n * v)) - (1 + (-c * (s n * v)) + (-c * (s n * v)) ^ 2 / 2)| / c ≤
                c ^ 2 * s n ^ 3 * |v| ^ 3 := by
              rw [div_le_iff₀ hc_pos]
              rw [habs2] at hb2
              linarith
            rw [habs1] at hb1
            linarith
          calc
            (s n)⁻¹ ^ 2 * |(Real.exp (s n * v) - (1 + s n * v + (s n * v) ^ 2 / 2)) +
                (Real.exp (-c * (s n * v)) - (1 + (-c * (s n * v)) + (-c * (s n * v)) ^ 2 / 2)) / c|
                ≤ (s n)⁻¹ ^ 2 * ((1 + c ^ 2) * |v| ^ 3 * s n ^ 3) :=
                  mul_le_mul_of_nonneg_left (htri.trans hbound_sum) (by positivity)
            _ = (1 + c ^ 2) * |v| ^ 3 * s n := by
                  field_simp [hs_pos.ne']
        · simpa using hs_tendsto.const_mul ((1 + c ^ 2) * |v| ^ 3)
      have h3 : Tendsto (fun n : ℕ => d * (s n * v) - A * ((s n)⁻¹ ^ 2 *
          ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c)))
          atTop (𝓝 (0 - A * (((1 + c) / 2) * v ^ 2))) := h1.sub (h2.const_mul A)
      have heq_f : (fun n : ℕ => d * (s n * v) - A * ((s n)⁻¹ ^ 2) *
          ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c)) =
          (fun n : ℕ => d * (s n * v) - A * ((s n)⁻¹ ^ 2 *
          ((Real.exp (s n * v) - 1) + (Real.exp (-c * (s n * v)) - 1) / c))) := by
        ext n; ring
      rw [heq_f]
      convert h3 using 2
      dsimp only [b]; ring
    exact Real.continuous_exp.continuousAt.tendsto.comp hlim_exp

end OMA.P_mo_163709

theorem OMA.solution : type_of% @OMA.S_mo_163709.main := by
  intro μ ρ σ hμ hρ0 hρ1 hσ0 hσ1 g
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hc : 0 < σ / (1 - σ) := div_pos hσ0 h1σ
  have hA : 0 < (-Real.log ρ) * σ := mul_pos (neg_pos.mpr (Real.log_neg hρ0 hρ1)) hσ0
  exact ⟨fun z hz => OMA.P_mo_163709.part1 hA hc hz,
    fun n hn => OMA.P_mo_163709.part2 hμ hA hc n hn,
    OMA.P_mo_163709.part3 hμ hρ0 hρ1 hσ0 hσ1⟩
