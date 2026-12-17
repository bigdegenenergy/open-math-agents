import OMAStatements.S_mo_380973

open OMA.S_mo_380973
open MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace OMA.P_mo_380973

/-! Control lattice coordinates by the norms of their complex periods. -/

noncomputable def length₂ (p : ℤ × ℤ) : ℝ := |(p.1 : ℝ)| + |(p.2 : ℝ)|

noncomputable def length₄ (p : Lattice) : ℝ := length₂ p.1 + length₂ p.2

lemma length₂_nonneg (p : ℤ × ℤ) : 0 ≤ length₂ p := by
  unfold length₂
  positivity

lemma length₂_ge_one {p : ℤ × ℤ} (hp : p ≠ 0) : 1 ≤ length₂ p := by
  rcases p with ⟨a,b⟩
  have h : (1 : ℤ) ≤ |a| + |b| := by
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      exact hp (by simp [h.1, h.2])
    rcases hab with ha | hb
    · have hapos := abs_pos.mpr ha
      linarith [abs_nonneg b, (show 1 ≤ |a| by omega)]
    · have hbpos := abs_pos.mpr hb
      linarith [abs_nonneg a, (show 1 ≤ |b| by omega)]
  unfold length₂
  exact_mod_cast h

lemma length₄_ge_one {p : Lattice} (hp : p ≠ 0) : 1 ≤ length₄ p := by
  rcases p with ⟨p,q⟩
  by_cases h : p = 0
  · have hq : q ≠ 0 := fun e => hp (by simp [h,e])
    exact (length₂_ge_one hq).trans (le_add_of_nonneg_left (length₂_nonneg p))
  · exact (length₂_ge_one h).trans (le_add_of_nonneg_right (length₂_nonneg q))

lemma length₂_le_period {ρ : ℂ} (hρ : 0 < ρ.im) (p : ℤ × ℤ) :
    length₂ p ≤ (1 + (|ρ.re| + 1) / ρ.im) * ‖period ρ p‖ := by
  let u := period ρ p
  have him : u.im = (p.2 : ℝ) * ρ.im := by simp [u, period, Complex.mul_im]
  have hre : u.re = (p.1 : ℝ) + (p.2 : ℝ) * ρ.re := by
    simp [u, period, Complex.mul_re]
  have hb : |(p.2 : ℝ)| ≤ ‖u‖ / ρ.im := by
    apply (le_div_iff₀ hρ).mpr
    simpa [him, abs_mul, abs_of_pos hρ] using Complex.abs_im_le_norm u
  have ha : |(p.1 : ℝ)| ≤ |u.re| + |(p.2 : ℝ)| * |ρ.re| := by
    have he : (p.1 : ℝ) = u.re - (p.2 : ℝ) * ρ.re := by rw [hre]; ring
    calc
      |(p.1 : ℝ)| = |u.re - (p.2 : ℝ) * ρ.re| := congrArg abs he
      _ ≤ |u.re| + |(p.2 : ℝ) * ρ.re| := abs_sub _ _
      _ = _ := by rw [abs_mul]
  calc
    length₂ p = |(p.1 : ℝ)| + |(p.2 : ℝ)| := rfl
    _ ≤ ‖u‖ + |(p.2 : ℝ)| * (|ρ.re| + 1) := by
      linarith [Complex.abs_re_le_norm u]
    _ ≤ ‖u‖ + (‖u‖ / ρ.im) * (|ρ.re| + 1) := by gcongr
    _ = _ := by ring

lemma summable_length {c : ℝ} (hc : 0 < c) :
    Summable (fun p : Lattice => Real.exp (-c * length₄ p)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    simpa only [← Real.exp_nat_mul, mul_comm] using
      summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hi : Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using hn
  have hp : Summable (fun p : ℤ × ℤ => Real.exp (-c * length₂ p)) := by
    simp_rw [length₂, mul_add, Real.exp_add]
    exact hi.mul_of_nonneg hi (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  simp_rw [length₄, mul_add, Real.exp_add]
  exact hp.mul_of_nonneg hp (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)

lemma period_sub_center {ρ : ℂ} {p : Lattice} (hv : period ρ p.2 ≠ 0) (z : ℂ) :
    period ρ p.1 - z * period ρ p.2 = (center ρ p - z) * period ρ p.2 := by
  rw [sub_mul, center, div_mul_cancel₀ _ hv]

lemma im_center {ρ : ℂ} {p : Lattice} (_hv : period ρ p.2 ≠ 0) :
    (center ρ p).im = (determinant p : ℝ) * ρ.im / ‖period ρ p.2‖ ^ 2 := by
  rw [center, Complex.div_im, Complex.normSq_eq_norm_sq]
  simp [period, determinant, Complex.mul_re, Complex.mul_im]
  ring

lemma energy_center {ρ : ℂ} (hρ : 0 < ρ.im) {p : Lattice} (hv : period ρ p.2 ≠ 0)
    (hz : 0 < (center ρ p).im) :
    energy ρ (center ρ p) (star (center ρ p)) p = (determinant p : ℝ) := by
  rw [energy, period_sub_center hv, norm_mul]
  have he : ‖center ρ p - star (center ρ p)‖ = 2 * (center ρ p).im := by
    rw [Complex.star_def, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    exact abs_of_pos (by positivity)
  rw [he]
  have him := im_center hv
  have hvn := norm_pos_iff.mpr hv
  apply (div_eq_iff (by positivity)).mpr
  have h := (eq_div_iff (by positivity : ‖period ρ p.2‖ ^ 2 ≠ 0)).mp him
  linear_combination (4 * (center ρ p).im) * h

lemma gaussian_integrable {k : ℝ} (hk : 0 < k) :
    Integrable (fun z : ℂ => Real.exp (-k * ‖z‖ ^ 2)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (k : ℂ)) (by simpa using hk) 0 0
  simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h.norm

lemma gaussian_integral {k : ℝ} (hk : 0 < k) :
    (∫ z : ℂ, Real.exp (-k * ‖z‖ ^ 2)) = Real.pi / k := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hk, Complex.finrank_real_complex]
  norm_num


/-! Clip the imaginary part below the support of the test function. -/

noncomputable def height (δ : ℝ) (z : ℂ) : ℝ := max δ z.im

noncomputable def coefficient (ρ : ℂ) (δ : ℝ) (z : ℂ) : ℝ :=
  (4 * height δ z * ρ.im)⁻¹

noncomputable def err (ρ z : ℂ) (p : Lattice) : ℝ :=
  ‖period ρ p.1 - z * period ρ p.2‖ ^ 2

noncomputable def amplitude (ρ t : ℂ) (δ : ℝ) (φ : ℂ → ℂ) (p : Lattice) (z : ℂ) : ℂ :=
  φ z / (4 * (Real.pi : ℂ) * (height δ z : ℂ)) *
    Complex.exp (-t * (↑(coefficient ρ δ z * err ρ (star z) p)))

noncomputable def decayed (ρ t : ℂ) (δ : ℝ) (φ : ℂ → ℂ) (p : Lattice)
    (b : ℝ) (z : ℂ) : ℂ :=
  amplitude ρ t δ φ p z * (Real.exp (-b * coefficient ρ δ z * err ρ z p) : ℂ)

lemma height_pos {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : 0 < height δ z :=
  hδ.trans_le (le_max_left _ _)

lemma coefficient_pos {ρ : ℂ} {δ : ℝ} (hρ : 0 < ρ.im) (hδ : 0 < δ) (z : ℂ) :
    0 < coefficient ρ δ z := by
  unfold coefficient
  positivity [height_pos hδ z]

lemma coefficient_continuous {ρ : ℂ} {δ : ℝ} (hρ : 0 < ρ.im) (hδ : 0 < δ) :
    Continuous (coefficient ρ δ) := by
  unfold coefficient
  apply Continuous.inv₀
  · unfold height
    fun_prop
  · intro z
    positivity [height_pos hδ z]

lemma amplitude_continuous {ρ t : ℂ} {δ : ℝ} {φ : ℂ → ℂ} (hρ : 0 < ρ.im)
    (hδ : 0 < δ) (hφ : Continuous φ) (p : Lattice) :
    Continuous (amplitude ρ t δ φ p) := by
  have hc := coefficient_continuous hρ hδ
  have hh : Continuous (height δ) := by unfold height; fun_prop
  unfold amplitude err
  apply Continuous.mul
  · apply hφ.div (by fun_prop)
    intro z
    have hz : ((height δ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (height_pos hδ z).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hz
  · fun_prop

lemma coefficient_lower {ρ z : ℂ} {δ R : ℝ} (hρ : 0 < ρ.im) (hδ : 0 < δ)
    (hδR : δ ≤ R) (hz : z.im ≤ R) :
    (4 * R * ρ.im)⁻¹ ≤ coefficient ρ δ z := by
  unfold coefficient
  have hR := hδ.trans_le hδR
  have hh := height_pos hδ z
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  gcongr
  exact max_le hδR hz

lemma err_lower {ρ z : ℂ} {δ R K : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ z.im) (hR : ‖z‖ ≤ R) (hK : 0 < K)
    (hKl : ∀ p, length₂ p ≤ K * ‖period ρ p‖) {p : Lattice} (hp : p ≠ 0) :
    length₄ p ≤ 2 * (K * (1 + (R + 1) / (2 * δ))) ^ 2 *
      (err ρ (star z) p + err ρ z p) := by
  let u := period ρ p.1
  let v := period ρ p.2
  let x := ‖u - star z * v‖
  let y := ‖u - z * v‖
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hxy : 0 ≤ x + y := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hv : 2 * δ * ‖v‖ ≤ x + y := by
    have heq : (z - star z) * v = (u - star z * v) - (u - z * v) := by ring
    have hzi := hδ.trans_le hz
    have hn : ‖z - star z‖ = 2 * z.im := by
      rw [Complex.star_def, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      exact abs_of_pos (by positivity)
    calc
      _ ≤ (2 * z.im) * ‖v‖ := by gcongr
      _ = ‖(z - star z) * v‖ := by rw [norm_mul, hn]
      _ ≤ _ := heq ▸ norm_sub_le _ _
  have hu : ‖u‖ ≤ y + R * ‖v‖ := by
    calc
      ‖u‖ = ‖(u - z * v) + z * v‖ := by rw [sub_add_cancel]
      _ ≤ y + ‖z * v‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul]; gcongr
  have huv : ‖u‖ + ‖v‖ ≤ (1 + (R + 1) / (2 * δ)) * (x + y) := by
    have hv' : ‖v‖ ≤ (x + y) / (2 * δ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hv]
    calc
      _ ≤ y + (R + 1) * ‖v‖ := by linarith only [hu]
      _ ≤ (x + y) + (R + 1) * ((x + y) / (2 * δ)) := by
        gcongr
        exact le_add_of_nonneg_left (norm_nonneg _)
      _ = _ := by ring
  let A := K * (1 + (R + 1) / (2 * δ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hl : length₄ p ≤ A * (x + y) := calc
    _ ≤ K * (‖u‖ + ‖v‖) := by
      unfold length₄
      linarith only [hKl p.1, hKl p.2]
    _ ≤ _ := by dsimp [A]; rw [mul_assoc]; gcongr
  have hsq : length₄ p ^ 2 ≤ (A * (x + y)) ^ 2 := by
    gcongr
    exact (zero_le_one.trans (length₄_ge_one hp))
  have hl' := length₄_ge_one hp
  have he : (x + y)^2 ≤ 2 * (x^2 + y^2) := by nlinarith only [sq_nonneg (x-y)]
  have hh : A^2 * (x + y)^2 ≤ A^2 * (2 * (x^2 + y^2)) := by gcongr
  change length₄ p ≤ 2 * A^2 * (x^2 + y^2)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl') (zero_le_one.trans hl'), hsq, hh]

lemma decayed_eq {ρ t : ℂ} {δ : ℝ} {φ : ℂ → ℂ}
    (hs : ∀ z, φ z ≠ 0 → δ ≤ z.im) (p : Lattice) (b : ℝ) (z : ℂ) :
    term ρ t b p z * φ z = (t + (b : ℂ)) * decayed ρ t δ φ p b z := by
  by_cases h : φ z = 0
  · simp [decayed, amplitude, h]
  have hz : height δ z = z.im := max_eq_right (hs _ h)
  unfold term decayed amplitude energy coefficient err
  rw [hz, Complex.ofReal_exp, sub_eq_add_neg, Complex.exp_add]
  have he (w : ℂ) :
      (4 * z.im * ρ.im)⁻¹ * ‖period ρ p.1 - w * period ρ p.2‖ ^ 2 =
        ‖period ρ p.1 - w * period ρ p.2‖ ^ 2 / (4 * z.im * ρ.im) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  have hx : -b * (4 * z.im * ρ.im)⁻¹ * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 =
      -(b * (‖period ρ p.1 - z * period ρ p.2‖ ^ 2 / (4 * z.im * ρ.im))) := by
    rw [div_eq_mul_inv]
    ring
  rw [hx, Complex.ofReal_neg, Complex.ofReal_mul]
  ring


lemma amplitude_norm {ρ t z : ℂ} {δ : ℝ} {φ : ℂ → ℂ} (hδ : 0 < δ)
    (p : Lattice) :
    ‖amplitude ρ t δ φ p z‖ =
      ‖φ z‖ / (4 * Real.pi * height δ z) *
        Real.exp (-t.re * (coefficient ρ δ z * err ρ (star z) p)) := by
  simp [amplitude, Complex.norm_exp, Complex.mul_re, abs_of_pos,
    height_pos hδ z, Real.pi_pos]

lemma exp_split_bound {P Q c e L b tr : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (htr : c ≤ tr) (hb : c ≤ b / 2)
    (_hc : 0 ≤ c) (he : e * L ≤ c * (P + Q)) :
    Real.exp (-tr * P) * Real.exp (-b * Q) ≤
      Real.exp (-e * L) * Real.exp (-(b / 2) * Q) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr htr) hP,
    mul_nonneg (sub_nonneg.mpr hb) hQ]

/-! Rescale each Gaussian about its center using planar Lebesgue measure. -/

lemma integral_scaled (f : ℂ → ℂ) (z : ℂ) {b : ℝ} (hb : 0 < b) :
    (∫ w : ℂ, f (z + (Real.sqrt b)⁻¹ • w)) = (b : ℂ) * (∫ w : ℂ, f w) := by
  rw [Measure.integral_comp_smul_of_nonneg (μ := volume) (f := fun w => f (z + w))
    _ (hR := by positivity), Complex.finrank_real_complex, inv_pow, inv_inv, Real.sq_sqrt hb.le,
    integral_add_left_eq_self, Complex.real_smul]

noncomputable def rescaled (ρ t : ℂ) (δ : ℝ) (φ : ℂ → ℂ) (p : Lattice) (b : ℝ)
    (w : ℂ) : ℂ :=
  let z := center ρ p + (Real.sqrt b)⁻¹ • w
  amplitude ρ t δ φ p z *
    (Real.exp (-(coefficient ρ δ z * ‖period ρ p.2‖ ^ 2) * ‖w‖ ^ 2) : ℂ)

lemma scaled_err {ρ : ℂ} {p : Lattice} (hv : period ρ p.2 ≠ 0) {b : ℝ} (hb : 0 < b)
    (w : ℂ) :
    b * err ρ (center ρ p + (Real.sqrt b)⁻¹ • w) p =
      ‖period ρ p.2‖ ^ 2 * ‖w‖ ^ 2 := by
  unfold err
  rw [period_sub_center hv, sub_add_cancel_left, norm_mul, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt b)⁻¹)]
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hb.le]
  field_simp

lemma rescaled_eq {ρ t : ℂ} {δ b : ℝ} {φ : ℂ → ℂ} {p : Lattice}
    (hv : period ρ p.2 ≠ 0) (hb : 0 < b) (w : ℂ) :
    decayed ρ t δ φ p b (center ρ p + (Real.sqrt b)⁻¹ • w) =
      rescaled ρ t δ φ p b w := by
  unfold decayed rescaled
  congr 3
  linear_combination -coefficient ρ δ (center ρ p + (Real.sqrt b)⁻¹ • w) * scaled_err hv hb w

lemma rescaled_limit {ρ t : ℂ} {δ a U : ℝ} {φ : ℂ → ℂ} {p : Lattice}
    (hρ : 0 < ρ.im) (hδ : 0 < δ) (hφ : Continuous φ)
    (ha : 0 < a) (hU : 0 ≤ U) (hv : period ρ p.2 ≠ 0)
    (hUφ : ∀ z, ‖amplitude ρ t δ φ p z‖ ≤ U)
    (hcoef : ∀ z, φ z ≠ 0 → a ≤ coefficient ρ δ z) :
    Tendsto (fun b : ℝ => (b : ℂ) * ∫ z : ℂ, decayed ρ t δ φ p b z) atTop
      (𝓝 (((Real.pi / (coefficient ρ δ (center ρ p) * ‖period ρ p.2‖ ^ 2) : ℝ) : ℂ) *
        amplitude ρ t δ φ p (center ρ p))) := by
  let z₀ := center ρ p
  let V := ‖period ρ p.2‖ ^ 2
  have hV : 0 < V := by dsimp [V]; positivity [norm_pos_iff.mpr hv]
  have hcont := amplitude_continuous (t := t) hρ hδ hφ p
  have hc := coefficient_continuous hρ hδ
  have hbound : ∀ b w, ‖rescaled ρ t δ φ p b w‖ ≤ U * Real.exp (-(a * V) * ‖w‖^2) := by
    intro b w
    let z := z₀ + (Real.sqrt b)⁻¹ • w
    by_cases hz : φ z = 0
    · have he : rescaled ρ t δ φ p b w = 0 := by
        change amplitude ρ t δ φ p z * _ = 0
        simp [amplitude, hz]
      rw [he, norm_zero]
      positivity
    · change ‖amplitude ρ t δ φ p z * (Real.exp (-(coefficient ρ δ z * V) * ‖w‖^2) : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply mul_le_mul (hUφ z) _ (Real.exp_nonneg _) hU
      apply Real.exp_le_exp.mpr
      have h := hcoef z hz
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ V * ‖w‖^2 by positivity)]
  have hdct : Tendsto (fun b => ∫ w : ℂ, rescaled ρ t δ φ p b w) atTop
      (𝓝 (∫ w : ℂ,
        amplitude ρ t δ φ p z₀ * (Real.exp (-(coefficient ρ δ z₀ * V) * ‖w‖^2) : ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun w : ℂ => U * Real.exp (-(a * V) * ‖w‖^2))
    · exact Eventually.of_forall fun b =>
        (show Continuous (rescaled ρ t δ φ p b) by unfold rescaled; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun b => ae_of_all _ (hbound b)
    · exact (gaussian_integrable (mul_pos ha hV)).const_mul U
    · apply ae_of_all
      intro w
      have hi : Tendsto (fun b : ℝ => (Real.sqrt b)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      have hz : Tendsto (fun b : ℝ => z₀ + (Real.sqrt b)⁻¹ • w) atTop (𝓝 z₀) := by
        have hh := (tendsto_const_nhds (x := z₀)).add
          (hi.smul (tendsto_const_nhds (x := w)))
        rwa [zero_smul, add_zero] at hh
      have hw : Continuous (fun z : ℂ =>
          amplitude ρ t δ φ p z * (Real.exp (-(coefficient ρ δ z * V) * ‖w‖^2) : ℂ)) := by
        fun_prop
      exact hw.continuousAt.tendsto.comp hz
  have heval :
      (∫ w : ℂ,
        amplitude ρ t δ φ p z₀ * (Real.exp (-(coefficient ρ δ z₀ * V) * ‖w‖^2) : ℂ)) =
      ((Real.pi / (coefficient ρ δ z₀ * V) : ℝ) : ℂ) * amplitude ρ t δ φ p z₀ := by
    rw [integral_const_mul, integral_complex_ofReal, gaussian_integral (mul_pos (coefficient_pos hρ hδ _) hV)]
    exact mul_comm _ _
  rw [heval] at hdct
  apply hdct.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  rw [← integral_scaled (decayed ρ t δ φ p b) z₀ hb]
  exact integral_congr_ae (ae_of_all _ fun w => (rescaled_eq hv hb w).symm)


lemma norm_integral_gaussian_bound {f : ℂ → ℂ} {C k : ℝ} (hk : 0 < k)
    (hf : ∀ z, ‖f z‖ ≤ C * Real.exp (-k * ‖z‖ ^ 2)) :
    ‖∫ z, f z‖ ≤ C * (Real.pi / k) := by
  have h := norm_integral_le_of_norm_le ((gaussian_integrable hk).const_mul C) (ae_of_all _ hf)
  rwa [integral_const_mul, gaussian_integral hk] at h

lemma real_prefactor_bound {z : ℂ} {δ M : ℝ} {φ : ℂ → ℂ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hφ : ‖φ z‖ ≤ M) :
    ‖φ z‖ / (4 * Real.pi * height δ z) ≤ M / (4 * Real.pi * δ) := by
  gcongr
  exact le_max_left _ _

lemma norm_decayed_bound {ρ t z : ℂ} {δ M b c e : ℝ} {φ : ℂ → ℂ} {p : Lattice}
    (hρ : 0 < ρ.im) (hδ : 0 < δ) (hM : 0 ≤ M) (hφ : ‖φ z‖ ≤ M)
    (htr : c ≤ t.re) (hb : c ≤ b / 2) (hc : 0 ≤ c)
    (he : e * length₄ p ≤ c * (coefficient ρ δ z *
      (err ρ (star z) p + err ρ z p))) :
    ‖decayed ρ t δ φ p b z‖ ≤
      M / (4 * Real.pi * δ) * Real.exp (-e * length₄ p) *
        Real.exp (-(b / 2) * coefficient ρ δ z * err ρ z p) := by
  rw [decayed, norm_mul, amplitude_norm hδ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
    mul_assoc (‖φ z‖ / (4 * Real.pi * height δ z)),
    mul_assoc (M / (4 * Real.pi * δ))]
  apply mul_le_mul (real_prefactor_bound hδ hM hφ) _ (by positivity) (by positivity)
  simp only [mul_assoc]
  exact exp_split_bound (by unfold err; positivity [coefficient_pos hρ hδ z])
    (by unfold err; positivity [coefficient_pos hρ hδ z]) htr hb hc (by rwa [← mul_add])

lemma zero_period_bound {ρ t : ℂ} {δ a k R β : ℝ} {φ : ℂ → ℂ} {p : Lattice}
    (_hk : 0 < k)
    (hs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R)
    (h : ∀ b ≥ β, ∀ z, φ z ≠ 0 →
      ‖decayed ρ t δ φ p b z‖ ≤ a * Real.exp (-b * k))
    (ha : 0 ≤ a) (_hR : 0 ≤ R) {b : ℝ} (hb : 0 ≤ b) (hβ : β ≤ b) :
    ‖(b : ℂ) * ∫ z : ℂ, decayed ρ t δ φ p b z‖ ≤
      (a * Real.exp (R^2) * (Real.pi / 1)) * (b * Real.exp (-b * k)) := by
  have hbound : ∀ z, ‖decayed ρ t δ φ p b z‖ ≤
      (a * Real.exp (-b * k) * Real.exp (R^2)) * Real.exp (-(1:ℝ) * ‖z‖ ^ 2) := by
    intro z
    by_cases hz : φ z = 0
    · rw [show decayed ρ t δ φ p b z = 0 by simp [decayed, amplitude, hz], norm_zero]
      positivity
    have hr : ‖z‖ ^ 2 ≤ R^2 := by gcongr; exact hs z hz
    calc
      _ ≤ a * Real.exp (-b * k) := h b hβ z hz
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        conv_lhs => rw [← mul_one (a * Real.exp (-b * k))]
        gcongr
        exact Real.one_le_exp (by linarith only [hr])
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
  calc
    _ ≤ b * ((a * Real.exp (-b * k) * Real.exp (R^2)) * (Real.pi / 1)) := by
      gcongr
      exact norm_integral_gaussian_bound one_pos hbound
    _ = _ := by ring

lemma exp_decay_bound {k b : ℝ} (hk : 0 < k) :
    b * Real.exp (-b * k) ≤ 1 / k := by
  apply (le_div_iff₀ hk).mpr
  calc
    _ = (b * k) * Real.exp (-(b * k)) := by ring_nf
    _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

lemma exp_decay_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun b : ℝ => b * Real.exp (-b * k)) atTop (𝓝 0) := by
  simpa [Real.rpow_one, mul_comm] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk

lemma evaluate_atom {ρ t : ℂ} {δ : ℝ} {φ : ℂ → ℂ} {p : Lattice}
    (hρ : 0 < ρ.im) (hδ : 0 < δ) (hv : period ρ p.2 ≠ 0)
    (hs : ∀ z, φ z ≠ 0 → δ ≤ z.im) :
    ((Real.pi / (coefficient ρ δ (center ρ p) * ‖period ρ p.2‖ ^ 2) : ℝ) : ℂ) *
      amplitude ρ t δ φ p (center ρ p) = atom ρ t φ p := by
  let z := center ρ p
  by_cases hφ : φ z = 0
  · unfold atom
    split <;> simp [amplitude, show φ (center ρ p) = 0 from hφ]
  have hy := hs _ hφ
  have hz := hδ.trans_le hy
  have hheight : height δ z = z.im := max_eq_right hy
  have hv_pos := norm_pos_iff.mpr hv
  have hi := im_center hv
  change z.im = _ at hi
  have him := (eq_div_iff (by positivity : ‖period ρ p.2‖ ^ 2 ≠ 0)).mp hi
  have hD : 0 < (determinant p : ℝ) := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hρ.le
    nlinarith only [him, hn, mul_pos hz (sq_pos_of_pos hv_pos)]
  have hDi : 0 < determinant p := by exact_mod_cast hD
  have he : coefficient ρ δ z * err ρ (star z) p = (determinant p : ℝ) := by
    have he := energy_center hρ hv hz
    unfold coefficient err energy at *
    rw [hheight, ← div_eq_inv_mul]
    exact he
  have hcoeff : (Real.pi / (coefficient ρ δ z * ‖period ρ p.2‖ ^ 2)) /
      (4 * Real.pi * height δ z) = z.im / (determinant p : ℝ) := by
    unfold coefficient
    rw [hheight]
    field_simp [hρ.ne', hz.ne', hv_pos.ne', hD.ne', Real.pi_ne_zero]
    linear_combination -him
  unfold atom amplitude
  rw [if_pos hDi]
  change (↑(Real.pi / (coefficient ρ δ z * ‖period ρ p.2‖ ^ 2)) : ℂ) *
    (φ z / (4 * ↑Real.pi * ↑(height δ z)) *
      Complex.exp (-t * ↑(coefficient ρ δ z * err ρ (star z) p))) =
    (↑z.im : ℂ) / ↑(determinant p) * Complex.exp (-t * ↑(determinant p)) * φ z
  rw [he, Complex.ofReal_intCast]
  have hc := congrArg Complex.ofReal hcoeff
  push_cast at hc
  rw [← hc]
  push_cast
  ring


/-! Sum the tested terms using a uniform lattice estimate. -/

noncomputable def pairing (ρ t : ℂ) (δ : ℝ) (φ : ℂ → ℂ) (b : ℝ) (p : Lattice) : ℂ :=
  if p = 0 then 0 else (b : ℂ) * ∫ z : ℂ, decayed ρ t δ φ p b z

lemma pairing_eq {ρ t : ℂ} {δ : ℝ} {φ : ℂ → ℂ}
    (hs : ∀ z, φ z ≠ 0 → δ ≤ z.im) {b : ℝ} (hb : 0 < b) (p : Lattice) :
    (if p = 0 then 0 else ∫ z : ℂ, term ρ t b p z * φ z) =
      (1 + t / (b : ℂ)) * pairing ρ t δ φ b p := by
  by_cases hp : p = 0
  · simp [hp, pairing]
  simp only [pairing, if_neg hp]
  simp_rw [decayed_eq hs p b]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  ring

lemma partition_limit : type_of% @OMA.S_mo_380973.main := by
  constructor
  · intro ρ τ t b _ _
    simp [term, energy, period]
  intro ρ t hρ ht φ δ R hφ hδ hsupport
  let R₀ := max δ R
  have hδR : δ ≤ R₀ := le_max_left _ _
  have hR₀ : 0 < R₀ := hδ.trans_le hδR
  have hs (z : ℂ) (hz : φ z ≠ 0) : δ ≤ z.im ∧ ‖z‖ ≤ R₀ :=
    ⟨(hsupport z hz).1, (hsupport z hz).2.trans (le_max_right _ _)⟩
  let K := 1 + (|ρ.re| + 1) / ρ.im
  have hK : 0 < K := by dsimp [K]; positivity
  have hKl := length₂_le_period hρ
  have hperiod (p : ℤ × ℤ) (hp : p ≠ 0) : K⁻¹ ≤ ‖period ρ p‖ := by
    rw [← one_div]
    apply (div_le_iff₀ hK).mpr
    rw [mul_comm]
    exact (length₂_ge_one hp).trans (hKl p)
  have hp0 (p : ℤ × ℤ) : period ρ p = 0 ↔ p = 0 := by
    constructor
    · intro hv
      by_contra hp
      have hh := hperiod p hp
      rw [hv, norm_zero] at hh
      exact (not_le_of_gt (inv_pos.mpr hK)) hh
    · rintro rfl
      simp [period]
  let a := (4 * R₀ * ρ.im)⁻¹
  let H := 2 * (K * (1 + (R₀ + 1) / (2 * δ))) ^ 2
  let k := a * (K⁻¹)^2 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hcoef (z : ℂ) (hz : φ z ≠ 0) : a ≤ coefficient ρ δ z :=
    coefficient_lower hρ hδ hδR ((Complex.im_le_norm z).trans (hs z hz).2)
  have hkernel (q : ℤ × ℤ) (hq : q ≠ 0) (z : ℂ) (hz : φ z ≠ 0) :
      k ≤ coefficient ρ δ z * ‖period ρ q‖^2 / 2 := by
    dsimp [k]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul (hcoef z hz)
      (pow_le_pow_left₀ (inv_nonneg.mpr hK.le) (hperiod q hq) 2)
      (sq_nonneg _) (coefficient_pos hρ hδ z).le
  have hcpt := isCompact_closedBall (0 : ℂ) R₀
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn hφ.continuousOn
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hφM (z : ℂ) : ‖φ z‖ ≤ M := by
    by_cases he : φ z = 0
    · simpa [he] using hM
    · exact (hM₀ z (by simpa [Metric.mem_closedBall, dist_zero_right] using (hs z he).2)).trans
        (le_max_right _ _)
  let C := M / (4 * Real.pi * δ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA (p : Lattice) (z : ℂ) : ‖amplitude ρ t δ φ p z‖ ≤ C := by
    rw [amplitude_norm hδ]
    have he : Real.exp (-t.re * (coefficient ρ δ z * err ρ (star z) p)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      unfold err
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (by
        positivity [coefficient_pos hρ hδ z])
    calc
      _ ≤ C * 1 := mul_le_mul (real_prefactor_bound hδ hM (hφM z)) he (by positivity) hC
      _ = C := mul_one _
  let decay (β : ℝ) := min t.re (β / 2) * a / H
  have hdecay (β : ℝ) (hβ : 0 < β) : 0 < decay β := by dsimp [decay]; positivity
  let major (β : ℝ) (p : Lattice) := C * Real.exp (-decay β * length₄ p)
  have hmajor (β : ℝ) (p : Lattice) : 0 ≤ major β p := by dsimp [major]; positivity
  have hpoint {β b : ℝ} (hβ : 0 < β) (hb : β ≤ b)
      {p : Lattice} (hp : p ≠ 0) {z : ℂ} (hz : φ z ≠ 0) :
      ‖decayed ρ t δ φ p b z‖ ≤ major β p *
        Real.exp (-(b / 2) * coefficient ρ δ z * err ρ z p) := by
    apply norm_decayed_bound (c := min t.re (β / 2)) (e := decay β)
      hρ hδ hM (hφM z) (min_le_left _ _)
      ((min_le_right _ _).trans (by linarith only [hb])) (by positivity)
    have hel := err_lower hδ (hs z hz).1 (hs z hz).2 hK hKl hp
    change length₄ p ≤ H * (err ρ (star z) p + err ρ z p) at hel
    have hcross : length₄ p / H ≤ err ρ (star z) p + err ρ z p := by
      apply (div_le_iff₀ hH).mpr
      simpa [mul_comm] using hel
    let c := min t.re (β/2)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    change c * a / H * length₄ p ≤ _
    calc
      _ = c * (a * (length₄ p / H)) := by ring
      _ ≤ c * (a * (err ρ (star z) p + err ρ z p)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hcoef z hz) (by unfold err; positivity)) hc
  have hzero {β : ℝ} (hβ : 0 < β) {p : Lattice} (hp : p ≠ 0)
      (hv : period ρ p.2 = 0) :
      ∀ b ≥ β, ∀ z, φ z ≠ 0 →
        ‖decayed ρ t δ φ p b z‖ ≤ major β p * Real.exp (-b * k) := by
    intro b hb z hz
    have hq : p.1 ≠ 0 := by
      intro h
      exact hp (Prod.ext h ((hp0 _).mp hv))
    have he : err ρ z p = ‖period ρ p.1‖ ^ 2 := by simp [err, hv]
    have hk' := hkernel p.1 hq z hz
    calc
      _ ≤ _ := hpoint hβ hb hp hz
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hmajor β p)
        rw [he]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (hβ.le.trans hb) (sub_nonneg.mpr hk')]
  have hbound {β : ℝ} (hβ : 0 < β) (b : ℝ) (hb : β ≤ b) (p : Lattice) :
      ‖pairing ρ t δ φ b p‖ ≤
        major β p * (Real.pi / k + Real.exp (R₀^2) * (Real.pi / 1) / k) := by
    by_cases hp : p = 0
    · rw [pairing, if_pos hp, norm_zero]
      positivity [hmajor β p]
    rw [pairing, if_neg hp]
    rcases eq_or_ne (period ρ p.2) 0 with hv | hv
    · have h := zero_period_bound hk (fun z hz => (hs z hz).2) (hzero hβ hp hv)
          (hmajor β p) hR₀.le (hβ.le.trans hb) hb
      calc
        _ ≤ _ := h
        _ ≤ (major β p * Real.exp (R₀^2) * (Real.pi / 1)) * (1 / k) := by
          exact mul_le_mul_of_nonneg_left (exp_decay_bound hk) (by positivity [hmajor β p])
        _ = major β p * (Real.exp (R₀^2) * (Real.pi / 1) / k) := by ring
        _ ≤ _ := by
          rw [mul_add]
          exact le_add_of_nonneg_left (by positivity [hmajor β p])
    · rw [← integral_scaled (decayed ρ t δ φ p b) (center ρ p) (hβ.trans_le hb)]
      apply le_trans (norm_integral_gaussian_bound (C := major β p) hk ?_)
      · rw [mul_add]
        exact le_add_of_nonneg_right (by positivity [hmajor β p])
      intro w
      let z := center ρ p + (Real.sqrt b)⁻¹ • w
      by_cases hz : φ z = 0
      · rw [show decayed ρ t δ φ p b z = 0 by simp [decayed, amplitude, hz], norm_zero]
        positivity [hmajor β p]
      have hq := fun he : p.2 = 0 => hv ((hp0 _).mpr he)
      have hk' := hkernel p.2 hq z hz
      have he := scaled_err hv (hβ.trans_le hb) w
      change b * err ρ z p = _ at he
      calc
        _ ≤ _ := hpoint hβ hb hp hz
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (hmajor β p)
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_nonneg (sq_nonneg ‖w‖) (sub_nonneg.mpr hk'),
            (show -(b/2) * coefficient ρ δ z * err ρ z p =
              -(coefficient ρ δ z / 2) * (b * err ρ z p) by ring),
            congrArg (fun x => -(coefficient ρ δ z / 2) * x) he]
  have hsum (β : ℝ) (hβ : 0 < β) : Summable (fun p : Lattice =>
      major β p * (Real.pi / k + Real.exp (R₀^2) * (Real.pi / 1) / k)) :=
    ((summable_length (hdecay β hβ)).mul_left C).mul_right _
  have hterm (p : Lattice) :
      Tendsto (fun b => pairing ρ t δ φ b p) atTop (𝓝 (atom ρ t φ p)) := by
    by_cases hp : p = 0
    · subst p
      simp [pairing, atom, determinant]
    simp only [pairing, if_neg hp]
    rcases eq_or_ne (period ρ p.2) 0 with hv | hv
    · have hq := (hp0 _).mp hv
      rw [show atom ρ t φ p = 0 by simp [atom, determinant, hq]]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim := (tendsto_const_nhds (x := major 1 p * Real.exp (R₀^2) * (Real.pi / 1))).mul
        (exp_decay_limit hk)
      rw [mul_zero] at hlim
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
        exact zero_period_bound hk (fun z hz => (hs z hz).2) (hzero one_pos hp hv)
          (hmajor 1 p) hR₀.le (zero_le_one.trans hb) hb
    · rw [← evaluate_atom hρ hδ hv (fun z hz => (hs z hz).1)]
      exact rescaled_limit hρ hδ hφ ha hC hv (hA p) hcoef
  have hbig : ∀ᶠ b : ℝ in atTop, ∀ p, ‖pairing ρ t δ φ b p‖ ≤
      major 1 p * (Real.pi / k + Real.exp (R₀^2) * (Real.pi / 1) / k) :=
    (eventually_ge_atTop 1).mono fun b hb p => hbound one_pos b hb p
  refine ⟨(hsum 1 one_pos).of_norm_bounded (fun p =>
    le_of_tendsto ((hterm p).norm) (hbig.mono fun b hb => hb p)), ?_, ?_⟩
  · intro b hb
    simp_rw [pairing_eq (fun z hz => (hs z hz).1) hb]
    exact ((hsum b hb).of_norm_bounded (hbound hb b le_rfl)).mul_left _
  have hseries := tendsto_tsum_of_dominated_convergence (hsum 1 one_pos) hterm hbig
  have hfac : Tendsto (fun b : ℝ => (1 : ℂ) + t / (b : ℂ)) atTop (𝓝 1) := by
    have h0 := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0))
    have hh := tendsto_const_nhds (x := (1 : ℂ)) |>.add ((tendsto_const_nhds (x := t)).mul h0)
    simpa [div_eq_mul_inv, Function.comp_def] using hh
  have hfinal := hfac.mul hseries
  rw [one_mul] at hfinal
  apply hfinal.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  rw [← tsum_mul_left]
  exact tsum_congr (fun p => (pairing_eq (fun z hz => (hs z hz).1) hb p).symm)

end OMA.P_mo_380973

theorem OMA.solution : type_of% @OMA.S_mo_380973.main := by
  exact OMA.P_mo_380973.partition_limit
