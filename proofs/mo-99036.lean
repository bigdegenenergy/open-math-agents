import OMAStatements.S_mo_99036

open OMA.S_mo_99036

namespace OMA.P_mo_99036

open Real Set

lemma lower (f : ℝ → ℝ) (a b c m : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) (h0 : ∀ x ∈ Icc a c, 0 ≤ f x)
    (hm : ∀ x ∈ Icc b c, m ≤ f x) : m * (c - b) ≤ ∫ x in a..c, f x := by
  have i1 : IntervalIntegrable f MeasureTheory.volume a b :=
    (hf.mono (Icc_subset_Icc_right hbc)).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable f MeasureTheory.volume b c :=
    (hf.mono (Icc_subset_Icc_left hab)).intervalIntegrable_of_Icc hbc
  have h1 : 0 ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_nonneg hab (fun x hx => h0 x ⟨hx.1, hx.2.trans hbc⟩)
  have h2 : ∫ _x in b..c, m ≤ ∫ x in b..c, f x :=
    intervalIntegral.integral_mono_on hbc intervalIntegrable_const i2 hm
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h3 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  linarith

lemma upper (f : ℝ → ℝ) (a c M : ℝ) (hac : a ≤ c) (hf : ContinuousOn f (Icc a c))
    (hM : ∀ x ∈ Icc a c, f x ≤ M) : ∫ x in a..c, f x ≤ M * (c - a) := by
  have h : ∫ x in a..c, f x ≤ ∫ _x in a..c, M :=
    intervalIntegral.integral_mono_on hac (hf.intervalIntegrable_of_Icc hac)
      intervalIntegrable_const hM
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

lemma cont_both (r : ℝ → ℝ) (hr : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r (Ioo 0 π))
    (a b : ℝ) (ha : 0 < a) (hb : b < π) (hpos : ∀ θ ∈ Icc a b, 0 < r θ) :
    ContinuousOn (fun θ => 1 / (sin θ ^ 2 * √(1 + (deriv r θ / r θ) ^ 2))) (Icc a b) ∧
    ContinuousOn (fun θ => (1 / √(r θ ^ 2 + deriv r θ ^ 2)) * (r θ ^ 2 / sin θ ^ 2))
      (Icc a b) := by
  have hsub : Icc a b ⊆ Ioo 0 π := fun x hx =>
    ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    first | exact mod_cast le_top | simp | decide
  have hd : ContinuousOn (deriv r) (Icc a b) :=
    (hr.continuousOn_deriv_of_isOpen isOpen_Ioo hone).mono hsub
  have hc : ContinuousOn r (Icc a b) := hr.continuousOn.mono hsub
  have hs : ContinuousOn (fun θ : ℝ => sin θ ^ 2) (Icc a b) :=
    (Real.continuous_sin.pow 2).continuousOn
  have hsp : ∀ θ ∈ Icc a b, 0 < sin θ := fun θ hθ =>
    sin_pos_of_pos_of_lt_pi (hsub hθ).1 (hsub hθ).2
  have hq : ContinuousOn (fun θ => deriv r θ / r θ) (Icc a b) :=
    hd.div hc (fun θ hθ => (hpos θ hθ).ne')
  have h1 : ContinuousOn (fun θ => √(1 + (deriv r θ / r θ) ^ 2)) (Icc a b) :=
    (continuousOn_const.add (hq.pow 2)).sqrt
  have h2 : ContinuousOn (fun θ => √(r θ ^ 2 + deriv r θ ^ 2)) (Icc a b) :=
    ((hc.pow 2).add (hd.pow 2)).sqrt
  refine ⟨continuousOn_const.div (hs.mul h1) ?_,
    (continuousOn_const.div h2 ?_).mul ((hc.pow 2).div hs ?_)⟩
  · intro θ hθ
    exact (mul_pos (pow_pos (hsp θ hθ) 2) (Real.sqrt_pos.mpr (by positivity))).ne'
  · intro θ hθ
    exact (Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg (pow_pos (hpos θ hθ) 2) (sq_nonneg _))).ne'
  · intro θ hθ
    exact (pow_pos (hsp θ hθ) 2).ne'

lemma small (θ : ℝ) (h0 : 0 < θ) (h2 : θ ≤ 1 / 100000) :
    θ * (1 - 1 / 10000000000) ≤ sin θ ∧ sin θ ≤ θ ∧ 1 - 1 / 10000000000 ≤ cos θ := by
  have hs1 := Real.sin_lt h0
  have hs2 := Real.sin_gt_sub_cube h0
  have hk2 : 1 - θ ^ 2 / 2 ≤ cos θ := Real.one_sub_sq_div_two_le_cos
  have hθ2 : θ ^ 2 ≤ 1 / 10000000000 := by
    have := mul_le_mul h2 h2 h0.le (by norm_num : (0:ℝ) ≤ 1 / 100000)
    nlinarith [this]
  have hθ3 : θ ^ 3 ≤ θ * (1 / 10000000000) := by
    have := mul_le_mul_of_nonneg_left hθ2 h0.le
    nlinarith [this]
  exact ⟨by linarith, hs1.le, by linarith⟩

lemma key (y θ s k : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 1000) (hθ : y = 1 - 100000 * θ)
    (hs1 : s ≤ θ) (hs2 : θ * (1 - 1 / 10000000000) ≤ s) (hk1 : k ≤ 1)
    (hk2 : 1 - 1 / 10000000000 ≤ k) :
    |(100000 - 1200000 * y ^ 2) * s - (100000 * θ + 4 * y ^ 3) * k|
      ≤ 2 * ((100000 * θ + 4 * y ^ 3) * s) := by
  have hθ' : θ = (1 - y) / 100000 := by linarith
  subst hθ'
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hyy : y ^ 2 ≤ y * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left hy1 hy0
    nlinarith [this]
  have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
  have hy3' : y ^ 3 ≤ y ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left hy1 hy2
    nlinarith [this]
  have hG0 : (999:ℝ) / 1000 ≤ 100000 * ((1 - y) / 100000) + 4 * y ^ 3 := by linarith
  have hGnn : (0:ℝ) ≤ 100000 * ((1 - y) / 100000) + 4 * y ^ 3 := by linarith
  have hP0 : (0:ℝ) ≤ 100000 - 1200000 * y ^ 2 := by linarith
  have hθnn : (0:ℝ) ≤ (1 - y) / 100000 := by linarith
  have a1 := mul_le_mul_of_nonneg_left hs1 hP0
  have a2 := mul_le_mul_of_nonneg_left hs2 hP0
  have a3 := mul_le_mul_of_nonneg_left hk1 hGnn
  have a4 := mul_le_mul_of_nonneg_left hk2 hGnn
  have a5 := mul_le_mul_of_nonneg_left hs2 hGnn
  have a6 := mul_le_mul_of_nonneg_right hG0 hθnn
  rw [abs_le]
  constructor <;> linarith

lemma aux2 (G s : ℝ) (hs : s ≠ 0) : 2 * (G / s) * s ^ 2 = 2 * (G * s) := by
  first
    | (rw [show 2 * (G / s) * s ^ 2 = 2 * (G * s) * (s / s) by ring, div_self hs, mul_one])
    | (field_simp; ring)
    | (field_simp; done)

lemma auxX (k s : ℝ) (hs : s ≠ 0) : -(k / s ^ 2) / (1 / s) = -(k / s) := by
  first
    | (rw [div_div_eq_mul_div, div_one,
        show -(k / s ^ 2) * s = -(k / s) * (s / s) by ring, div_self hs, mul_one])
    | (field_simp; ring)
    | (field_simp; done)

lemma auxS (k s : ℝ) (hs : s ≠ 0) : s ^ 2 * (k / s) = s * k := by
  first
    | (rw [show s ^ 2 * (k / s) = s * k * (s / s) by ring, div_self hs, mul_one])
    | (field_simp; ring)
    | (field_simp; done)

lemma auxC (k s : ℝ) (hk : k ≠ 0) (hs : s ≠ 0) :
    1 / (k / s ^ 2) * ((1 / s) ^ 2 / s ^ 2) = 1 / (k * s ^ 2) := by
  first
    | (rw [one_div_div,
        show s ^ 2 / k * ((1 / s) ^ 2 / s ^ 2) = 1 / (k * s ^ 2) * (s / s) ^ 2 by ring,
        div_self hs, one_pow, mul_one])
    | (field_simp; ring)
    | (field_simp; done)

lemma r_deriv (r : ℝ → ℝ)
    (hr : ∀ θ, r θ = (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / sin θ)
    (θ : ℝ) (hs : sin θ ≠ 0) :
    deriv r θ = ((100000 - 1200000 * (1 - 100000 * θ) ^ 2) * sin θ
      - (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) * cos θ) / sin θ ^ 2 := by
  have hfun : r = fun θ => (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / sin θ := funext hr
  have h := ((hasDerivAt_id' θ).const_mul (100000:ℝ)).fun_add
    ((((hasDerivAt_const θ (1:ℝ)).fun_sub
      ((hasDerivAt_id' θ).const_mul (100000:ℝ))).fun_pow 3).const_mul (4:ℝ))
  have hg : HasDerivAt (fun x : ℝ => 100000 * x + 4 * (1 - 100000 * x) ^ 3)
      (100000 - 1200000 * (1 - 100000 * θ) ^ 2) θ := by
    refine h.congr_deriv ?_
    first
      | (simp only [Nat.reduceSub, Nat.cast_ofNat]; ring)
      | (norm_num; ring)
      | (norm_num; done)
  rw [hfun]
  exact (hg.fun_div (Real.hasDerivAt_sin θ) hs).deriv

lemma r_smooth (r : ℝ → ℝ)
    (hr : ∀ θ, r θ = (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / sin θ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r (Ioo 0 π) := by
  have hfun : r = fun θ => (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / sin θ := funext hr
  rw [hfun]
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun θ : ℝ => 100000 * θ + 4 * (1 - 100000 * θ) ^ 3) := by
    first
      | fun_prop
      | exact (contDiff_const.mul contDiff_id).add
          (contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul contDiff_id)).pow 3))
  exact h1.contDiffOn.fun_div Real.contDiff_sin.contDiffOn
    (fun θ hθ => (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')

lemma r_adm (r : ℝ → ℝ)
    (hr : ∀ θ, r θ = (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / sin θ) :
    Admissible (1 / 200000) (1 / 100000) 1 r := by
  have hI : ∀ θ ∈ Icc (1 / 200000 : ℝ) (1 / 100000), 0 < sin θ := fun θ hθ =>
    sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_gt_three])
  have hmul : ∀ θ ∈ Icc (1 / 200000 : ℝ) (1 / 100000),
      r θ * sin θ = 100000 * θ + 4 * (1 - 100000 * θ) ^ 3 := fun θ hθ => by
    rw [hr θ, div_mul_cancel₀ _ (hI θ hθ).ne']
  unfold Admissible
  refine ⟨(r_smooth r hr).mono ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_gt_three]⟩
  · intro θ hθ
    rw [hr θ]
    have h0 : (0:ℝ) ≤ 1 - 100000 * θ := by linarith [hθ.2]
    have h3 := pow_nonneg h0 3
    exact div_pos (by linarith [hθ.1]) (hI θ hθ)
  · rw [hmul (1 / 200000) ⟨le_refl _, by norm_num⟩]
    norm_num
  · rw [hmul (1 / 100000) ⟨by norm_num, le_refl _⟩]
    norm_num
  · intro θ hθ
    rw [hmul θ hθ]
    have h0 : (0:ℝ) ≤ 1 - 100000 * θ := by linarith [hθ.2]
    have h1 : 1 - 100000 * θ ≤ 1 / 2 := by linarith [hθ.1]
    have h2 : (1 - 100000 * θ) * (1 - 100000 * θ) ≤ 1 / 2 * (1 / 2) :=
      mul_le_mul h1 h1 h0 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    nlinarith [h3]

lemma r_bounds (r : ℝ → ℝ)
    (hr : ∀ θ, r θ = (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / sin θ)
    (θ : ℝ) (h1 : 999 / 100000000 ≤ θ) (h2 : θ ≤ 1 / 100000) :
    0 < sin θ ∧ sin θ ≤ 1 / 100000 ∧ 99000 ≤ r θ ∧ |deriv r θ| ≤ 2 * r θ := by
  have hθ0 : 0 < θ := by linarith
  obtain ⟨hs3, hs1, hk3⟩ := small θ hθ0 h2
  have hspos : 0 < sin θ := by linarith
  have hy0 : (0:ℝ) ≤ 1 - 100000 * θ := by linarith
  have hk := key (1 - 100000 * θ) θ (sin θ) (cos θ) hy0 (by linarith) rfl hs1 hs3
    (Real.cos_le_one θ) hk3
  have hcube := pow_nonneg hy0 3
  refine ⟨hspos, by linarith, ?_, ?_⟩
  · rw [hr θ, le_div_iff₀ hspos]
    linarith
  · rw [r_deriv r hr θ hspos.ne', hr θ, abs_div, abs_of_pos (pow_pos hspos 2),
      div_le_iff₀ (pow_pos hspos 2), aux2 _ (sin θ) hspos.ne']
    exact hk

lemma J_low (r : ℝ → ℝ)
    (hr : ∀ θ, r θ = (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / sin θ) :
    30 ≤ J (1 / 200000) (1 / 100000) r := by
  have hc := (cont_both r (r_smooth r hr) (1 / 200000) (1 / 100000) (by norm_num)
    (by linarith [Real.pi_gt_three]) (r_adm r hr).2.1).1
  unfold J
  refine le_trans ?_ (lower _ (1 / 200000) (999 / 100000000) (1 / 100000)
    (10000000000 / 3) (by norm_num) (by norm_num) hc ?_ ?_)
  · norm_num
  · intro x _
    exact div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  · intro x hx
    show (10000000000 / 3 : ℝ) ≤ 1 / (sin x ^ 2 * √(1 + (deriv r x / r x) ^ 2))
    obtain ⟨hs0, hs1, hr1, hd⟩ := r_bounds r hr x hx.1 hx.2
    have hrpos : 0 < r x := by linarith
    have hq : |deriv r x / r x| ≤ 2 := by
      rw [abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos]
      exact hd
    have hq' := abs_le.mp hq
    have hq2 : (deriv r x / r x) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq'.2)
        (by linarith [hq'.1] : (0:ℝ) ≤ deriv r x / r x + 2)]
    have hsq : √(1 + (deriv r x / r x) ^ 2) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [hq2]⟩
    have hs2 : sin x ^ 2 ≤ (1 / 100000) ^ 2 := pow_le_pow_left₀ hs0.le hs1 2
    have hden : sin x ^ 2 * √(1 + (deriv r x / r x) ^ 2) ≤ (1 / 100000) ^ 2 * 3 :=
      mul_le_mul hs2 hsq (Real.sqrt_nonneg _) (by positivity)
    have hdpos : 0 < sin x ^ 2 * √(1 + (deriv r x / r x) ^ 2) :=
      mul_pos (pow_pos hs0 2) (Real.sqrt_pos.mpr (by positivity))
    have hfin := one_div_le_one_div_of_le hdpos hden
    calc (10000000000 / 3 : ℝ) = 1 / ((1 / 100000) ^ 2 * 3) := by norm_num
      _ ≤ 1 / (sin x ^ 2 * √(1 + (deriv r x / r x) ^ 2)) := hfin

lemma J'_low (r : ℝ → ℝ)
    (hr : ∀ θ, r θ = (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / sin θ) :
    3000000 ≤ J' (1 / 200000) (1 / 100000) r := by
  have hc := (cont_both r (r_smooth r hr) (1 / 200000) (1 / 100000) (by norm_num)
    (by linarith [Real.pi_gt_three]) (r_adm r hr).2.1).2
  unfold J'
  refine le_trans ?_ (lower _ (1 / 200000) (999 / 100000000) (1 / 100000)
    300000000000000 (by norm_num) (by norm_num) hc ?_ ?_)
  · norm_num
  · intro x _
    exact mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro x hx
    show (300000000000000 : ℝ) ≤ 1 / √(r x ^ 2 + deriv r x ^ 2) * (r x ^ 2 / sin x ^ 2)
    obtain ⟨hs0, hs1, hr1, hd⟩ := r_bounds r hr x hx.1 hx.2
    have hrpos : 0 < r x := by linarith
    have hd' := abs_le.mp hd
    have hd2 : deriv r x ^ 2 ≤ 4 * r x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd'.2)
        (by linarith [hd'.1] : (0:ℝ) ≤ deriv r x + 2 * r x)]
    have hsq : √(r x ^ 2 + deriv r x ^ 2) ≤ 3 * r x :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [hd2, sq_nonneg (r x)]⟩
    have hspos : 0 < √(r x ^ 2 + deriv r x ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hrpos 2) (sq_nonneg _))
    have hA : 1 / (3 * r x) ≤ 1 / √(r x ^ 2 + deriv r x ^ 2) :=
      one_div_le_one_div_of_le hspos hsq
    have hs2 : sin x ^ 2 ≤ (1 / 100000) ^ 2 := pow_le_pow_left₀ hs0.le hs1 2
    have hB : r x ^ 2 / (1 / 100000) ^ 2 ≤ r x ^ 2 / sin x ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hs0 2) hs2
    have hAB := mul_le_mul hA hB (by positivity) (by positivity)
    have e : 1 / (3 * r x) * (r x ^ 2 / (1 / 100000) ^ 2) = r x * (10000000000 / 3) := by
      rw [show 1 / (3 * r x) * (r x ^ 2 / (1 / 100000) ^ 2)
        = r x * (10000000000 / 3) * (r x / r x) by ring, div_self hrpos.ne', mul_one]
    calc (300000000000000 : ℝ) ≤ r x * (10000000000 / 3) := by linarith
      _ = 1 / (3 * r x) * (r x ^ 2 / (1 / 100000) ^ 2) := e.symm
      _ ≤ 1 / √(r x ^ 2 + deriv r x ^ 2) * (r x ^ 2 / sin x ^ 2) := hAB

lemma line_deriv (θ : ℝ) (hs : sin θ ≠ 0) :
    deriv (fun θ : ℝ => (1:ℝ) / sin θ) θ = -(cos θ / sin θ ^ 2) :=
  ((hasDerivAt_const θ (1:ℝ)).fun_div (Real.hasDerivAt_sin θ) hs).deriv.trans
    (show (0 * sin θ - 1 * cos θ) / sin θ ^ 2 = -(cos θ / sin θ ^ 2) by ring)

lemma line_smooth :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun θ : ℝ => (1:ℝ) / sin θ) (Ioo 0 π) :=
  (contDiff_const (c := (1:ℝ))).contDiffOn.fun_div Real.contDiff_sin.contDiffOn
    (fun θ hθ => (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')

lemma line_bounds (x : ℝ) (h1 : 1 / 200000 ≤ x) (h2 : x ≤ 1 / 100000) :
    0 < sin x ∧ 4 / 1000000 ≤ sin x ∧ 1 / 2 ≤ cos x := by
  obtain ⟨hs3, hs1, hk3⟩ := small x (by linarith) h2
  exact ⟨by linarith, by linarith, by linarith⟩

lemma line_pos : ∀ θ ∈ Icc (1 / 200000 : ℝ) (1 / 100000), 0 < (1:ℝ) / sin θ :=
  fun θ hθ => one_div_pos.mpr (line_bounds θ hθ.1 hθ.2).1

lemma J_high : J (1 / 200000) (1 / 100000) (fun θ => 1 / sin θ) ≤ 3 := by
  have hc := (cont_both (fun θ : ℝ => (1:ℝ) / sin θ) line_smooth (1 / 200000) (1 / 100000)
    (by norm_num) (by linarith [Real.pi_gt_three]) line_pos).1
  unfold J
  refine le_trans (upper _ (1 / 200000) (1 / 100000) 500000 (by norm_num) hc ?_)
    (by norm_num)
  intro x hx
  show 1 / (sin x ^ 2 * √(1 + (deriv (fun θ : ℝ => (1:ℝ) / sin θ) x / (1 / sin x)) ^ 2))
    ≤ 500000
  obtain ⟨hs0, hsl, hk⟩ := line_bounds x hx.1 hx.2
  rw [line_deriv x hs0.ne', auxX (cos x) (sin x) hs0.ne']
  have h1 : cos x / sin x ≤ √(1 + (-(cos x / sin x)) ^ 2) :=
    ((le_abs_self _).trans (abs_neg (cos x / sin x)).symm.le).trans
      (Real.abs_le_sqrt (by linarith))
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (sin x))
  rw [auxS (cos x) (sin x) hs0.ne'] at h2
  have h4 : 4 / 1000000 * (1 / 2) ≤ sin x * cos x :=
    mul_le_mul hsl hk (by norm_num) hs0.le
  calc 1 / (sin x ^ 2 * √(1 + (-(cos x / sin x)) ^ 2))
      ≤ 1 / (4 / 1000000 * (1 / 2)) :=
        one_div_le_one_div_of_le (by norm_num) (h4.trans h2)
    _ = 500000 := by norm_num

lemma J'_high : J' (1 / 200000) (1 / 100000) (fun θ => 1 / sin θ) ≤ 1000000 := by
  have hc := (cont_both (fun θ : ℝ => (1:ℝ) / sin θ) line_smooth (1 / 200000) (1 / 100000)
    (by norm_num) (by linarith [Real.pi_gt_three]) line_pos).2
  unfold J'
  refine le_trans (upper _ (1 / 200000) (1 / 100000) 125000000000 (by norm_num) hc ?_)
    (by norm_num)
  intro x hx
  show 1 / √((1 / sin x) ^ 2 + deriv (fun θ : ℝ => (1:ℝ) / sin θ) x ^ 2)
    * ((1 / sin x) ^ 2 / sin x ^ 2) ≤ 125000000000
  obtain ⟨hs0, hsl, hk⟩ := line_bounds x hx.1 hx.2
  rw [line_deriv x hs0.ne']
  have hk0 : 0 < cos x := by linarith
  have hkpos : 0 < cos x / sin x ^ 2 := div_pos hk0 (pow_pos hs0 2)
  have h1 : cos x / sin x ^ 2 ≤ √((1 / sin x) ^ 2 + (-(cos x / sin x ^ 2)) ^ 2) :=
    ((le_abs_self _).trans (abs_neg (cos x / sin x ^ 2)).symm.le).trans
      (Real.abs_le_sqrt (by linarith [sq_nonneg (1 / sin x)]))
  have hA := one_div_le_one_div_of_le hkpos h1
  have hB := mul_le_mul_of_nonneg_right hA
    (by positivity : (0:ℝ) ≤ (1 / sin x) ^ 2 / sin x ^ 2)
  rw [auxC (cos x) (sin x) hk0.ne' hs0.ne'] at hB
  have hs2 : (4 / 1000000 : ℝ) ^ 2 ≤ sin x ^ 2 := pow_le_pow_left₀ (by norm_num) hsl 2
  have h4 : 1 / 2 * (4 / 1000000 : ℝ) ^ 2 ≤ cos x * sin x ^ 2 :=
    mul_le_mul hk hs2 (by norm_num) hk0.le
  calc 1 / √((1 / sin x) ^ 2 + (-(cos x / sin x ^ 2)) ^ 2) * ((1 / sin x) ^ 2 / sin x ^ 2)
      ≤ 1 / (cos x * sin x ^ 2) := hB
    _ ≤ 1 / (1 / 2 * (4 / 1000000 : ℝ) ^ 2) := one_div_le_one_div_of_le (by norm_num) h4
    _ = 125000000000 := by norm_num

end OMA.P_mo_99036

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99036.main) := by
  intro h
  have hπ : (1 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  rcases h with h | h
  · have h1 := h (1 / 200000) (1 / 100000) 1 (by norm_num) (by norm_num) hπ
      (fun θ : ℝ => (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / Real.sin θ)
      (OMA.P_mo_99036.r_adm _ (fun θ => rfl))
    have h2 := OMA.P_mo_99036.J_low
      (fun θ : ℝ => (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / Real.sin θ) (fun θ => rfl)
    have h3 := OMA.P_mo_99036.J_high
    exact absurd h1 (not_le.mpr ((h3.trans_lt (by norm_num)).trans_le h2))
  · have h1 := h (1 / 200000) (1 / 100000) 1 (by norm_num) (by norm_num) hπ
      (fun θ : ℝ => (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / Real.sin θ)
      (OMA.P_mo_99036.r_adm _ (fun θ => rfl))
    have h2 := OMA.P_mo_99036.J'_low
      (fun θ : ℝ => (100000 * θ + 4 * (1 - 100000 * θ) ^ 3) / Real.sin θ) (fun θ => rfl)
    have h3 := OMA.P_mo_99036.J'_high
    exact absurd h1 (not_le.mpr ((h3.trans_lt (by norm_num)).trans_le h2))
