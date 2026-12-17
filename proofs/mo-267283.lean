import OMAStatements.S_mo_267283

open OMA.S_mo_267283 Real Set MeasureTheory intervalIntegral

namespace OMA.P_mo_267283

lemma T_pos : 0 < T := by unfold T; positivity

lemma integrable_if_le {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => if t ≤ c then f t else g t) volume a b := by
  rw [intervalIntegrable_iff] at hf hg ⊢
  change Integrable f (volume.restrict (uIoc a b)) at hf
  change Integrable g (volume.restrict (uIoc a b)) at hg
  exact Integrable.piecewise (s := Iic c) measurableSet_Iic hf.integrableOn hg.integrableOn

lemma radius_integrable (p : Params) (a b : ℝ) :
    IntervalIntegrable (radius p) volume a b := by
  unfold radius
  repeat' apply integrable_if_le
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma weighted_integrable (p : Params) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun t => radius p t * f t) volume a b :=
  (radius_integrable p a b).mul_continuousOn hf.continuousOn

lemma radius_nonneg (p : Params) (hp : IsGerver p) (t : ℝ) : 0 ≤ radius p t := by
  rcases hp with ⟨hφ, hφθ, hθ, ha, hb, h₁, h₂, h₃, h₄⟩
  unfold radius
  split_ifs with h1 h2 h3 h4
  · norm_num
  · linarith
  · linarith
  · have hu : 0 ≤ T - t - p.φ := by linarith
    have hud : T - t - p.φ ≤ p.θ - p.φ := by linarith
    have hm := mul_le_mul_of_nonneg_right hud (show 0 ≤ 1 + p.a by linarith)
    have hs := mul_nonneg (sub_nonneg.mpr hud)
      (show 0 ≤ (p.θ - p.φ) + (T - t - p.φ) by linarith)
    nlinarith [show 0 ≤ p.a + T - p.φ - p.θ by
      unfold T at *; linarith]
  · rfl

lemma sin_integral_nonneg (p : Params) (hp : IsGerver p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    0 ≤ ∫ u in a..b, radius p u * sin u := by
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  exact mul_nonneg (radius_nonneg p hp t)
    (sin_nonneg_of_nonneg_of_le_pi (ha.trans ht.1)
      (show t ≤ π from (ht.2.trans hb).trans (by unfold T; linarith [pi_pos])))

lemma cos_integral_nonneg (p : Params) (hp : IsGerver p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    0 ≤ ∫ u in a..b, radius p u * cos u := by
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  exact mul_nonneg (radius_nonneg p hp t)
    (cos_nonneg_of_mem_Icc ⟨by linarith [ha.trans ht.1, pi_pos], ht.2.trans hb⟩)

lemma length_integral_pos (p : Params) (hp : IsGerver p) :
    0 < ∫ u in 0..T, radius p u * cos u := by
  have hφ : 0 < p.φ := hp.1
  have hφT : p.φ < T := by
    unfold T
    linarith [hp.2.1, hp.2.2.1, pi_pos]
  have h₁ : (∫ u in 0..p.φ, radius p u * cos u) = sin p.φ / 2 := by
    calc
      _ = ∫ u in 0..p.φ, (1 / 2 : ℝ) * cos u := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hφ.le] at hu
        simp [radius, hu.2]
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_cos, sin_zero, sub_zero]; ring
  have h₂ := cos_integral_nonneg p hp hφ.le hφT.le le_rfl
  have h₃ := integral_add_adjacent_intervals
    (weighted_integrable p continuous_cos 0 p.φ)
    (weighted_integrable p continuous_cos p.φ T)
  have h₄ : 0 < sin p.φ := sin_pos_of_pos_of_lt_pi hφ (by unfold T at hφT; linarith [pi_pos])
  linarith

lemma quadratic_sin (A B C h a b : ℝ) :
    let q := fun t => A * (t - h)^2 + B * (t - h) + C
    let F := fun t => (-q t + 2 * A) * cos t + (2 * A * (t - h) + B) * sin t
    (∫ t in a..b, q t * sin t) = F b - F a := by
  dsimp only
  apply integral_eq_sub_of_hasDerivAt
  · intro t _
    have hu : HasDerivAt (fun s : ℝ => s - h) 1 t := by
      simpa using (hasDerivAt_id t).sub_const h
    have hq := (((hu.pow 2).const_mul A).add (hu.const_mul B)).add_const C
    have hv := ((hu.const_mul (2 * A)).add_const B)
    have hF := ((hq.neg.add_const (2 * A)).mul (hasDerivAt_cos t)).add
      (hv.mul (hasDerivAt_sin t))
    change HasDerivAt (fun s => (-(A * (s - h)^2 + B * (s - h) + C) + 2 * A) *
      cos s + (2 * A * (s - h) + B) * sin s) _ t at hF
    apply hF.congr_deriv
    norm_num
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

lemma quadratic_cos (A B C h a b : ℝ) :
    let q := fun t => A * (t - h)^2 + B * (t - h) + C
    let F := fun t => (q t - 2 * A) * sin t + (2 * A * (t - h) + B) * cos t
    (∫ t in a..b, q t * cos t) = F b - F a := by
  dsimp only
  apply integral_eq_sub_of_hasDerivAt
  · intro t _
    have hu : HasDerivAt (fun s : ℝ => s - h) 1 t := by
      simpa using (hasDerivAt_id t).sub_const h
    have hq := (((hu.pow 2).const_mul A).add (hu.const_mul B)).add_const C
    have hv := ((hu.const_mul (2 * A)).add_const B)
    have hF := ((hq.sub_const (2 * A)).mul (hasDerivAt_sin t)).add
      (hv.mul (hasDerivAt_cos t))
    change HasDerivAt (fun s => (A * (s - h)^2 + B * (s - h) + C - 2 * A) *
      sin s + (2 * A * (s - h) + B) * cos s) _ t at hF
    apply hF.congr_deriv
    norm_num
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

lemma radius_integral_phases (p : Params) (hp : IsGerver p)
    {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ t in 0..T, radius p t * w t) =
      (∫ t in 0..p.φ, (1 / 2) * w t) +
      (∫ t in p.φ..p.θ, (0 * (t - p.φ)^2 + (1 / 2) * (t - p.φ) + (1 + p.a) / 2) * w t) +
      (∫ t in p.θ..T-p.θ, (0 * (t - p.φ)^2 + 1 * (t - p.φ) + p.a) * w t) +
      (∫ t in T-p.θ..T-p.φ, (-(1 / 4) * (t - (T - p.φ))^2 +
        ((1 + p.a) / 2) * (t - (T - p.φ)) + p.b) * w t) := by
  obtain ⟨hφ, hφθ, hθ, _⟩ := hp
  have hθη : p.θ ≤ T - p.θ := by unfold T; linarith
  have hητ : T - p.θ ≤ T - p.φ := by linarith
  have hτT : T - p.φ ≤ T := by linarith
  let f := fun t => radius p t * w t
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := weighted_integrable p hw a b
  have splitIntegral : (∫ t in 0..T, f t) =
      (∫ t in 0..p.φ, f t) + (∫ t in p.φ..p.θ, f t) +
      (∫ t in p.θ..T-p.θ, f t) + (∫ t in T-p.θ..T-p.φ, f t) +
      (∫ t in T-p.φ..T, f t) := by
    linarith only [integral_add_adjacent_intervals (hi 0 p.φ) (hi p.φ p.θ),
      integral_add_adjacent_intervals (hi 0 p.θ) (hi p.θ (T - p.θ)),
      integral_add_adjacent_intervals (hi 0 (T - p.θ)) (hi (T - p.θ) (T - p.φ)),
      integral_add_adjacent_intervals (hi 0 (T - p.φ)) (hi (T - p.φ) T)]
  change (∫ t in 0..T, f t) = _
  rw [splitIntegral]
  have hzero : (∫ t in T-p.φ..T, f t) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply integral_congr_Ioo_of_le hτT
    intro t ht
    simp [f, radius, not_le.mpr ht.1, not_le.mpr (hητ.trans_lt ht.1),
      not_le.mpr (hθη.trans_lt (hητ.trans_lt ht.1)),
      not_le.mpr (hφθ.trans_lt (hθη.trans_lt (hητ.trans_lt ht.1)))]
  rw [hzero, add_zero]
  congr 1
  · congr 1
    · congr 1
      · apply integral_congr_Ioo_of_le hφ.le
        intro t ht
        simp [f, radius, ht.2.le]
      · apply integral_congr_Ioo_of_le hφθ
        intro t ht
        simp only [f, radius, if_neg (not_le.mpr ht.1), if_pos ht.2.le]
        ring
    · apply integral_congr_Ioo_of_le hθη
      intro t ht
      simp only [f, radius, if_neg (not_le.mpr ht.1),
        if_neg (not_le.mpr (hφθ.trans_lt ht.1)), if_pos ht.2.le]
      ring
  · apply integral_congr_Ioo_of_le hητ
    intro t ht
    simp only [f, radius, if_neg (not_le.mpr ht.1), if_neg (not_le.mpr (hθη.trans_lt ht.1)),
      if_neg (not_le.mpr (hφθ.trans_lt (hθη.trans_lt ht.1))), if_pos ht.2.le]
    ring

lemma normalized_height (p : Params) (hp : IsGerver p) : y p 0 = 1 := by
  rcases hp with ⟨hφ, hφθ, hθ, ha, hb, h₁, h₂, h₃, h₄⟩
  have hspec : IsGerver p := ⟨hφ, hφθ, hθ, ha, hb, h₁, h₂, h₃, h₄⟩
  unfold y
  rw [radius_integral_phases p hspec continuous_sin]
  simp only [intervalIntegral.integral_const_mul, integral_sin, cos_zero, quadratic_sin,
    T, sin_pi_div_two_sub, cos_pi_div_two_sub]
  unfold T at h₄
  linear_combination h₃ - sin p.θ * h₄

lemma length_formula (p : Params) (hp : IsGerver p) :
    (4 * ∫ t in 0..T, radius p t * cos t) =
      (2 / 3 : ℝ) * ((2 * p.a + 1) * sin p.φ + 2 * (p.b + 1) * cos p.φ) := by
  rcases hp with ⟨hφ, hφθ, hθ, ha, hb, h₁, h₂, h₃, h₄⟩
  have hspec : IsGerver p := ⟨hφ, hφθ, hθ, ha, hb, h₁, h₂, h₃, h₄⟩
  rw [radius_integral_phases p hspec continuous_cos]
  simp only [intervalIntegral.integral_const_mul, integral_cos, sin_zero, quadratic_cos,
    T, sin_pi_div_two_sub, cos_pi_div_two_sub]
  unfold T at h₄
  linear_combination 4 * cos p.θ * h₄ - (4 / 3 : ℝ) * h₂

lemma firstWall_range (p : Params) (hp : IsGerver p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    cos t ≤ firstWall p t ∧ firstWall p t ≤ cos t + 1 := by
  let s := T - t
  have hs : s ∈ Icc 0 T := ⟨by dsimp [s]; linarith [ht.2], by dsimp [s]; linarith [ht.1]⟩
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc
    ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hn : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1
    (ht.2.trans (by unfold T; linarith [pi_pos]))
  have hx : x p s ≤ 1 := by
    unfold x
    linarith [cos_integral_nonneg p hp hs.1 hs.2 le_rfl]
  have hy : y p s ≤ 1 := by
    have hadd := integral_add_adjacent_intervals
      (weighted_integrable p continuous_sin 0 s)
      (weighted_integrable p continuous_sin s T)
    have hz := normalized_height p hp
    unfold y at *
    linarith [sin_integral_nonneg p hp (a := 0) (b := s) le_rfl hs.1 hs.2]
  have hsin : sin s = cos t := sin_pi_div_two_sub t
  have hcos : cos s = sin t := cos_pi_div_two_sub t
  have heq : (∫ u in s..T, radius p u * sin (u - s)) =
      sin t * (∫ u in s..T, radius p u * sin u) -
      cos t * (∫ u in s..T, radius p u * cos u) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub
      ((weighted_integrable p continuous_sin s T).const_mul _)
      ((weighted_integrable p continuous_cos s T).const_mul _)]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [sin_sub, hsin, hcos]
    ring
  have hnonneg : 0 ≤ ∫ u in s..T, radius p u * sin (u - s) := by
    apply integral_nonneg hs.2
    intro u hu
    exact mul_nonneg (radius_nonneg p hp u)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.1)
        (by have := hu.2; unfold T at this; linarith [hs.1, pi_pos]))
  constructor
  · change cos t ≤ x p s * cos t + y p s * sin t
    unfold x y
    rw [heq] at hnonneg
    linarith
  · change x p s * cos t + y p s * sin t ≤ cos t + 1
    linarith [mul_le_mul_of_nonneg_right hx hc, mul_le_mul_of_nonneg_right hy hn, sin_le_one t]

lemma secondWall_range (p : Params) (hp : IsGerver p) {t : ℝ} (ht : t ∈ Icc 0 T) :
    -leftEnd p * sin t ≤ secondWall p t ∧ secondWall p t ≤ -leftEnd p * sin t + 1 := by
  have h := firstWall_range p hp (t := T - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heq : secondWall p t = firstWall p (T - t) - (leftEnd p + 1) * sin t := by
    unfold secondWall firstWall
    rw [show T - (T - t) = t by ring]
    change _ = (x p t * cos (π / 2 - t) + y p t * sin (π / 2 - t)) - _
    rw [cos_pi_div_two_sub, sin_pi_div_two_sub]
    ring
  rw [show cos (T - t) = sin t from cos_pi_div_two_sub t] at h
  rw [heq]
  constructor <;> linarith [h.1, h.2]

lemma ends_mem (p : Params) (hp : IsGerver p) :
    (leftEnd p, 0) ∈ sofa p ∧ (1, 0) ∈ sofa p := by
  have hl : leftEnd p ≤ 1 := by
    unfold leftEnd x
    linarith [length_integral_pos p hp]
  have hwall (t : ℝ) (ht : t ∈ Ioo 0 T) :
      0 ≤ cos t ∧ 0 ≤ sin t ∧
      cos t ≤ firstWall p t ∧ firstWall p t ≤ cos t + 1 ∧
      -leftEnd p * sin t ≤ secondWall p t ∧ secondWall p t ≤ -leftEnd p * sin t + 1 := by
    have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1, pi_pos], ht.2.le⟩
    have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (ht.2.le.trans (by unfold T; linarith [pi_pos]))
    exact ⟨hc, hs, (firstWall_range p hp (Ioo_subset_Icc_self ht)).1,
      (firstWall_range p hp (Ioo_subset_Icc_self ht)).2,
      (secondWall_range p hp (Ioo_subset_Icc_self ht)).1,
      (secondWall_range p hp (Ioo_subset_Icc_self ht)).2⟩
  constructor
  · refine ⟨⟨le_rfl, hl⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro t ht
    rcases hwall t ht with ⟨hc, hs, hu, hu', hv, hv'⟩
    have hxc := mul_le_mul_of_nonneg_right hl hc
    simp only [zero_mul, add_zero]
    exact ⟨by linarith, hv, Or.inr (by linarith)⟩
  · refine ⟨⟨hl, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro t ht
    rcases hwall t ht with ⟨hc, hs, hu, hu', hv, hv'⟩
    have hxs := mul_le_mul_of_nonneg_right hl hs
    simp only [zero_mul, add_zero, one_mul, neg_mul]
    exact ⟨hu, by linarith, Or.inl (by linarith)⟩

lemma length_eq (p : Params) (hp : IsGerver p) :
    horizontalLength (sofa p) = 4 * ∫ u in 0..T, radius p u * cos u := by
  have hleft : leftEnd p ∈ Prod.fst '' sofa p := ⟨_, (ends_mem p hp).1, rfl⟩
  have hright : (1 : ℝ) ∈ Prod.fst '' sofa p := ⟨_, (ends_mem p hp).2, rfl⟩
  have hsub : Prod.fst '' sofa p ⊆ Icc (leftEnd p) 1 := by
    rintro u ⟨q, hq, rfl⟩
    exact hq.1
  have hlo : ∀ u ∈ Prod.fst '' sofa p, leftEnd p ≤ u := fun _ hu => (hsub hu).1
  have hhi : ∀ u ∈ Prod.fst '' sofa p, u ≤ 1 := fun _ hu => (hsub hu).2
  have hsup : sSup (Prod.fst '' sofa p) = 1 :=
    le_antisymm (csSup_le ⟨_, hright⟩ hhi) (le_csSup ⟨1, hhi⟩ hright)
  have hinf : sInf (Prod.fst '' sofa p) = leftEnd p :=
    le_antisymm (csInf_le ⟨leftEnd p, hlo⟩ hleft) (le_csInf ⟨_, hleft⟩ hlo)
  rw [horizontalLength, hsup, hinf]
  unfold leftEnd x
  ring

lemma clip_range (z : ℝ) : clip z ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clip_mono : Monotone clip := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

lemma clip_fixed {z : ℝ} (hz : z ∈ Icc 0 1) : clip z = z := by
  simp [clip, min_eq_right hz.2, max_eq_right hz.1]

lemma angle_nonempty : (Ioo 0 T).Nonempty := ⟨T / 2, by constructor <;> linarith [T_pos]⟩

lemma clip_bounds (f : ℝ → ℝ) :
    ∀ z ∈ (fun t => clip (f t)) '' Ioo 0 T, z ∈ Icc 0 1 := by
  rintro z ⟨t, _, rfl⟩
  exact clip_range (f t)

lemma slice_volume (p : Params) {u : ℝ} (hu : u ∈ Icc (leftEnd p) 1) :
    (volume (slice (sofa p) u)).toReal = max 0 (upper p u - lower p u) := by
  let U := fun t => min ((firstWall p t - u * cos t) / sin t)
    ((secondWall p t + u * sin t) / cos t)
  let D := fun t => min ((firstWall p t - 1 - u * cos t) / sin t)
    ((secondWall p t - 1 + u * sin t) / cos t)
  have hUn : ((fun t => clip (U t)) '' Ioo 0 T).Nonempty := angle_nonempty.image _
  have hDn : ((fun t => clip (D t)) '' Ioo 0 T).Nonempty := angle_nonempty.image _
  have hUb : BddBelow ((fun t => clip (U t)) '' Ioo 0 T) :=
    ⟨0, fun z hz => (clip_bounds U z hz).1⟩
  have hDb : BddAbove ((fun t => clip (D t)) '' Ioo 0 T) :=
    ⟨1, fun z hz => (clip_bounds D z hz).2⟩
  have hAngle (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < sin t ∧ 0 < cos t := by
    refine ⟨sin_pos_of_pos_of_lt_pi ht.1 (by have := ht.2; unfold T at this; linarith [pi_pos]), ?_⟩
    exact cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have equivAt (v t : ℝ) (ht : t ∈ Ioo 0 T) :
      (u * cos t + v * sin t ≤ firstWall p t ∧ -u * sin t + v * cos t ≤ secondWall p t ∧
        (firstWall p t - 1 ≤ u * cos t + v * sin t ∨
          secondWall p t - 1 ≤ -u * sin t + v * cos t)) ↔
      v ≤ U t ∧ D t ≤ v := by
    obtain ⟨hs, hc⟩ := hAngle t ht
    dsimp [U, D]
    rw [le_min_iff, min_le_iff, le_div_iff₀ hs, le_div_iff₀ hc,
      div_le_iff₀ hs, div_le_iff₀ hc]
    constructor
    · rintro ⟨h1, h2, h3 | h3⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
      · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
      · exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  have hsub1 : Ioo (lower p u) (upper p u) ⊆ slice (sofa p) u := by
    intro v hv
    have hl : 0 ≤ lower p u := by
      obtain ⟨z, hz⟩ := hDn
      exact (clip_bounds D z hz).1.trans (le_csSup hDb hz)
    have hh : upper p u ≤ 1 := by
      obtain ⟨z, hz⟩ := hUn
      exact (csInf_le hUb hz).trans (clip_bounds U z hz).2
    have hv01 : v ∈ Icc 0 1 := ⟨hl.trans hv.1.le, hv.2.le.trans hh⟩
    refine ⟨hu, hv01, fun t ht => (equivAt v t ht).2 ?_⟩
    have hU : upper p u ≤ clip (U t) := csInf_le hUb ⟨t, ht, rfl⟩
    have hD : clip (D t) ≤ lower p u := le_csSup hDb ⟨t, ht, rfl⟩
    constructor
    · by_contra! hn
      have hm := clip_mono hn.le
      rw [clip_fixed hv01] at hm
      linarith [hv.2]
    · by_contra! hn
      have hm := clip_mono hn.le
      rw [clip_fixed hv01] at hm
      linarith [hv.1]
  have hsub2 : slice (sofa p) u ⊆ Icc (lower p u) (upper p u) := by
    intro v hv
    change (u, v) ∈ sofa p at hv
    have hf (t : ℝ) (ht : t ∈ Ioo 0 T) := (equivAt v t ht).1 (hv.2.2 t ht)
    have hfix : clip v = v := clip_fixed hv.2.1
    refine ⟨csSup_le hDn ?_, le_csInf hUn ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (clip_mono (hf t ht).2).trans_eq hfix
    · rintro _ ⟨t, ht, rfl⟩
      exact hfix.symm.trans_le (clip_mono (hf t ht).1)
  have hvol : volume (slice (sofa p) u) = ENNReal.ofReal (upper p u - lower p u) := by
    apply le_antisymm
    · exact (measure_mono hsub2).trans_eq Real.volume_Icc
    · exact Real.volume_Ioo.symm.trans_le (measure_mono hsub1)
  rw [hvol, ENNReal.toReal_ofReal', max_comm]

lemma height_integral (p : Params) :
    (∫ u, (volume (slice (sofa p) u)).toReal) =
    ∫ u in Icc (leftEnd p) 1, max 0 (upper p u - lower p u) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Icc]
  apply congrArg (fun f : ℝ → ℝ => ∫ u, f u)
  funext u
  by_cases hu : u ∈ Icc (leftEnd p) 1
  · rw [indicator_of_mem hu, slice_volume p hu]
  · rw [indicator_of_notMem hu]
    have hempty : slice (sofa p) u = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      change (u, v) ∈ sofa p at hv
      exact hu hv.1
    simp [hempty]

end OMA.P_mo_267283

theorem OMA.solution : type_of% @OMA.S_mo_267283.main := by
  intro p hp
  have heval := OMA.P_mo_267283.length_formula p hp
  have hlen := (OMA.P_mo_267283.length_eq p hp).trans heval
  have hpos := mul_pos (show (0 : ℝ) < 4 by norm_num)
    (OMA.P_mo_267283.length_integral_pos p hp)
  refine ⟨heval ▸ hpos, hlen, ?_⟩
  rw [averageHeight, hlen, OMA.P_mo_267283.height_integral]
