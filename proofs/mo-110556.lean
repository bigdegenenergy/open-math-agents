import OMAStatements.S_mo_110556

namespace OMA.P_mo_110556

open OMA.S_mo_110556 MeasureTheory

private lemma weight_properties {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (adj : G → ℝ) (hadj : IsClassTest adj)
    (q : ℝ) (hq : |q| < 1) :
    (∀ x, Summable (fun n => logWeightTerm adj q n x)) ∧ IsClassTest (weight adj q) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hadj.1.continuousOn
  let bound (n : ℕ) := (2 * |C| / (1 - |q|)) * |q| ^ (n + 1)
  have hsum : Summable bound := by
    simpa only [bound, pow_succ', ← mul_assoc] using
      (summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left
        ((2 * |C| / (1 - |q|)) * |q|)
  have hbound (n : ℕ) (x : G) : ‖logWeightTerm adj q n x‖ ≤ bound n := by
    have hpow : |q| ^ (n + 1) ≤ |q| := by
      rw [pow_succ]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg q) hq.le) (abs_nonneg q)
    have hden : 1 - |q| ≤ 1 - q ^ (n + 1) := by
      apply sub_le_sub_left
      exact (le_abs_self _).trans (by rwa [abs_pow])
    have hpos : 0 < 1 - |q| := sub_pos.mpr hq
    have hdiv : 2 * |q| ^ (n + 1) / (1 - q ^ (n + 1)) ≤
        2 * |q| ^ (n + 1) / (1 - |q|) :=
      div_le_div_of_nonneg_left (by positivity) hpos hden
    have hadjBound : |adj (x ^ (n + 1))| ≤ |C| :=
      (hC _ (Set.mem_univ _)).trans (le_abs_self C)
    simp only [logWeightTerm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (hpos.trans_le hden), show |(-2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ (2 * |q| ^ (n + 1) / (1 - |q|)) * |C| :=
        mul_le_mul hdiv hadjBound (abs_nonneg _) (by positivity)
      _ = bound n := by unfold bound; ring
  refine ⟨fun x => hsum.of_norm_bounded (fun n => hbound n x), ?_, ?_⟩
  · apply Real.continuous_exp.comp
    exact continuous_tsum
      (fun n => continuous_const.mul (hadj.1.comp (continuous_id.pow (n + 1)))) hsum hbound
  · intro g x
    simp only [weight, logWeightTerm, conj_pow, hadj.2]

private lemma scale_test {G : Type} [Group G] [TopologicalSpace G]
    {w : G → ℝ} {f : G → ℂ} (hw : IsClassTest w) (hf : IsClassTest f) :
    IsClassTest (scale w f) := by
  refine ⟨(Complex.continuous_ofReal.comp hw.1).mul hf.1, ?_⟩
  intro g x
  simp only [scale, hw.2, hf.2]

private lemma pair_scale_left {G : Type} [MeasurableSpace G]
    (m : Measure G) (w : G → ℝ) (f g : G → ℂ) :
    pair m (scale w f) g = pair m f (scale w g) := by
  unfold pair
  congr 1
  funext x
  simp only [scale, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma scale_comp {G : Type} (u v : G → ℝ) (f : G → ℂ) :
    scale u (scale v f) = scale (fun x => u x * v x) f := by
  funext x
  simp only [scale, Complex.ofReal_mul, mul_assoc]

private lemma pair_density {G : Type} [MeasurableSpace G]
    (m : Measure G) {w : G → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (f g : G → ℂ) :
    pair (m.withDensity (fun x => ENNReal.ofReal (w x))) f g = pair m f (scale w g) := by
  unfold pair
  rw [integral_withDensity_eq_integral_toReal_smul
    hw.ennreal_ofReal (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (hw₀ x), Complex.real_smul]
  unfold scale
  ring

theorem resolve : type_of% @OMA.S_mo_110556.main := by
  intro G ι _ _ _ _ _ _ _ m _ _ adj hadj χ q hq hχ
  obtain ⟨hsum, hw⟩ := weight_properties adj hadj q hq
  refine ⟨hsum, ?_⟩
  dsimp only
  let w := weight adj q
  let s : G → ℝ := fun x => Real.sqrt (w x)
  let invS : G → ℝ := fun x => (s x)⁻¹
  let m_q := m.withDensity (fun x => ENNReal.ofReal (w x))
  have hwpos (x : G) : 0 < w x := Real.exp_pos _
  have hst : IsClassTest s :=
    ⟨Real.continuous_sqrt.comp hw.1, fun g x => congrArg Real.sqrt (hw.2 g x)⟩
  have hsq : (fun x => s x * s x) = w := by
    funext x
    exact Real.mul_self_sqrt (hwpos x).le
  have hinv : (fun x => w x * invS x) = s := by
    funext x
    have hspos : 0 < s x := Real.sqrt_pos.2 (hwpos x)
    have heq := congrFun hsq x
    change w x * (s x)⁻¹ = s x
    rw [← heq, mul_assoc, mul_inv_cancel₀ hspos.ne', mul_one]
  have hweighted (f g : G → ℂ) : pair m_q f g = pair m f (scale w g) :=
    pair_density m hw.1.measurable (fun x => (hwpos x).le) f g
  have hleft (f g : G → ℂ) :
      pair m_q f (scale invS g) = pair m (scale s f) g := by
    rw [hweighted, scale_comp, hinv, pair_scale_left]
  have hright (f g : G → ℂ) :
      pair m_q (scale invS f) g = pair m f (scale s g) := by
    rw [pair_scale_left, hleft, pair_scale_left]
  constructor
  · intro i j
    change pair m_q (scale invS (χ i)) (scale invS (χ j)) = pair m (χ i) (χ j)
    rw [hleft]
    have hcancel : scale s (scale invS (χ i)) = χ i := by
      funext x
      have hspos : 0 < s x := Real.sqrt_pos.2 (hwpos x)
      have hx : s x * invS x = 1 := mul_inv_cancel₀ hspos.ne'
      simp only [scale, ← mul_assoc, ← Complex.ofReal_mul, hx, Complex.ofReal_one, one_mul]
    rw [hcancel]
  intro f g hf hg
  have h := hχ (scale s f) (scale s g) (scale_test hst hf) (scale_test hst hg)
  have hPair : pair m (scale s f) (scale s g) = pair m f (scale w g) := by
    rw [pair_scale_left, scale_comp, hsq]
  rw [hPair] at h
  constructor
  · change HasSum (kernelTerm m_q (fun i => scale invS (χ i)) f g) (pair m_q f g)
    unfold kernelTerm at h ⊢
    simp only [hleft, hright, hweighted]
    exact h
  · change HasSum (kernelTerm m (fun i => scale s (χ i)) f g) (pair m f (scale w g))
    unfold kernelTerm at h ⊢
    simp only [pair_scale_left] at h ⊢
    exact h

end OMA.P_mo_110556

theorem OMA.solution : type_of% @OMA.S_mo_110556.main :=
  OMA.P_mo_110556.resolve
