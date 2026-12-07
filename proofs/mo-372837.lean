import OMAStatements.S_mo_372837

open OMA.S_mo_372837

namespace OMA.P_mo_372837

open MeasureTheory Filter Topology Set Metric Function
open scoped ContDiff

abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma natlt (m : ℕ) : (m : ℕ∞ω) < ((⊤ : ℕ∞) : ℕ∞ω) := by
  exact_mod_cast ENat.natCast_lt_top m

lemma natle (m : ℕ) : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := (natlt m).le

lemma taylor {n : ℕ} (N : ℕ) (φ : EE n → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ) (hc : HasCompactSupport φ)
    (h0 : ∀ j < N, iteratedFDeriv ℝ j φ 0 = 0) :
    ∃ M, 0 ≤ M ∧ ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M * ‖x‖ ^ (N - j) := by
  obtain ⟨M, hM⟩ := (hφ.continuous_iteratedFDeriv (m := N) (natle N)).bounded_above_of_compact_support
    (hc.iteratedFDeriv N)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, ?_⟩
  have key : ∀ d j, j + d = N → ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M * ‖x‖ ^ d := by
    intro d
    induction d with
    | zero =>
      intro j hj x
      simp only [add_zero] at hj
      subst hj
      simpa using hM x
    | succ d ih =>
      intro j hj x
      have hjN : j < N := by omega
      have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j φ) :=
        hφ.differentiable_iteratedFDeriv (natlt j)
      have hb : ∀ y ∈ closedBall (0 : EE n) ‖x‖,
          ‖fderiv ℝ (iteratedFDeriv ℝ j φ) y‖ ≤ M * ‖x‖ ^ d := by
        intro y hy
        rw [norm_fderiv_iteratedFDeriv]
        have hy' : ‖y‖ ≤ ‖x‖ := by simpa using hy
        calc ‖iteratedFDeriv ℝ (j + 1) φ y‖ ≤ M * ‖y‖ ^ d := ih (j + 1) (by omega) y
          _ ≤ M * ‖x‖ ^ d := by gcongr
      have := (convex_closedBall (0 : EE n) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hdiff y) hb (mem_closedBall_self (norm_nonneg x))
        (show x ∈ closedBall (0 : EE n) ‖x‖ by simp)
      rw [h0 j hjN, sub_zero, sub_zero] at this
      calc ‖iteratedFDeriv ℝ j φ x‖ ≤ M * ‖x‖ ^ d * ‖x‖ := this
        _ = M * ‖x‖ ^ (d + 1) := by ring
  intro j hj x
  exact key (N - j) j (by omega) x

lemma bump_exists (n : ℕ) : ∃ ψ : EE n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ ∧ HasCompactSupport ψ ∧
    (∀ x, ‖x‖ ≤ 1/4 → ψ x = 1) ∧ (∀ x, 1/2 < ‖x‖ → x ∉ tsupport ψ) := by
  let f : ContDiffBump (0 : EE n) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, ?_⟩
  · intro x hx
    exact f.one_of_mem_closedBall (by simp only [mem_closedBall, dist_zero_right]; exact hx)
  · intro x hx
    rw [f.tsupport_eq]
    simp only [mem_closedBall, dist_zero_right, not_le]
    exact hx

noncomputable def P {n N : ℕ} (a : (k : Fin (N + 1)) → (Fin k.val → Fin n) → EE n → ℝ)
    (f : EE n → ℝ) (x : EE n) : ℝ :=
  ∑ k : Fin (N + 1), ∑ i : Fin k.val → Fin n,
    (-1 : ℝ) ^ k.val * iteratedFDerivWithin ℝ k.val (fun y => a k i y * f y)
      (ball (0 : EE n) 1) x (fun j => EuclideanSpace.single (i j) 1)

section
variable {n N : ℕ} (a : (k : Fin (N + 1)) → (Fin k.val → Fin n) → EE n → ℝ)
  (ha : ∀ k i, ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (a k i) (ball (0 : EE n) 1))

include ha in
lemma P_cont (f : EE n → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f) :
    ContinuousOn (P a f) (ball (0 : EE n) 1) := by
  unfold P
  apply continuousOn_finsetSum; intro k _
  apply continuousOn_finsetSum; intro i _
  apply ContinuousOn.mul continuousOn_const
  have h1 := ((ha k i).mul hf.contDiffOn).continuousOn_iteratedFDerivWithin (m := k.val)
    (natle _) isOpen_ball.uniqueDiffOn
  exact (continuous_eval_const _).comp_continuousOn h1

lemma P_zero (f : EE n → ℝ) (x : EE n) (hx : x ∈ ball (0 : EE n) 1) (hxf : x ∉ tsupport f) :
    P a f x = 0 := by
  unfold P
  apply Finset.sum_eq_zero; intro k _
  apply Finset.sum_eq_zero; intro i _
  rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
  have : x ∉ tsupport (fun y => a k i y * f y) := fun h => hxf (tsupport_mul_subset_right h)
  have h2 : iteratedFDeriv ℝ k.val (fun y => a k i y * f y) x = 0 := by
    by_contra h
    exact this (support_iteratedFDeriv_subset k.val (mem_support.mpr h))
  simp [h2]

include ha in
lemma P_bdd (f : EE n → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f) (hfc : HasCompactSupport f)
    (hsub : tsupport f ⊆ ball (0 : EE n) 1) :
    ∃ C, ∀ x ∈ ball (0 : EE n) 1, ‖P a f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hfc.isCompact).exists_bound_of_continuousOn ((P_cont a ha f hf).mono hsub)
  refine ⟨max C 0, fun x hx => ?_⟩
  by_cases h : x ∈ tsupport f
  · exact (hC x h).trans (le_max_left _ _)
  · rw [P_zero a f x hx h]; simp

include ha in
lemma P_integrable (u : EE n → ℝ) (hu : Integrable u (volume.restrict (ball (0 : EE n) 1)))
    (f : EE n → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f) (hfc : HasCompactSupport f)
    (hsub : tsupport f ⊆ ball (0 : EE n) 1) :
    Integrable (fun x => u x * P a f x) (volume.restrict (ball (0 : EE n) 1)) := by
  obtain ⟨C, hC⟩ := P_bdd a ha f hf hfc hsub
  refine Integrable.mono' (hu.norm.const_mul C)
    (hu.aestronglyMeasurable.mul ((P_cont a ha f hf).aestronglyMeasurable measurableSet_ball)) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul]
  calc ‖u x‖ * ‖P a f x‖ ≤ ‖u x‖ * C := mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)
    _ = C * ‖u x‖ := mul_comm _ _

include ha in
lemma P_add (f g : EE n → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) g) (x : EE n) (hx : x ∈ ball (0 : EE n) 1) :
    P a (f + g) x = P a f x + P a g x := by
  unfold P
  rw [← Finset.sum_add_distrib]; congr 1; ext k
  rw [← Finset.sum_add_distrib]; congr 1; ext i
  have e : (fun y => a k i y * (f + g) y) =
      (fun y => a k i y * f y) + (fun y => a k i y * g y) := by
    ext y; simp [mul_add]
  rw [e, iteratedFDerivWithin_add_apply
    ((((ha k i).mul hf.contDiffOn).contDiffWithinAt hx).of_le (natle _))
    ((((ha k i).mul hg.contDiffOn).contDiffWithinAt hx).of_le (natle _))
    isOpen_ball.uniqueDiffOn hx]
  simp [mul_add]

include ha in
lemma P_smul (c : ℝ) (f : EE n → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f)
    (x : EE n) (hx : x ∈ ball (0 : EE n) 1) :
    P a (c • f) x = c * P a f x := by
  unfold P
  rw [Finset.mul_sum]; congr 1; ext k
  rw [Finset.mul_sum]; congr 1; ext i
  have e : (fun y => a k i y * (c • f) y) = c • (fun y => a k i y * f y) := by
    ext y; simp; ring
  rw [e, iteratedFDerivWithin_const_smul_apply
    ((((ha k i).mul hf.contDiffOn).contDiffWithinAt hx).of_le (natle _))
    isOpen_ball.uniqueDiffOn hx]
  simp; ring

end

lemma core {n N : ℕ} (hn : 0 < n) (a : (k : Fin (N + 1)) → (Fin k.val → Fin n) → EE n → ℝ)
    (ha : ∀ k i, ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (a k i) (ball (0 : EE n) 1))
    (u : EE n → ℝ) (hu : Integrable u (volume.restrict (ball (0 : EE n) 1)))
    (B : TopologicalSpace.Opens (EE n)) (hB : (B : Set (EE n)) = ball 0 1)
    (Du : TestFunction B ℝ ⊤ → ℝ)
    (hDu : ∀ f, Du f = ∫ x, u x * P a f x ∂(volume.restrict (ball (0 : EE n) 1)))
    (hadd : ∀ f g, Du (f + g) = Du f + Du g)
    (hvan : ∀ f : TestFunction B ℝ ⊤, tsupport f ⊆ ball (0 : EE n) 1 \ {0} → Du f = 0)
    (φ : TestFunction B ℝ ⊤) (h0 : ∀ j < N, iteratedFDeriv ℝ j φ 0 = 0) : Du φ = 0 := by
  set μ : Measure (EE n) := volume.restrict (ball (0 : EE n) 1) with hμ
  have hφB : tsupport φ ⊆ ball (0 : EE n) 1 := hB ▸ φ.tsupport_subset
  obtain ⟨M, hM0, hM⟩ := taylor N φ φ.contDiff φ.hasCompactSupport h0
  obtain ⟨ψ, hψc, hψs, hψ1, hψ0⟩ := bump_exists n
  have hA : ∀ q : ℕ, ∃ A, ∀ x, ‖iteratedFDeriv ℝ q ψ x‖ ≤ A := fun q =>
    (hψc.continuous_iteratedFDeriv (natle q)).bounded_above_of_compact_support
      (hψs.iteratedFDeriv q)
  choose A hA using hA
  have hAa : ∀ (k : Fin (N + 1)) (i : Fin k.val → Fin n) (p : ℕ), ∃ C, ∀ x ∈ closedBall (0 : EE n) (1/2),
      ‖iteratedFDerivWithin ℝ p (a k i) (ball 0 1) x‖ ≤ C := by
    intro k i p
    exact (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (((ha k i).continuousOn_iteratedFDerivWithin (natle p) isOpen_ball.uniqueDiffOn).mono
        (closedBall_subset_ball (by norm_num)))
  choose Aa hAa using hAa
  let W : ℕ → ℝ := fun r => ∑ q ∈ Finset.range (r + 1), (r.choose q : ℝ) * |A q| * M
  have hsc : ∀ ε : ℝ, 0 < ε → ∀ y : EE n, ‖ε⁻¹ • y‖ = ε⁻¹ * ‖y‖ := by
    intro ε hε y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
  have gbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ r ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ r (fun y => ψ (ε⁻¹ • y) * φ y) x‖ ≤ W r := by
    intro ε hε hε1 r hr x
    have hψε : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y => ψ (ε⁻¹ • y)) :=
      hψc.comp (contDiff_const_smul _)
    refine (norm_iteratedFDeriv_mul_le hψε φ.contDiff x (natle r)).trans ?_
    apply Finset.sum_le_sum; intro q hq
    have hqr : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [iteratedFDeriv_comp_const_smul ε⁻¹ (hψc.of_le (natle q))]
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    by_cases hx : ‖x‖ ≤ ε
    · have h1 : ‖iteratedFDeriv ℝ q ψ (ε⁻¹ • x)‖ ≤ |A q| := (hA q _).trans (le_abs_self _)
      have h2 : ‖iteratedFDeriv ℝ (r - q) φ x‖ ≤ M * ‖x‖ ^ (N - (r - q)) := hM _ (by omega) x
      have h3 : ε⁻¹ ^ q * ‖x‖ ^ (N - (r - q)) ≤ 1 := by
        rw [show N - (r - q) = (N - r) + q by omega]
        calc ε⁻¹ ^ q * ‖x‖ ^ ((N - r) + q) ≤ ε⁻¹ ^ q * ε ^ ((N - r) + q) := by gcongr
          _ = ε ^ (N - r) := by
            rw [pow_add, inv_pow, mul_comm (ε ^ (N - r)), ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
          _ ≤ 1 := pow_le_one₀ hε.le hε1
      calc (r.choose q : ℝ) * (ε⁻¹ ^ q * ‖iteratedFDeriv ℝ q ψ (ε⁻¹ • x)‖) *
            ‖iteratedFDeriv ℝ (r - q) φ x‖
          ≤ (r.choose q : ℝ) * (ε⁻¹ ^ q * |A q|) * (M * ‖x‖ ^ (N - (r - q))) := by gcongr
        _ = (r.choose q : ℝ) * |A q| * M * (ε⁻¹ ^ q * ‖x‖ ^ (N - (r - q))) := by ring
        _ ≤ (r.choose q : ℝ) * |A q| * M * 1 := by gcongr
        _ = _ := by ring
    · have hz : iteratedFDeriv ℝ q ψ (ε⁻¹ • x) = 0 := by
        have hn' : ε⁻¹ • x ∉ tsupport ψ := by
          apply hψ0
          rw [hsc ε hε]
          have : ε < ‖x‖ := lt_of_not_ge hx
          rw [← div_eq_inv_mul, lt_div_iff₀ hε]
          linarith
        by_contra h
        exact hn' (support_iteratedFDeriv_subset q (mem_support.mpr h))
      rw [hz, norm_zero, mul_zero, mul_zero, zero_mul]
      positivity
  have gnot : ∀ ε : ℝ, 0 < ε → ∀ x : EE n, ε < ‖x‖ →
      x ∉ tsupport (fun y => ψ (ε⁻¹ • y) * φ y) := by
    intro ε hε x hx
    rw [notMem_tsupport_iff_eventuallyEq]
    have hU : IsOpen {y : EE n | ε / 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hxU : x ∈ {y : EE n | ε / 2 < ‖y‖} := by
      simp only [mem_setOf_eq]; linarith
    filter_upwards [hU.mem_nhds hxU] with y hy
    have : ε⁻¹ • y ∉ tsupport ψ := by
      apply hψ0
      rw [hsc ε hε, ← div_eq_inv_mul, lt_div_iff₀ hε]
      linarith
    simp [image_eq_zero_of_notMem_tsupport this]
  let Cst : ℝ := ∑ k : Fin (N + 1), ∑ i : Fin k.val → Fin n, ∑ p ∈ Finset.range (k.val + 1),
      (k.val.choose p : ℝ) * |Aa k i p| * W (k.val - p)
  have Pbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ x ∈ ball (0 : EE n) 1,
      ‖P a (fun y => ψ (ε⁻¹ • y) * φ y) x‖ ≤ (closedBall (0 : EE n) ε).indicator (fun _ => Cst) x := by
    intro ε hε hε2 x hx
    by_cases hxe : ‖x‖ ≤ ε
    · rw [indicator_of_mem (by simpa using hxe)]
      unfold P
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      simp only [EuclideanSpace.norm_single, norm_one, Finset.prod_const_one, mul_one]
      have hgc : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y => ψ (ε⁻¹ • y) * φ y) (ball 0 1) :=
        ((hψc.comp (contDiff_const_smul _)).mul φ.contDiff).contDiffOn
      refine (norm_iteratedFDerivWithin_mul_le (ha k i) hgc isOpen_ball.uniqueDiffOn hx
        (natle k.val)).trans ?_
      apply Finset.sum_le_sum; intro p hp
      have hpk : p ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hkN := k.is_le
      rw [iteratedFDerivWithin_of_isOpen (f := fun y => ψ (ε⁻¹ • y) * φ y) (k.val - p)
        isOpen_ball hx]
      have e1 : ‖iteratedFDerivWithin ℝ p (a k i) (ball 0 1) x‖ ≤ |Aa k i p| :=
        (hAa k i p x (by simp only [mem_closedBall, dist_zero_right]; linarith)).trans
          (le_abs_self _)
      have e2 := gbound ε hε (by linarith) (k.val - p) (by omega) x
      gcongr
    · rw [indicator_of_notMem (by simpa using hxe)]
      rw [P_zero a _ x hx (gnot ε hε x (lt_of_not_ge hxe))]
      simp
  have Ibound : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      |Du φ| ≤ Cst * ∫ x in closedBall (0 : EE n) ε, ‖u x‖ ∂μ := by
    intro ε hε hε2
    let gt : TestFunction B ℝ ⊤ :=
      ⟨fun y => ψ (ε⁻¹ • y) * φ y, (hψc.comp (contDiff_const_smul _)).mul φ.contDiff,
        φ.hasCompactSupport.mul_left,
        (tsupport_mul_subset_right).trans φ.tsupport_subset⟩
    have hgt : (⇑gt : EE n → ℝ) = fun y => ψ (ε⁻¹ • y) * φ y := rfl
    have hsplit : Du φ = Du gt + Du (φ - gt) := by
      rw [← hadd, add_sub_cancel]
    have hrest : Du (φ - gt) = 0 := by
      apply hvan
      intro x hx
      refine ⟨hB ▸ (φ - gt).tsupport_subset hx, ?_⟩
      rintro rfl
      revert hx
      rw [imp_false, notMem_tsupport_iff_eventuallyEq]
      filter_upwards [ball_mem_nhds (0 : EE n) (by positivity : (0:ℝ) < ε / 4)] with y hy
      simp only [mem_ball, dist_zero_right] at hy
      have h1 : ψ (ε⁻¹ • y) = 1 := by
        apply hψ1
        rw [hsc ε hε, ← div_eq_inv_mul, div_le_iff₀ hε]
        linarith
      have : (φ - gt) y = φ y - gt y := rfl
      rw [this, hgt]
      simp [h1]
    rw [hsplit, hrest, add_zero, hDu gt, hgt]
    have hint : Integrable (fun x => (closedBall (0 : EE n) ε).indicator
        (fun x => Cst * ‖u x‖) x) μ :=
      (hu.norm.const_mul Cst).indicator measurableSet_closedBall
    calc |∫ x, u x * P a (fun y => ψ (ε⁻¹ • y) * φ y) x ∂μ|
        = ‖∫ x, u x * P a (fun y => ψ (ε⁻¹ • y) * φ y) x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, (closedBall (0 : EE n) ε).indicator (fun x => Cst * ‖u x‖) x ∂μ := by
          apply norm_integral_le_of_norm_le hint
          refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
          have := Pbound ε hε hε2 x hx
          rw [norm_mul]
          by_cases hxe : x ∈ closedBall (0 : EE n) ε
          · rw [indicator_of_mem hxe] at this ⊢
            calc ‖u x‖ * ‖P a (fun y => ψ (ε⁻¹ • y) * φ y) x‖ ≤ ‖u x‖ * Cst :=
                  mul_le_mul_of_nonneg_left this (norm_nonneg _)
              _ = Cst * ‖u x‖ := mul_comm _ _
          · rw [indicator_of_notMem hxe] at this ⊢
            have h0' : ‖P a (fun y => ψ (ε⁻¹ • y) * φ y) x‖ = 0 :=
              le_antisymm this (norm_nonneg _)
            rw [h0', mul_zero]
      _ = Cst * ∫ x in closedBall (0 : EE n) ε, ‖u x‖ ∂μ := by
          rw [integral_indicator measurableSet_closedBall, integral_const_mul]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hT : Tendsto (fun ε => ∫ x in closedBall (0 : EE n) ε, ‖u x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    apply hu.norm.tendsto_setIntegral_nhds_zero
    have h1 := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ => closedBall (0 : EE n) r)
      (a := 0) (fun r _ => measurableSet_closedBall.nullMeasurableSet)
      (fun i j _ hij => closedBall_subset_closedBall hij)
      ⟨1, one_pos, by
        rw [hμ, Measure.restrict_apply measurableSet_closedBall]
        exact (lt_of_le_of_lt (measure_mono inter_subset_left) measure_closedBall_lt_top).ne⟩
    have h2 : μ (⋂ r > (0 : ℝ), closedBall (0 : EE n) r) = 0 := by
      apply measure_mono_null (t := {0})
      · intro x hx
        simp only [mem_iInter, mem_closedBall, dist_zero_right] at hx
        simp only [mem_singleton_iff]
        by_contra hne
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
        have := hx (‖x‖ / 2) (half_pos hpos)
        linarith
      · rw [hμ, Measure.restrict_apply (measurableSet_singleton 0)]
        exact measure_mono_null inter_subset_left (measure_singleton 0)
    rw [h2] at h1
    exact h1
  have hlim : Tendsto (fun ε => Cst * ∫ x in closedBall (0 : EE n) ε, ‖u x‖ ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hT.const_mul Cst
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |Du φ| ≤ Cst * ∫ x in closedBall (0 : EE n) ε, ‖u x‖ ∂μ := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1/2 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
    filter_upwards [h1, h2] with ε hε1 hε2
    exact Ibound ε hε1 hε2.le
  exact abs_nonpos_iff.mp (ge_of_tendsto hlim hev)

noncomputable def jet (n N : ℕ) (B : TopologicalSpace.Opens (EE n)) :
    TestFunction B ℝ ((N - 1 : ℕ) : ℕ∞) →L[ℝ] ((Σ k : Fin N, Fin k.val → Fin n) → ℝ) :=
  TestFunction.mkCLM ℝ
    (fun ψ ki => iteratedFDeriv ℝ ki.1.val (ψ : EE n → ℝ) 0
      (fun t => EuclideanSpace.single (ki.2 t) 1))
    (fun f g => by
      funext ki
      have hk : ((ki.1.val : ℕ) : ℕ∞ω) ≤ (((N - 1 : ℕ) : ℕ∞) : ℕ∞ω) := by
        have := ki.1.is_lt
        exact_mod_cast (show ki.1.val ≤ N - 1 by omega)
      have e : ((f + g : TestFunction B ℝ ((N - 1 : ℕ) : ℕ∞)) : EE n → ℝ) = (f : EE n → ℝ) + g := rfl
      simp only [Pi.add_apply]
      rw [e, iteratedFDeriv_add_apply (f.contDiff.of_le hk).contDiffAt (g.contDiff.of_le hk).contDiffAt]
      rfl)
    (fun c f => by
      funext ki
      have hk : ((ki.1.val : ℕ) : ℕ∞ω) ≤ (((N - 1 : ℕ) : ℕ∞) : ℕ∞ω) := by
        have := ki.1.is_lt
        exact_mod_cast (show ki.1.val ≤ N - 1 by omega)
      have e : ((c • f : TestFunction B ℝ ((N - 1 : ℕ) : ℕ∞)) : EE n → ℝ) = c • (f : EE n → ℝ) := rfl
      rw [e, iteratedFDeriv_const_smul_apply (f.contDiff.of_le hk).contDiffAt]
      rfl)
    (fun K K_sub => by
      apply continuous_pi; intro ki
      have hk : ki.1.val ≤ (((N - 1 : ℕ) : ℕ∞)) := by
        have := ki.1.is_lt
        exact_mod_cast (show ki.1.val ≤ N - 1 by omega)
      have e : (fun f : ContDiffMapSupportedIn (EE n) ℝ ((N - 1 : ℕ) : ℕ∞) K => iteratedFDeriv ℝ ki.1.val
          ((TestFunction.ofSupportedIn K_sub f : TestFunction B ℝ ((N - 1 : ℕ) : ℕ∞)) : EE n → ℝ) 0
          (fun t => EuclideanSpace.single (ki.2 t) 1)) =
          fun f => (ContDiffMapSupportedIn.structureMapCLM ℝ ((N - 1 : ℕ) : ℕ∞) ki.1.val f) 0
            (fun t => EuclideanSpace.single (ki.2 t) 1) := by
        funext f
        rw [ContDiffMapSupportedIn.structureMapCLM_apply, if_pos hk]
        rfl
      exact e ▸ ((continuous_eval_const _).comp ((continuous_eval_const _).comp
        (ContDiffMapSupportedIn.structureMapCLM ℝ _ ki.1.val).continuous)))

end OMA.P_mo_372837

open MeasureTheory Filter Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_372837.main := by
  intro n N hn E B μ a u ha hell hu Du hvan
  have hB : (B : Set E) = ball (0 : E) 1 := rfl
  have hDu : ∀ f, Du f = ∫ x, u x * OMA.P_mo_372837.P a f x
      ∂(volume.restrict (ball (0 : OMA.P_mo_372837.EE n) 1)) := fun f => rfl
  have hint : ∀ f : TestFunction B ℝ ⊤, Integrable (fun x => u x * OMA.P_mo_372837.P a f x)
      (volume.restrict (ball (0 : OMA.P_mo_372837.EE n) 1)) :=
    fun f => OMA.P_mo_372837.P_integrable a ha u hu f f.contDiff f.hasCompactSupport
      (hB ▸ f.tsupport_subset)
  have hadd : ∀ f g : TestFunction B ℝ ⊤, Du (f + g) = Du f + Du g := by
    intro f g
    rw [hDu, hDu, hDu, ← integral_add (hint f) (hint g)]
    apply integral_congr_ae
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
    have e : ((f + g : TestFunction B ℝ ⊤) : OMA.P_mo_372837.EE n → ℝ) =
        (f : OMA.P_mo_372837.EE n → ℝ) + g := rfl
    simp only [e]
    rw [OMA.P_mo_372837.P_add a ha f g f.contDiff g.contDiff x hx]; ring
  have hsmul : ∀ (c : ℝ) (f : TestFunction B ℝ ⊤), Du (c • f) = (RingHom.id ℝ) c • Du f := by
    intro c f
    rw [RingHom.id_apply, smul_eq_mul, hDu, hDu, ← integral_const_mul]
    apply integral_congr_ae
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
    have e : ((c • f : TestFunction B ℝ ⊤) : OMA.P_mo_372837.EE n → ℝ) =
        c • (f : OMA.P_mo_372837.EE n → ℝ) := rfl
    simp only [e]
    rw [OMA.P_mo_372837.P_smul a ha c f f.contDiff x hx]; ring
  have hvan' : ∀ f : TestFunction B ℝ ⊤,
      tsupport f ⊆ ball (0 : OMA.P_mo_372837.EE n) 1 \ {0} → Du f = 0 :=
    fun f hf => hvan f hf
  have hcore := fun φ h0 => OMA.P_mo_372837.core hn a ha u hu B hB Du hDu hadd hvan' φ h0
  rcases Nat.eq_zero_or_pos N with hN | hN
  · left
    intro φ
    exact hcore φ (fun j hj => absurd hj (by omega))
  · right
    refine ⟨N - 1, by omega, ?_⟩
    let J := OMA.P_mo_372837.jet n N B
    let Mo : TestFunction B ℝ ⊤ →L[ℝ] TestFunction B ℝ ((N - 1 : ℕ) : ℕ∞) :=
      TestFunction.monoCLM ℝ
    let Dl : TestFunction B ℝ ⊤ →ₗ[ℝ] ℝ := ⟨⟨Du, hadd⟩, hsmul⟩
    let Jl : TestFunction B ℝ ⊤ →ₗ[ℝ] ((Σ k : Fin N, Fin k.val → Fin n) → ℝ) :=
      (J.comp Mo).toLinearMap
    have hMo : ∀ φ : TestFunction B ℝ ⊤,
        ((Mo φ : TestFunction B ℝ ((N - 1 : ℕ) : ℕ∞)) : OMA.P_mo_372837.EE n → ℝ) = φ := by
      intro φ
      rw [TestFunction.monoCLM_apply, if_pos ⟨le_top, le_rfl⟩]
    have hJ : ∀ φ : TestFunction B ℝ ⊤, Jl φ = fun ki => iteratedFDeriv ℝ ki.1.val
        (φ : OMA.P_mo_372837.EE n → ℝ) 0 (fun t => EuclideanSpace.single (ki.2 t) 1) := by
      intro φ
      show J (Mo φ) = _
      rw [← hMo φ]
      rfl
    have hjet0 : ∀ φ : TestFunction B ℝ ⊤, Jl φ = 0 → ∀ j < N,
        iteratedFDeriv ℝ j (φ : OMA.P_mo_372837.EE n → ℝ) 0 = 0 := by
      intro φ hφ j hj
      have h1 : ∀ i : Fin j → Fin n, iteratedFDeriv ℝ j (φ : OMA.P_mo_372837.EE n → ℝ) 0
          (fun t => EuclideanSpace.single (i t) 1) = 0 := by
        intro i
        have := congrFun hφ ⟨⟨j, hj⟩, i⟩
        rw [hJ] at this
        exact this
      apply ContinuousMultilinearMap.toMultilinearMap_injective
      apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      intro v
      simpa using h1 v
    have hker : LinearMap.ker Jl ≤ LinearMap.ker Dl := by
      intro φ hφ
      rw [LinearMap.mem_ker] at hφ ⊢
      exact hcore φ (hjet0 φ hφ)
    obtain ⟨g, hg⟩ := LinearMap.exists_extend
      (((LinearMap.ker Jl).liftQ Dl hker).comp Jl.quotKerEquivRange.symm.toLinearMap)
    have hgJ : ∀ φ, g (Jl φ) = Du φ := by
      intro φ
      have := LinearMap.congr_fun hg ⟨Jl φ, LinearMap.mem_range_self Jl φ⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
      rw [this, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    let gc : ((Σ k : Fin N, Fin k.val → Fin n) → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap g
    refine ⟨gc.comp J, fun φ => ?_⟩
    show gc (J (Mo φ)) = Du φ
    exact hgJ φ
