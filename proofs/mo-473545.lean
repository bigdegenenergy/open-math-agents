import OMAStatements.S_mo_473545

open OMA.S_mo_473545 Set Topology Filter

namespace OMA.P_mo_473545

/-! Part 1: Basic algebraic identities -/

lemma complexDevelop_complexify (c : ℝ) (p : R4) :
    complexDevelop c (complexify p) = complexify (develop c p) := by
  simp only [complexDevelop, complexify, develop, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_⟩
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_exp]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_exp]

lemma complexDevelop_add_deckStep (c : ℝ) (z : C4) :
    complexDevelop c (z + deckStep) = complexBoost c (complexDevelop c z) := by
  rcases z with ⟨z1, z2, z3, z4⟩
  simp only [complexDevelop, deckStep, complexBoost, Prod.mk_add_mk, add_zero, Prod.mk.injEq,
    and_true]
  refine ⟨?_, ?_⟩
  · rw [mul_add, mul_one, ← add_assoc, Complex.exp_add, Complex.ofReal_exp, mul_comm]
  · rw [mul_add, mul_one, sub_add_eq_sub_sub, sub_eq_add_neg (z1 - (c : ℂ) * z2),
      Complex.exp_add, ← Complex.ofReal_neg, Complex.ofReal_exp, mul_comm]

lemma futureCone_futureVector {p : R4} (hp : p ∈ positiveWedge) :
    futureCone (futureVector p) := by
  rcases hp with ⟨h1, h2⟩
  refine ⟨h1, h2, ?_⟩
  simp only [futureVector]
  nlinarith

lemma futureVector_boost (s : ℝ) (p : R4) :
    futureVector (boost s p) = boost s (futureVector p) := by
  simp [futureVector, boost]

/-! Part 2: Analyticity and bijectivity of derivative of complexDevelop -/

noncomputable def developDeriv (c : ℝ) (z : C4) : C4 →L[ℂ] C4 :=
  let e1 := Complex.exp (z.1 + (c : ℂ) * z.2.1)
  let e2 := Complex.exp (z.1 - (c : ℂ) * z.2.1)
  let p1 : C4 →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)
  let p2 : C4 →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
  let p34 : C4 →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
  let L1 : C4 →L[ℂ] ℂ := e1 • (p1 + (c : ℂ) • p2)
  let L2 : C4 →L[ℂ] ℂ := e2 • (p1 - (c : ℂ) • p2)
  L1.prod (L2.prod p34)

lemma hasFDerivAt_complexDevelop (c : ℝ) (z : C4) :
    HasFDerivAt (complexDevelop c) (developDeriv c z) z := by
  have hp1 : HasFDerivAt (fun w : C4 => w.1) (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)) z :=
    hasFDerivAt_fst
  have hp2 : HasFDerivAt (fun w : C4 => w.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))) z :=
    hasFDerivAt_fst.comp z hasFDerivAt_snd
  have hp34 : HasFDerivAt (fun w : C4 => w.2.2)
      ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))) z :=
    hasFDerivAt_snd.comp z hasFDerivAt_snd
  have h1 : HasFDerivAt (fun w : C4 => Complex.exp (w.1 + (c : ℂ) * w.2.1))
      (Complex.exp (z.1 + (c : ℂ) * z.2.1) •
        (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ) +
          (c : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp
            (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))))) z := by
    have hlin := hp1.add (hp2.const_mul (c : ℂ))
    simpa [smul_eq_mul] using hlin.cexp
  have h2 : HasFDerivAt (fun w : C4 => Complex.exp (w.1 - (c : ℂ) * w.2.1))
      (Complex.exp (z.1 - (c : ℂ) * z.2.1) •
        (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ) -
          (c : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp
            (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))))) z := by
    have hlin := hp1.sub (hp2.const_mul (c : ℂ))
    simpa [smul_eq_mul] using hlin.cexp
  exact h1.prodMk (h2.prodMk hp34)

lemma complexDevelop_analytic_and_bijective {c : ℝ} (hc : 0 < c) (z : C4) :
    AnalyticAt ℂ (complexDevelop c) z ∧ Function.Bijective (fderiv ℂ (complexDevelop c) z) := by
  constructor
  · have hp1 : AnalyticAt ℂ (fun w : C4 => w.1) z :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)).analyticAt z
    have hp2 : AnalyticAt ℂ (fun w : C4 => w.2.1) z :=
      ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).analyticAt z
    have hp34 : AnalyticAt ℂ (fun w : C4 => w.2.2) z :=
      ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))).analyticAt z
    have h1 : AnalyticAt ℂ (fun w : C4 => Complex.exp (w.1 + (c : ℂ) * w.2.1)) z :=
      (hp1.add (analyticAt_const.mul hp2)).cexp
    have h2 : AnalyticAt ℂ (fun w : C4 => Complex.exp (w.1 - (c : ℂ) * w.2.1)) z :=
      (hp1.sub (analyticAt_const.mul hp2)).cexp
    exact h1.prod (h2.prod hp34)
  · rw [(hasFDerivAt_complexDevelop c z).fderiv]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
    have h2c : (2 : ℂ) * (c : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hcC
    let e1 := Complex.exp (z.1 + (c : ℂ) * z.2.1)
    let e2 := Complex.exp (z.1 - (c : ℂ) * z.2.1)
    have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
    have he2 : e2 ≠ 0 := Complex.exp_ne_zero _
    let inv : C4 → C4 := fun w =>
      ((w.1 / e1 + w.2.1 / e2) / 2, (w.1 / e1 - w.2.1 / e2) / (2 * (c : ℂ)), w.2.2.1, w.2.2.2)
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro u
      rcases u with ⟨u1, u2, u3, u4⟩
      simp only [developDeriv, inv, e1, e2, ContinuousLinearMap.prod_apply, smul_apply,
        add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · field_simp [Complex.exp_ne_zero]; try ring
      · field_simp [Complex.exp_ne_zero, hcC]; try ring
    · intro w
      rcases w with ⟨w1, w2, w3, w4⟩
      simp only [developDeriv, inv, e1, e2, ContinuousLinearMap.prod_apply, smul_apply,
        add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · field_simp [Complex.exp_ne_zero, hcC]; try ring
      · field_simp [Complex.exp_ne_zero, hcC]; try ring

/-! Part 3: Local CoordinateSlice construction -/

noncomputable def wickFwd : C4 →L[ℂ] C4 :=
  let p1 : C4 →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)
  let p2 : C4 →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
  let p34 : C4 →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
  (Complex.I • p1 - p2).prod ((Complex.I • p1 + p2).prod p34)

noncomputable def wickInv : C4 →L[ℂ] C4 :=
  let p1 : C4 →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)
  let p2 : C4 →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
  let p34 : C4 →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
  ((-Complex.I / 2) • (p1 + p2)).prod (((1 / 2 : ℂ) • (p2 - p1)).prod p34)

lemma wickFwd_wickInv (w : C4) : wickFwd (wickInv w) = w := by
  rcases w with ⟨w1, w2, w3, w4⟩
  simp only [wickFwd, wickInv, ContinuousLinearMap.prod_apply, smul_apply,
    add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq,
    and_true]
  refine ⟨?_, ?_⟩
  · linear_combination -((w1 + w2) / 2) * Complex.I_sq
  · linear_combination -((w1 + w2) / 2) * Complex.I_sq

lemma wickInv_wickFwd (z : C4) : wickInv (wickFwd z) = z := by
  rcases z with ⟨z1, z2, z3, z4⟩
  simp only [wickFwd, wickInv, ContinuousLinearMap.prod_apply, smul_apply,
    add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq,
    and_true]
  refine ⟨?_, ?_⟩
  · linear_combination -z1 * Complex.I_sq
  · ring

lemma minkowski_wickFwd (u v : C4) :
    minkowski (wickFwd u) (wickFwd v) =
      2 * u.1 * v.1 + 2 * u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2 := by
  rcases u with ⟨u1, u2, u3, u4⟩
  rcases v with ⟨v1, v2, v3, v4⟩
  simp only [minkowski, wickFwd, ContinuousLinearMap.prod_apply, smul_apply,
    add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  linear_combination -2 * u1 * v1 * Complex.I_sq

lemma star_complexify (x : R4) : star (complexify x) = complexify x := by
  rcases x with ⟨x1, x2, x3, x4⟩
  simp [complexify, Prod.star_def]

lemma norm_star_C4 (z : C4) : ‖star z‖ = ‖z‖ := by
  rcases z with ⟨z1, z2, z3, z4⟩
  simp [Prod.star_def, Prod.norm_def]

lemma exists_coordinateSlice_of_real (p : R4) : Nonempty (CoordinateSlice (complexify p)) := by
  let q := complexify p
  let r : ℝ := 1 / (‖wickInv‖ + 1)
  have hr : 0 < r := by positivity
  have hq_star : star q = q := star_complexify p
  refine ⟨{
    F := fun z => q + wickFwd z
    G := fun w => wickInv (w - q)
    radius := 4
    radius_pos := by norm_num
    region := Metric.ball q r
    isOpen_region := Metric.isOpen_ball
    connected_region := (convex_ball q r).isPreconnected
    center_mem := Metric.mem_ball_self hr
    centerReal := hq_star
    F_center := by simp [q]
    G_center := by simp [q]
    smoothF := ((contDiff_const (c := q)).add wickFwd.contDiff).contDiffOn
    smoothG := fun w _ =>
      (wickInv.contDiff.comp (contDiff_id.sub (contDiff_const (c := q)))).contDiffAt
    G_range := fun w hw => by
      rw [Metric.mem_ball, dist_zero_right]
      have hdist : ‖star w - q‖ < r := by
        have h1 : star w - q = star (w - q) := by rw [star_sub, hq_star]
        rw [h1, norm_star_C4]
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖wickInv (star w - q)‖
          ≤ ‖wickInv‖ * ‖star w - q‖ := wickInv.le_opNorm _
        _ ≤ ‖wickInv‖ * r := mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
        _ < 1 := by
            dsimp only [r]
            rw [mul_one_div, div_lt_one (by positivity)]
            linarith
        _ = 4 / 4 := by norm_num
    rightInv := fun w _ => Filter.EventuallyEq.of_eq <| funext fun z => by
      simp [Function.comp, wickFwd_wickInv]
    leftInv_atCenter := Filter.EventuallyEq.of_eq <| funext fun z => by
      simp [Function.comp, wickInv_wickFwd]
    real_metric := fun x _ u v => by
      have hfderiv : fderiv ℂ (fun z => q + wickFwd z) (complexify x) = wickFwd :=
        (wickFwd.hasFDerivAt.const_add q).fderiv
      rw [pullbackMinkowski, hfderiv, minkowski_wickFwd]
      simp [complexify]
    positive_metric := fun x _ u hu => by
      have hfderiv : fderiv ℂ (fun z => q + wickFwd z) (complexify x) = wickFwd :=
        (wickFwd.hasFDerivAt.const_add q).fderiv
      rw [pullbackMinkowski, hfderiv, minkowski_wickFwd]
      simp only [complexify]
      have hre : (2 * (u.1 : ℂ) * u.1 + 2 * u.2.1 * u.2.1 + u.2.2.1 * u.2.2.1 +
          u.2.2.2 * u.2.2.2).re =
          2 * u.1 ^ 2 + 2 * u.2.1 ^ 2 + u.2.2.1 ^ 2 + u.2.2.2 ^ 2 := by
        simp [pow_two]
        ring
      rw [hre]
      rcases u with ⟨u1, u2, u3, u4⟩
      have hne : u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0 ∨ u4 ≠ 0 := by
        by_contra h
        push Not at h
        exact hu (by simp [h])
      rcases hne with h1 | h2 | h3 | h4
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg u2, sq_nonneg u3, sq_nonneg u4]
      · nlinarith [sq_nonneg u1, sq_pos_of_ne_zero h2, sq_nonneg u3, sq_nonneg u4]
      · nlinarith [sq_nonneg u1, sq_nonneg u2, sq_pos_of_ne_zero h3, sq_nonneg u4]
      · nlinarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg u3, sq_pos_of_ne_zero h4]
  }⟩

/-! Part 4: Chronological separation (Conjuncts 7 and 8) -/

lemma develop_mem_positiveWedge (c : ℝ) (p : R4) : develop c p ∈ positiveWedge :=
  ⟨Real.exp_pos _, Real.exp_pos _⟩

lemma develop_shift (c n : ℝ) (p : R4) :
    develop c (shift n p) = boost (c * n) (develop c p) := by
  rcases p with ⟨p1, p2, p3, p4⟩
  simp only [develop, shift, boost, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_⟩
  · rw [mul_add, ← add_assoc, Real.exp_add, mul_comm]
  · rw [mul_add, sub_add_eq_sub_sub, sub_eq_add_neg (p1 - c * p2), Real.exp_add, mul_comm]

lemma boost_sub (s : ℝ) (a b : R4) : boost s (a - b) = boost s a - boost s b := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  simp only [boost, Prod.mk_sub_mk, Prod.mk.injEq, and_true]
  exact ⟨mul_sub _ _ _, mul_sub _ _ _⟩

lemma futureCone_boost_iff (s : ℝ) (v : R4) : futureCone (boost s v) ↔ futureCone v := by
  rcases v with ⟨v1, v2, v3, v4⟩
  simp only [futureCone, boost]
  have h1 : 0 < Real.exp s := Real.exp_pos s
  have h2 : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hmul : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · rintro ⟨hv1, hv2, hq⟩
    refine ⟨pos_of_mul_pos_right hv1 h1.le, pos_of_mul_pos_right hv2 h2.le, ?_⟩
    have : 2 * (Real.exp s * v1) * (Real.exp (-s) * v2) = 2 * v1 * v2 := by
      calc 2 * (Real.exp s * v1) * (Real.exp (-s) * v2)
          = 2 * (Real.exp s * Real.exp (-s)) * v1 * v2 := by ring
        _ = 2 * v1 * v2 := by rw [hmul]; ring
    linarith
  · rintro ⟨hv1, hv2, hq⟩
    refine ⟨mul_pos h1 hv1, mul_pos h2 hv2, ?_⟩
    have : 2 * (Real.exp s * v1) * (Real.exp (-s) * v2) = 2 * v1 * v2 := by
      calc 2 * (Real.exp s * v1) * (Real.exp (-s) * v2)
          = 2 * (Real.exp s * Real.exp (-s)) * v1 * v2 := by ring
        _ = 2 * v1 * v2 := by rw [hmul]; ring
    linarith

lemma dual_futureCone_pos {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγδ : γ ^ 2 + δ ^ 2 ≤ 2 * α * β) {d : R4} (hd : futureCone d) :
    0 < β * d.1 + α * d.2.1 - γ * d.2.2.1 - δ * d.2.2.2 := by
  rcases hd with ⟨hd1, hd2, hdq⟩
  have hpos : 0 < β * d.1 + α * d.2.1 := by positivity
  have hcs : (γ * d.2.2.1 + δ * d.2.2.2) ^ 2 ≤
      (γ ^ 2 + δ ^ 2) * (d.2.2.1 ^ 2 + d.2.2.2 ^ 2) := by
    nlinarith [sq_nonneg (γ * d.2.2.2 - δ * d.2.2.1)]
  have ham : 4 * α * β * d.1 * d.2.1 ≤ (β * d.1 + α * d.2.1) ^ 2 := by
    nlinarith [sq_nonneg (β * d.1 - α * d.2.1)]
  have hlt : (γ * d.2.2.1 + δ * d.2.2.2) ^ 2 < (β * d.1 + α * d.2.1) ^ 2 := by
    by_cases h0 : γ ^ 2 + δ ^ 2 = 0
    · have hγ : γ = 0 := by nlinarith [sq_nonneg γ, sq_nonneg δ]
      have hδ : δ = 0 := by nlinarith [sq_nonneg γ, sq_nonneg δ]
      rw [hγ, hδ]
      nlinarith
    · have hpos0 : 0 < γ ^ 2 + δ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hstep : (γ ^ 2 + δ ^ 2) * (d.2.2.1 ^ 2 + d.2.2.2 ^ 2) <
          (2 * α * β) * (2 * d.1 * d.2.1) := by
        calc (γ ^ 2 + δ ^ 2) * (d.2.2.1 ^ 2 + d.2.2.2 ^ 2)
            < (γ ^ 2 + δ ^ 2) * (2 * d.1 * d.2.1) := mul_lt_mul_of_pos_left hdq hpos0
          _ ≤ (2 * α * β) * (2 * d.1 * d.2.1) := mul_le_mul_of_nonneg_right hγδ (by positivity)
      linarith
  nlinarith

lemma timelikeWedgePath_iff {a b : R4} (ha : a ∈ positiveWedge) (_hb : b ∈ positiveWedge) :
    (∃ f, TimelikeWedgePath f ∧ f 0 = a ∧ f 1 = b) ↔ futureCone (b - a) := by
  constructor
  · rintro ⟨f, ⟨hcont, _, hderiv⟩, hf0, hf1⟩
    have hdiff_lin : ∀ (L : R4 →L[ℝ] ℝ), (∀ d, futureCone d → 0 < L d) → 0 < L (b - a) := by
      intro L hL
      have hcontL : ContinuousOn (L ∘ f) (Icc 0 1) := L.continuous.comp_continuousOn hcont
      have hderivL : ∀ t ∈ Ioo 0 1, ∃ v, HasDerivAt (L ∘ f) v t ∧ 0 < v := by
        intro t ht
        obtain ⟨d, hd, hcone⟩ := hderiv t ht
        exact ⟨L d, L.hasFDerivAt.comp_hasDerivAt t hd, hL d hcone⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (L ∘ f)
        (fun t => if h : t ∈ Ioo 0 1 then (hderivL t h).choose else 0)
        (by norm_num : (0 : ℝ) < 1) hcontL
        (fun t ht => by simpa [ht] using (hderivL t ht).choose_spec.1)
      simp only [hc, ↓reduceDIte] at hslope
      have hpos : 0 < (hderivL c hc).choose := (hderivL c hc).choose_spec.2
      rw [hslope] at hpos
      have hval : (L ∘ f) 1 - (L ∘ f) 0 = L (b - a) := by
        simp [Function.comp, hf0, hf1, map_sub]
      linarith
    have h1 : 0 < (b - a).1 :=
      hdiff_lin (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) (fun d hd => hd.1)
    have h2 : 0 < (b - a).2.1 :=
      hdiff_lin ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) (fun d hd => hd.2.1)
    refine ⟨h1, h2, ?_⟩
    by_contra hnot
    push Not at hnot
    set α := (b - a).1
    set β := (b - a).2.1
    set x := (b - a).2.2.1
    set y := (b - a).2.2.2
    have hxy_pos : 0 < x ^ 2 + y ^ 2 := lt_of_lt_of_le (by positivity) hnot
    set r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy_pos
    set s := Real.sqrt (2 * α * β)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    set γ := s / r * x
    set δ := s / r * y
    have hγδ : γ ^ 2 + δ ^ 2 ≤ 2 * α * β := by
      have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy_pos.le
      have hs2 : s ^ 2 = 2 * α * β := Real.sq_sqrt (by positivity)
      have heq : γ ^ 2 + δ ^ 2 = s ^ 2 / r ^ 2 * (x ^ 2 + y ^ 2) := by
        dsimp only [γ, δ]; ring
      rw [heq, hr2, hs2]
      field_simp [hxy_pos.ne']
      exact le_rfl
    let p1 : R4 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
    let p2 : R4 →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
    let p3 : R4 →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
    let p4 : R4 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
    let L : R4 →L[ℝ] ℝ := β • p1 + α • p2 - γ • p3 - δ • p4
    have hLpos := hdiff_lin L (fun d hd => by
      simpa [L, p1, p2, p3, p4, smul_eq_mul] using dual_futureCone_pos h1 h2 hγδ hd)
    have hLval : L (b - a) = 2 * α * β - s * r := by
      have hr2 : x ^ 2 + y ^ 2 = r ^ 2 := (Real.sq_sqrt hxy_pos.le).symm
      simp only [L, p1, p2, p3, p4, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      dsimp only [α, β, x, y, γ, δ]
      have h1' : s / r * (b - a).2.2.1 * (b - a).2.2.1 + s / r * (b - a).2.2.2 * (b - a).2.2.2 =
          s / r * ((b - a).2.2.1 ^ 2 + (b - a).2.2.2 ^ 2) := by ring
      have h2' : s / r * ((b - a).2.2.1 ^ 2 + (b - a).2.2.2 ^ 2) = s * r := by
        rw [hr2]; field_simp [hr_pos.ne']
      linarith
    rw [hLval] at hLpos
    have hs2 : s ^ 2 = 2 * α * β := Real.sq_sqrt (by positivity)
    have hr_lt_s : r < s := by nlinarith
    have hr2_lt_s2 : r ^ 2 < s ^ 2 := by nlinarith
    rw [Real.sq_sqrt hxy_pos.le, hs2] at hr2_lt_s2
    linarith
  · intro hcone
    refine ⟨fun t => a + t • (b - a), ?_, by simp, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    · intro t ht
      rcases ht with ⟨ht0, ht1⟩
      rcases ha with ⟨ha1, ha2⟩
      rcases hcone with ⟨hc1, hc2, _⟩
      simp only [Prod.fst_sub, Prod.snd_sub] at hc1 hc2
      refine ⟨?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        nlinarith
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.fst_add, Prod.smul_fst,
          Prod.fst_sub, smul_eq_mul]
        nlinarith
    · intro t _
      refine ⟨b - a, ?_, hcone⟩
      simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a

lemma project_eq_iff (p q : R4) :
    project p = project q ↔
      p.1 = q.1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2 ∧ ∃ k : ℤ, q.2.1 = p.2.1 + k := by
  simp only [project, Prod.mk.injEq]
  have hquot : ((p.2.1 : Angle) = (q.2.1 : Angle)) ↔ ∃ k : ℤ, q.2.1 = p.2.1 + k := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      linarith
  rw [hquot]
  tauto

lemma pathChronological_iff (c : ℝ) (p q : R4) :
    pathChronological c (project p) (project q) ↔
      ∃ k : ℤ, futureCone (develop c (shift (k : ℝ) q) - develop c p) := by
  constructor
  · rintro ⟨p', q', hp', hq', f, hf, hf0, hf1⟩
    have hcone : futureCone (develop c q' - develop c p') :=
      (timelikeWedgePath_iff (develop_mem_positiveWedge c p')
        (develop_mem_positiveWedge c q')).mp ⟨f, hf, hf0, hf1⟩
    rw [project_eq_iff] at hp' hq'
    obtain ⟨hp1, hp3, hp4, kp, hkp⟩ := hp'
    obtain ⟨hq1, hq3, hq4, kq, hkq⟩ := hq'
    have hp'_eq : p' = shift (-(kp : ℝ)) p := by
      rcases p with ⟨a1, a2, a3, a4⟩
      rcases p' with ⟨b1, b2, b3, b4⟩
      simp only [shift, Prod.mk.injEq] at *
      exact ⟨hp1, by linarith, hp3, hp4⟩
    have hq'_eq : q' = shift (-(kq : ℝ)) q := by
      rcases q with ⟨a1, a2, a3, a4⟩
      rcases q' with ⟨b1, b2, b3, b4⟩
      simp only [shift, Prod.mk.injEq] at *
      exact ⟨hq1, by linarith, hq3, hq4⟩
    rw [hp'_eq, hq'_eq] at hcone
    refine ⟨kp - kq, ?_⟩
    have hboost := (futureCone_boost_iff (c * (kp : ℝ)) _).mpr hcone
    have hsimp : boost (c * (kp : ℝ)) (develop c (shift (-(kq : ℝ)) q) -
        develop c (shift (-(kp : ℝ)) p)) =
        develop c (shift ((kp - kq : ℤ) : ℝ) q) - develop c p := by
      rw [boost_sub, develop_shift, develop_shift, develop_shift]
      rcases q with ⟨q1, q2, q3, q4⟩
      rcases p with ⟨p1, p2, p3, p4⟩
      simp only [boost, develop, Prod.mk_sub_mk, Prod.mk.injEq, Int.cast_sub, and_true]
      refine ⟨?_, ?_⟩
      · simp only [← Real.exp_add]
        congr 1 <;> congr 1 <;> ring
      · simp only [← Real.exp_add]
        congr 1 <;> congr 1 <;> ring
    rwa [hsimp] at hboost
  · rintro ⟨k, hk⟩
    have hproj : project (shift (k : ℝ) q) = project q := by
      rw [project_eq_iff]
      refine ⟨rfl, rfl, rfl, -k, ?_⟩
      simp [shift]
    obtain ⟨f, hf, hf0, hf1⟩ := (timelikeWedgePath_iff (develop_mem_positiveWedge c p)
      (develop_mem_positiveWedge c (shift (k : ℝ) q))).mpr hk
    exact ⟨p, shift (k : ℝ) q, rfl, hproj, f, hf, hf0, hf1⟩

lemma project_surjective : Function.Surjective project := by
  rintro ⟨r, θ, x, y⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact ⟨(r, t, x, y), rfl⟩

lemma futureCone_develop_bounds {c : ℝ} (_hc : 0 < c) {p q : R4} {k : ℤ}
    (h : futureCone (develop c (shift (k : ℝ) q) - develop c p)) :
    p.1 < q.1 ∧ |c * (q.2.1 + k - p.2.1)| < q.1 - p.1 := by
  rcases h with ⟨h1, h2, _⟩
  simp only [develop, shift, Prod.fst_sub, Prod.snd_sub] at h1 h2
  have h1' : p.1 + c * p.2.1 < q.1 + c * (q.2.1 + k) := Real.exp_lt_exp.mp (by linarith)
  have h2' : p.1 - c * p.2.1 < q.1 - c * (q.2.1 + k) := Real.exp_lt_exp.mp (by linarith)
  refine ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

lemma futureCone_develop_self_shift_time {c ε : ℝ} (hε : 0 < ε) (p : R4) :
    futureCone (develop c (p.1 + ε, p.2.1, p.2.2.1, p.2.2.2) - develop c p) := by
  simp only [futureCone, develop, Prod.mk_sub_mk]
  have h1 : 0 < Real.exp (p.1 + ε + c * p.2.1) - Real.exp (p.1 + c * p.2.1) := by
    have : p.1 + c * p.2.1 < p.1 + ε + c * p.2.1 := by linarith
    linarith [Real.exp_lt_exp.mpr this]
  have h2 : 0 < Real.exp (p.1 + ε - c * p.2.1) - Real.exp (p.1 - c * p.2.1) := by
    have : p.1 - c * p.2.1 < p.1 + ε - c * p.2.1 := by linarith
    linarith [Real.exp_lt_exp.mpr this]
  refine ⟨h1, h2, ?_⟩
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  positivity

lemma future_distinguishing {c : ℝ} (hc : 0 < c) (P Q : Spacetime)
    (hPQ : ∀ R, pathChronological c P R ↔ pathChronological c Q R) : P = Q := by
  obtain ⟨p, rfl⟩ := project_surjective P
  obtain ⟨q, rfl⟩ := project_surjective Q
  have hr_le : ∀ (a b : R4), (∀ R, pathChronological c (project a) R →
      pathChronological c (project b) R) → b.1 ≤ a.1 := by
    intro a b hab
    by_contra hlt
    push Not at hlt
    let ε := (b.1 - a.1) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let rPt : R4 := (a.1 + ε, a.2.1, a.2.2.1, a.2.2.2)
    have h1 : pathChronological c (project a) (project rPt) := by
      rw [pathChronological_iff]
      refine ⟨0, ?_⟩
      simpa [shift] using futureCone_develop_self_shift_time (c := c) hε a
    have h2 : pathChronological c (project b) (project rPt) := hab _ h1
    rw [pathChronological_iff] at h2
    obtain ⟨k, hk⟩ := h2
    have ⟨hblt, _⟩ := futureCone_develop_bounds hc hk
    dsimp only [rPt, ε] at hblt
    linarith
  have hpq1 : p.1 = q.1 := le_antisymm
    (hr_le q p (fun R hR => (hPQ R).mpr hR))
    (hr_le p q (fun R hR => (hPQ R).mp hR))
  have hnear : ∀ ε > 0, ∃ k : ℤ,
      |c * (p.2.1 + k - q.2.1)| < ε ∧
      (p.2.2.1 - q.2.2.1) ^ 2 + (p.2.2.2 - q.2.2.2) ^ 2 <
        2 * (Real.exp (q.1 + ε + c * (p.2.1 + k)) - Real.exp (q.1 + c * q.2.1)) *
          (Real.exp (q.1 + ε - c * (p.2.1 + k)) - Real.exp (q.1 - c * q.2.1)) := by
    intro ε hε
    let rPt : R4 := (p.1 + ε, p.2.1, p.2.2.1, p.2.2.2)
    have h1 : pathChronological c (project p) (project rPt) := by
      rw [pathChronological_iff]
      exact ⟨0, by simpa [shift] using futureCone_develop_self_shift_time (c := c) hε p⟩
    have h2 : pathChronological c (project q) (project rPt) := (hPQ _).mp h1
    rw [pathChronological_iff] at h2
    obtain ⟨k, hk⟩ := h2
    have ⟨_, habs⟩ := futureCone_develop_bounds hc hk
    dsimp only [rPt] at habs
    rw [hpq1] at habs
    refine ⟨k, by simpa using habs, ?_⟩
    rcases hk with ⟨_, _, hq⟩
    simp only [develop, shift, rPt, hpq1, Prod.mk_sub_mk] at hq
    exact hq
  -- Show angle equality: ∃ k : ℤ, q.2.1 = p.2.1 + k
  have hangle : ∃ k : ℤ, q.2.1 = p.2.1 + k := by
    by_contra hno
    -- Distance from (q.2.1 - p.2.1) to ℤ is positive
    let k0 : ℤ := round (q.2.1 - p.2.1)
    have hd : q.2.1 - p.2.1 - k0 ≠ 0 := by
      intro h0
      exact hno ⟨k0, by linarith⟩
    set δ := |q.2.1 - p.2.1 - k0|
    have hδ : 0 < δ := abs_pos.mpr hd
    have hmin : ∀ k : ℤ, δ ≤ |p.2.1 + k - q.2.1| := by
      intro k
      have hk0 : |q.2.1 - p.2.1 - k0| ≤ 1 / 2 := abs_sub_round (q.2.1 - p.2.1)
      by_cases hk : k = k0
      · subst hk; dsimp only [δ]; rw [← abs_neg]; ring_nf; rfl
      · have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (k0 : ℝ)| := by
          have : (1 : ℤ) ≤ |k - k0| := Int.one_le_abs (sub_ne_zero.mpr hk)
          exact_mod_cast this
        have htri : |(k : ℝ) - (k0 : ℝ)| ≤ |p.2.1 + k - q.2.1| + |q.2.1 - p.2.1 - k0| := by
          have : (k : ℝ) - (k0 : ℝ) = (p.2.1 + k - q.2.1) + (q.2.1 - p.2.1 - k0) := by ring
          rw [this]
          exact abs_add_le _ _
        dsimp only [δ]
        linarith
    obtain ⟨k, hk, _⟩ := hnear (c * δ) (mul_pos hc hδ)
    rw [abs_mul, abs_of_pos hc] at hk
    have := hmin k
    nlinarith
  obtain ⟨k0, hk0⟩ := hangle
  -- Now show p.2.2.1 = q.2.2.1 and p.2.2.2 = q.2.2.2
  have hxy : (p.2.2.1 - q.2.2.1) ^ 2 + (p.2.2.2 - q.2.2.2) ^ 2 = 0 := by
    by_contra hne
    set D := (p.2.2.1 - q.2.2.1) ^ 2 + (p.2.2.2 - q.2.2.2) ^ 2
    have hD : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    -- For small ε < c / 2, the only k with |c * (p.2.1 + k - q.2.1)| < ε is k = k0
    have hbound : ∀ ε > 0, ε < c / 2 →
        D < 2 * (Real.exp (q.1 + ε + c * q.2.1) - Real.exp (q.1 + c * q.2.1)) *
          (Real.exp (q.1 + ε - c * q.2.1) - Real.exp (q.1 - c * q.2.1)) := by
      intro ε hε hεc
      obtain ⟨k, hkabs, hkq⟩ := hnear ε hε
      have hk_eq : k = k0 := by
        rw [hk0, abs_mul, abs_of_pos hc] at hkabs
        have hlt : |(k : ℝ) - (k0 : ℝ)| < 1 / 2 := by
          have : p.2.1 + k - (p.2.1 + k0) = (k : ℝ) - (k0 : ℝ) := by ring
          rw [this] at hkabs
          nlinarith
        by_contra hkne
        have : (1 : ℝ) ≤ |(k : ℝ) - (k0 : ℝ)| := by
          have : (1 : ℤ) ≤ |k - k0| := Int.one_le_abs (sub_ne_zero.mpr hkne)
          exact_mod_cast this
        linarith
      rw [hk_eq, ← hk0] at hkq
      exact hkq
    have hlim : Tendsto (fun ε : ℝ =>
        2 * (Real.exp (q.1 + ε + c * q.2.1) - Real.exp (q.1 + c * q.2.1)) *
          (Real.exp (q.1 + ε - c * q.2.1) - Real.exp (q.1 - c * q.2.1)))
        (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ =>
          2 * (Real.exp (q.1 + ε + c * q.2.1) - Real.exp (q.1 + c * q.2.1)) *
            (Real.exp (q.1 + ε - c * q.2.1) - Real.exp (q.1 - c * q.2.1))) := by
        fun_prop
      simpa using hcont.tendsto 0
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ),
        2 * (Real.exp (q.1 + ε + c * q.2.1) - Real.exp (q.1 + c * q.2.1)) *
          (Real.exp (q.1 + ε - c * q.2.1) - Real.exp (q.1 - c * q.2.1)) < D :=
      hlim.eventually (gt_mem_nhds hD)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδval⟩ := hev
    set ε := min (δ / 2) (c / 4)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have h1 := hbound ε hε (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have h2 := hδval (y := ε) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    linarith
  rw [project_eq_iff]
  exact ⟨hpq1, by nlinarith [sq_nonneg (p.2.2.1 - q.2.2.1), sq_nonneg (p.2.2.2 - q.2.2.2)],
    by nlinarith [sq_nonneg (p.2.2.1 - q.2.2.1), sq_nonneg (p.2.2.2 - q.2.2.2)], k0, hk0⟩

lemma past_distinguishing {c : ℝ} (hc : 0 < c) (P Q : Spacetime)
    (hPQ : ∀ R, pathChronological c R P ↔ pathChronological c R Q) : P = Q := by
  obtain ⟨p, rfl⟩ := project_surjective P
  obtain ⟨q, rfl⟩ := project_surjective Q
  have hr_ge : ∀ (a b : R4), (∀ R, pathChronological c R (project a) →
      pathChronological c R (project b)) → a.1 ≤ b.1 := by
    intro a b hab
    by_contra hlt
    push Not at hlt
    let ε := (a.1 - b.1) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let rPt : R4 := (a.1 - ε, a.2.1, a.2.2.1, a.2.2.2)
    have h1 : pathChronological c (project rPt) (project a) := by
      rw [pathChronological_iff]
      refine ⟨0, ?_⟩
      have ha_eq : shift ((0 : ℤ) : ℝ) a = (rPt.1 + ε, rPt.2.1, rPt.2.2.1, rPt.2.2.2) := by
        rcases a with ⟨a1, a2, a3, a4⟩
        simp [shift, rPt]
      rw [ha_eq]
      exact futureCone_develop_self_shift_time (c := c) hε rPt
    have h2 : pathChronological c (project rPt) (project b) := hab _ h1
    rw [pathChronological_iff] at h2
    obtain ⟨k, hk⟩ := h2
    have ⟨hblt, _⟩ := futureCone_develop_bounds hc hk
    dsimp only [rPt, ε] at hblt
    linarith
  have hpq1 : p.1 = q.1 := le_antisymm
    (hr_ge p q (fun R hR => (hPQ R).mp hR))
    (hr_ge q p (fun R hR => (hPQ R).mpr hR))
  have hnear : ∀ ε > 0, ∃ k : ℤ,
      |c * (q.2.1 + k - p.2.1)| < ε ∧
      (q.2.2.1 - p.2.2.1) ^ 2 + (q.2.2.2 - p.2.2.2) ^ 2 <
        2 * (Real.exp (q.1 + c * (q.2.1 + k)) - Real.exp (q.1 - ε + c * p.2.1)) *
          (Real.exp (q.1 - c * (q.2.1 + k)) - Real.exp (q.1 - ε - c * p.2.1)) := by
    intro ε hε
    let rPt : R4 := (p.1 - ε, p.2.1, p.2.2.1, p.2.2.2)
    have h1 : pathChronological c (project rPt) (project p) := by
      rw [pathChronological_iff]
      refine ⟨0, ?_⟩
      have hp_eq : shift ((0 : ℤ) : ℝ) p = (rPt.1 + ε, rPt.2.1, rPt.2.2.1, rPt.2.2.2) := by
        rcases p with ⟨p1, p2, p3, p4⟩
        simp [shift, rPt]
      rw [hp_eq]
      exact futureCone_develop_self_shift_time (c := c) hε rPt
    have h2 : pathChronological c (project rPt) (project q) := (hPQ _).mp h1
    rw [pathChronological_iff] at h2
    obtain ⟨k, hk⟩ := h2
    have ⟨_, habs⟩ := futureCone_develop_bounds hc hk
    dsimp only [rPt] at habs
    rw [hpq1] at habs
    refine ⟨k, by simpa using habs, ?_⟩
    rcases hk with ⟨_, _, hq⟩
    simp only [develop, shift, rPt, hpq1, Prod.mk_sub_mk] at hq
    exact hq
  have hangle : ∃ k : ℤ, q.2.1 = p.2.1 + k := by
    by_contra hno
    let k0 : ℤ := round (p.2.1 - q.2.1)
    have hd : p.2.1 - q.2.1 - k0 ≠ 0 := by
      intro h0
      exact hno ⟨-k0, by push_cast; linarith⟩
    set δ := |p.2.1 - q.2.1 - k0|
    have hδ : 0 < δ := abs_pos.mpr hd
    have hmin : ∀ k : ℤ, δ ≤ |q.2.1 + k - p.2.1| := by
      intro k
      have hk0 : |p.2.1 - q.2.1 - k0| ≤ 1 / 2 := abs_sub_round (p.2.1 - q.2.1)
      by_cases hk : k = k0
      · subst hk; dsimp only [δ]; rw [← abs_neg]; ring_nf; rfl
      · have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (k0 : ℝ)| := by
          have : (1 : ℤ) ≤ |k - k0| := Int.one_le_abs (sub_ne_zero.mpr hk)
          exact_mod_cast this
        have htri : |(k : ℝ) - (k0 : ℝ)| ≤ |q.2.1 + k - p.2.1| + |p.2.1 - q.2.1 - k0| := by
          have : (k : ℝ) - (k0 : ℝ) = (q.2.1 + k - p.2.1) + (p.2.1 - q.2.1 - k0) := by ring
          rw [this]
          exact abs_add_le _ _
        dsimp only [δ]
        linarith
    obtain ⟨k, hk, _⟩ := hnear (c * δ) (mul_pos hc hδ)
    rw [abs_mul, abs_of_pos hc] at hk
    have := hmin k
    nlinarith
  obtain ⟨k0, hk0⟩ := hangle
  have hxy : (q.2.2.1 - p.2.2.1) ^ 2 + (q.2.2.2 - p.2.2.2) ^ 2 = 0 := by
    by_contra hne
    set D := (q.2.2.1 - p.2.2.1) ^ 2 + (q.2.2.2 - p.2.2.2) ^ 2
    have hD : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have hbound : ∀ ε > 0, ε < c / 2 →
        D < 2 * (Real.exp (q.1 + c * p.2.1) - Real.exp (q.1 - ε + c * p.2.1)) *
          (Real.exp (q.1 - c * p.2.1) - Real.exp (q.1 - ε - c * p.2.1)) := by
      intro ε hε hεc
      obtain ⟨k, hkabs, hkq⟩ := hnear ε hε
      have hk_eq : k = -k0 := by
        rw [hk0, abs_mul, abs_of_pos hc] at hkabs
        have hlt : |(k : ℝ) - ((-k0 : ℤ) : ℝ)| < 1 / 2 := by
          have : p.2.1 + k0 + k - p.2.1 = (k : ℝ) - ((-k0 : ℤ) : ℝ) := by push_cast; ring
          rw [this] at hkabs
          nlinarith
        by_contra hkne
        have : (1 : ℝ) ≤ |(k : ℝ) - ((-k0 : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |k - (-k0)| := Int.one_le_abs (sub_ne_zero.mpr hkne)
          exact_mod_cast this
        linarith
      rw [hk_eq, hk0] at hkq
      have hsimp : p.2.1 + (k0 : ℝ) + ((-k0 : ℤ) : ℝ) = p.2.1 := by push_cast; ring
      rwa [hsimp] at hkq
    have hlim : Tendsto (fun ε : ℝ =>
        2 * (Real.exp (q.1 + c * p.2.1) - Real.exp (q.1 - ε + c * p.2.1)) *
          (Real.exp (q.1 - c * p.2.1) - Real.exp (q.1 - ε - c * p.2.1)))
        (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun ε : ℝ =>
          2 * (Real.exp (q.1 + c * p.2.1) - Real.exp (q.1 - ε + c * p.2.1)) *
            (Real.exp (q.1 - c * p.2.1) - Real.exp (q.1 - ε - c * p.2.1))) := by
        fun_prop
      simpa using hcont.tendsto 0
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ),
        2 * (Real.exp (q.1 + c * p.2.1) - Real.exp (q.1 - ε + c * p.2.1)) *
          (Real.exp (q.1 - c * p.2.1) - Real.exp (q.1 - ε - c * p.2.1)) < D :=
      hlim.eventually (gt_mem_nhds hD)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδval⟩ := hev
    set ε := min (δ / 2) (c / 4)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have h1 := hbound ε hε (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have h2 := hδval (y := ε) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    linarith
  rw [project_eq_iff]
  exact ⟨hpq1, by nlinarith [sq_nonneg (q.2.2.1 - p.2.2.1), sq_nonneg (q.2.2.2 - p.2.2.2)],
    by nlinarith [sq_nonneg (q.2.2.1 - p.2.2.1), sq_nonneg (q.2.2.2 - p.2.2.2)], k0, hk0⟩

/-! Part 5: Obstruction to AnalyticWickGluing (Conjunct 9) -/

noncomputable def conjC4 : C4 →L[ℝ] C4 :=
  let c1 : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  c1.prodMap (c1.prodMap (c1.prodMap c1))

lemma conjC4_apply (z : C4) : conjC4 z = star z := by
  rcases z with ⟨z1, z2, z3, z4⟩
  simp [conjC4, Prod.star_def]

lemma conjC4_eq : (conjC4 : C4 → C4) = star := funext conjC4_apply

noncomputable def complexifyCLM : R4 →L[ℝ] C4 :=
  let c1 : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  c1.prodMap (c1.prodMap (c1.prodMap c1))

lemma complexifyCLM_apply (x : R4) : complexifyCLM x = complexify x := by
  rcases x with ⟨x1, x2, x3, x4⟩
  simp [complexifyCLM, complexify]

lemma complexifyCLM_eq : (complexifyCLM : R4 → C4) = complexify := funext complexifyCLM_apply

lemma complexify_zero : complexify (0 : R4) = 0 := by
  simp [complexify]

def reC4 (z : C4) : R4 := (z.1.re, z.2.1.re, z.2.2.1.re, z.2.2.2.re)
def imC4 (z : C4) : R4 := (z.1.im, z.2.1.im, z.2.2.1.im, z.2.2.2.im)

lemma complexify_decomp (z : C4) :
    z = complexify (reC4 z) + Complex.I • complexify (imC4 z) := by
  rcases z with ⟨z1, z2, z3, z4⟩
  simp only [complexify, reC4, imC4, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨(Complex.re_add_im z1).symm.trans (by ring),
    (Complex.re_add_im z2).symm.trans (by ring),
    (Complex.re_add_im z3).symm.trans (by ring),
    (Complex.re_add_im z4).symm.trans (by ring)⟩

lemma star_eq_self_iff_exists_complexify (z : C4) :
    star z = z ↔ ∃ x : R4, complexify x = z := by
  constructor
  · intro h
    refine ⟨reC4 z, ?_⟩
    rcases z with ⟨z1, z2, z3, z4⟩
    simp only [Prod.star_def, Prod.mk.injEq] at h
    simp only [complexify, reC4, Prod.mk.injEq]
    exact ⟨Complex.conj_eq_iff_re.mp h.1, Complex.conj_eq_iff_re.mp h.2.1,
      Complex.conj_eq_iff_re.mp h.2.2.1, Complex.conj_eq_iff_re.mp h.2.2.2⟩
  · rintro ⟨x, rfl⟩
    exact star_complexify x

lemma minkowski_symm (x y : C4) : minkowski x y = minkowski y x := by
  simp only [minkowski]; ring

lemma minkowski_star (x y : C4) : star (minkowski x y) = minkowski (star x) (star y) := by
  rcases x with ⟨x1, x2, x3, x4⟩
  rcases y with ⟨y1, y2, y3, y4⟩
  simp [minkowski, Prod.star_def]

lemma minkowski_add_left (x1 x2 y : C4) :
    minkowski (x1 + x2) y = minkowski x1 y + minkowski x2 y := by
  simp only [minkowski, Prod.fst_add, Prod.snd_add]; ring

lemma minkowski_add_right (x y1 y2 : C4) :
    minkowski x (y1 + y2) = minkowski x y1 + minkowski x y2 := by
  simp only [minkowski, Prod.fst_add, Prod.snd_add]; ring

lemma minkowski_smul_left (a : ℂ) (x y : C4) :
    minkowski (a • x) y = a * minkowski x y := by
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma minkowski_smul_right (a : ℂ) (x y : C4) :
    minkowski x (a • y) = a * minkowski x y := by
  simp only [minkowski, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma minkowski_nondeg {x : C4} (h : ∀ y : C4, minkowski x y = 0) : x = 0 := by
  rcases x with ⟨x1, x2, x3, x4⟩
  have h1 := h (0, 1, 0, 0)
  have h2 := h (1, 0, 0, 0)
  have h3 := h (0, 0, 1, 0)
  have h4 := h (0, 0, 0, 1)
  simp only [minkowski, mul_zero, mul_one, sub_zero, zero_sub, add_zero,
    zero_add, neg_eq_zero] at h1 h2 h3 h4
  simp [h1, h2, h3, h4]

lemma differentiableAt_conj_comp_conj {ψ : C4 → ℂ} {z : C4}
    (hψ : DifferentiableAt ℂ ψ (star z)) :
    DifferentiableAt ℂ (fun w => star (ψ (star w))) z := by
  obtain ⟨L, hL⟩ := hψ
  let Lc : C4 →L[ℂ] ℂ :=
    { toFun := fun v => star (L (star v))
      map_add' := fun u v => by simp [star_add, map_add]
      map_smul' := fun c v => by simp [star_smul, map_smul, smul_eq_mul]
      cont := Complex.conjCLE.continuous.comp (L.continuous.comp conjC4.continuous) }
  refine ⟨Lc, ?_⟩
  rw [hasFDerivAt_iff_isLittleO] at hL ⊢
  have hcomp : (fun x : C4 => ψ (star x) - ψ (star z) - L (star x - star z)) =o[𝓝 z]
      (fun x : C4 => star x - star z) := by
    have ht : Tendsto (fun x : C4 => star x) (𝓝 z) (𝓝 (star z)) := by
      have h1 := conjC4.continuous.tendsto z
      rwa [conjC4_eq] at h1
    exact hL.comp_tendsto ht
  refine Asymptotics.IsLittleO.of_norm_left ?_
  have hnorm_eq : (fun x : C4 => ‖star (ψ (star x)) - star (ψ (star z)) - Lc (x - z)‖) =
      (fun x : C4 => ‖ψ (star x) - ψ (star z) - L (star x - star z)‖) := by
    ext x
    have : star (ψ (star x)) - star (ψ (star z)) - Lc (x - z) =
        star (ψ (star x) - ψ (star z) - L (star x - star z)) := by
      simp [Lc, star_sub]
    rw [this, norm_star]
  rw [hnorm_eq]
  refine hcomp.norm_left.trans_isBigO ?_
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
  have : star x - star z = star (x - z) := (star_sub x z).symm
  rw [this, norm_star_C4, one_mul]

lemma identity_C1 {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    (hreal : ∀ x : ℝ, |x| < r → g x = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, g z = 0 := by
  have han : AnalyticOnNhd ℂ g (Metric.ball 0 r) := hg.analyticOnNhd Metric.isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, h0V, hVU⟩ := hU
    rw [Metric.isOpen_iff] at hVopen
    obtain ⟨δ, hδ, hball⟩ := hVopen 0 h0V
    set t : ℝ := min (r / 2) (δ / 2)
    have ht : 0 < t := lt_min (by linarith) (by linarith)
    refine ⟨(t : ℂ), hVU ⟨hball ?_, Complex.ofReal_ne_zero.mpr ht.ne'⟩, hreal t ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · rw [abs_of_pos ht]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact fun z hz => han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hfreq hz

lemma mem_ball_C4_iff {r : ℝ} (_hr : 0 < r) (z : C4) :
    z ∈ Metric.ball (0 : C4) r ↔
      ‖z.1‖ < r ∧ ‖z.2.1‖ < r ∧ ‖z.2.2.1‖ < r ∧ ‖z.2.2.2‖ < r := by
  simp [Metric.mem_ball, dist_zero_right, Prod.norm_def]

lemma identity_C4_of_real_eq_zero {h : C4 → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 r))
    (hreal : ∀ x : R4, complexify x ∈ Metric.ball 0 r → h (complexify x) = 0) :
    ∀ z ∈ Metric.ball (0 : C4) r, h z = 0 := by
  have hstep1 : ∀ z1 ∈ Metric.ball (0 : ℂ) r, ∀ x2 x3 x4 : ℝ,
      |x2| < r → |x3| < r → |x4| < r → h (z1, x2, x3, x4) = 0 := by
    intro z1 hz1 x2 x3 x4 hx2 hx3 hx4
    refine identity_C1 (g := fun w => h (w, (x2 : ℂ), (x3 : ℂ), (x4 : ℂ))) hr ?_
      (fun x1 hx1 => ?_) z1 hz1
    · intro w hw
      have hmem : (w, (x2 : ℂ), (x3 : ℂ), (x4 : ℂ)) ∈ Metric.ball (0 : C4) r := by
        rw [mem_ball_C4_iff hr]
        simp only [Metric.mem_ball, dist_zero_right] at hw
        exact ⟨hw, by simpa using hx2, by simpa using hx3, by simpa using hx4⟩
      have hd : DifferentiableAt ℂ h (w, (x2 : ℂ), (x3 : ℂ), (x4 : ℂ)) :=
        (hh _ hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
      have harg : DifferentiableAt ℂ (fun u : ℂ => (u, (x2 : ℂ), (x3 : ℂ), (x4 : ℂ))) w :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      exact (hd.comp w harg).differentiableWithinAt
    · exact hreal (x1, x2, x3, x4) (by
        rw [mem_ball_C4_iff hr]
        exact ⟨by simpa [complexify] using hx1, by simpa [complexify] using hx2,
          by simpa [complexify] using hx3, by simpa [complexify] using hx4⟩)
  have hstep2 : ∀ z1 ∈ Metric.ball (0 : ℂ) r, ∀ z2 ∈ Metric.ball (0 : ℂ) r,
      ∀ x3 x4 : ℝ, |x3| < r → |x4| < r → h (z1, z2, x3, x4) = 0 := by
    intro z1 hz1 z2 hz2 x3 x4 hx3 hx4
    refine identity_C1 (g := fun w => h (z1, w, (x3 : ℂ), (x4 : ℂ))) hr ?_
      (fun x2 hx2 => hstep1 z1 hz1 x2 x3 x4 hx2 hx3 hx4) z2 hz2
    intro w hw
    have hmem : (z1, w, (x3 : ℂ), (x4 : ℂ)) ∈ Metric.ball (0 : C4) r := by
      rw [mem_ball_C4_iff hr]
      simp only [Metric.mem_ball, dist_zero_right] at hz1 hw
      exact ⟨hz1, hw, by simpa using hx3, by simpa using hx4⟩
    have hd : DifferentiableAt ℂ h (z1, w, (x3 : ℂ), (x4 : ℂ)) :=
      (hh _ hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
    have harg : DifferentiableAt ℂ (fun u : ℂ => (z1, u, (x3 : ℂ), (x4 : ℂ))) w :=
      (differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _))
    exact (hd.comp w harg).differentiableWithinAt
  have hstep3 : ∀ z1 ∈ Metric.ball (0 : ℂ) r, ∀ z2 ∈ Metric.ball (0 : ℂ) r,
      ∀ z3 ∈ Metric.ball (0 : ℂ) r, ∀ x4 : ℝ, |x4| < r → h (z1, z2, z3, x4) = 0 := by
    intro z1 hz1 z2 hz2 z3 hz3 x4 hx4
    refine identity_C1 (g := fun w => h (z1, z2, w, (x4 : ℂ))) hr ?_
      (fun x3 hx3 => hstep2 z1 hz1 z2 hz2 x3 x4 hx3 hx4) z3 hz3
    intro w hw
    have hmem : (z1, z2, w, (x4 : ℂ)) ∈ Metric.ball (0 : C4) r := by
      rw [mem_ball_C4_iff hr]
      simp only [Metric.mem_ball, dist_zero_right] at hz1 hz2 hw
      exact ⟨hz1, hz2, hw, by simpa using hx4⟩
    have hd : DifferentiableAt ℂ h (z1, z2, w, (x4 : ℂ)) :=
      (hh _ hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
    have harg : DifferentiableAt ℂ (fun u : ℂ => (z1, z2, u, (x4 : ℂ))) w :=
      (differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
    exact (hd.comp w harg).differentiableWithinAt
  intro z hz
  rw [mem_ball_C4_iff hr] at hz
  rcases hz with ⟨hz1, hz2, hz3, hz4⟩
  refine identity_C1 (g := fun w => h (z.1, z.2.1, z.2.2.1, w)) hr ?_
    (fun x4 hx4 => hstep3 z.1 (by simpa using hz1) z.2.1 (by simpa using hz2)
      z.2.2.1 (by simpa using hz3) x4 hx4) z.2.2.2 (by simpa using hz4)
  intro w hw
  have hmem : (z.1, z.2.1, z.2.2.1, w) ∈ Metric.ball (0 : C4) r := by
    rw [mem_ball_C4_iff hr]
    simp only [Metric.mem_ball, dist_zero_right] at hw
    exact ⟨hz1, hz2, hz3, hw⟩
  have hd : DifferentiableAt ℂ h (z.1, z.2.1, z.2.2.1, w) :=
    (hh _ hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
  have harg : DifferentiableAt ℂ (fun u : ℂ => (z.1, z.2.1, z.2.2.1, u)) w :=
    (differentiableAt_const _).prodMk
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  exact (hd.comp w harg).differentiableWithinAt

lemma minkowski_fderiv_conj (S : CoordinateSlice (0 : C4)) {z : C4}
    (hz : z ∈ Metric.ball (0 : C4) S.radius) (a b : C4) :
    minkowski (fderiv ℂ S.F z a) (fderiv ℂ S.F z b) =
      minkowski (star (fderiv ℂ S.F (star z) (star a))) (star (fderiv ℂ S.F (star z) (star b))) := by
  have hreal_uv : ∀ u v : R4, ∀ w ∈ Metric.ball (0 : C4) S.radius,
      minkowski (fderiv ℂ S.F w (complexify u)) (fderiv ℂ S.F w (complexify v)) =
        star (minkowski (fderiv ℂ S.F (star w) (complexify u))
          (fderiv ℂ S.F (star w) (complexify v))) := by
    intro u v w hw
    let ψ : C4 → ℂ := fun y =>
      minkowski (fderiv ℂ S.F y (complexify u)) (fderiv ℂ S.F y (complexify v))
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 S.radius) := by
      have hdf : ContDiffOn ℂ 1 (fderiv ℂ S.F) (Metric.ball 0 S.radius) :=
        S.smoothF.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
      have hdf' : DifferentiableOn ℂ (fderiv ℂ S.F) (Metric.ball 0 S.radius) :=
        hdf.differentiableOn (by norm_num)
      have hfu : DifferentiableOn ℂ (fun y => fderiv ℂ S.F y (complexify u))
          (Metric.ball 0 S.radius) :=
        (ContinuousLinearMap.apply ℂ C4 (complexify u)).differentiable.comp_differentiableOn hdf'
      have hfv : DifferentiableOn ℂ (fun y => fderiv ℂ S.F y (complexify v))
          (Metric.ball 0 S.radius) :=
        (ContinuousLinearMap.apply ℂ C4 (complexify v)).differentiable.comp_differentiableOn hdf'
      have hu1 : DifferentiableOn ℂ (fun y => (fderiv ℂ S.F y (complexify u)).1)
          (Metric.ball 0 S.radius) := hfu.fst
      have hu2 : DifferentiableOn ℂ (fun y => (fderiv ℂ S.F y (complexify u)).2.1)
          (Metric.ball 0 S.radius) := hfu.snd.fst
      have hu3 : DifferentiableOn ℂ (fun y => (fderiv ℂ S.F y (complexify u)).2.2.1)
          (Metric.ball 0 S.radius) := hfu.snd.snd.fst
      have hu4 : DifferentiableOn ℂ (fun y => (fderiv ℂ S.F y (complexify u)).2.2.2)
          (Metric.ball 0 S.radius) := hfu.snd.snd.snd
      have hv1 : DifferentiableOn ℂ (fun y => (fderiv ℂ S.F y (complexify v)).1)
          (Metric.ball 0 S.radius) := hfv.fst
      have hv2 : DifferentiableOn ℂ (fun y => (fderiv ℂ S.F y (complexify v)).2.1)
          (Metric.ball 0 S.radius) := hfv.snd.fst
      have hv3 : DifferentiableOn ℂ (fun y => (fderiv ℂ S.F y (complexify v)).2.2.1)
          (Metric.ball 0 S.radius) := hfv.snd.snd.fst
      have hv4 : DifferentiableOn ℂ (fun y => (fderiv ℂ S.F y (complexify v)).2.2.2)
          (Metric.ball 0 S.radius) := hfv.snd.snd.snd
      exact (((hu1.neg.mul hv2).sub (hu2.mul hv1)).add (hu3.mul hv3)).add (hu4.mul hv4)
    have hψ_conj : DifferentiableOn ℂ (fun y => star (ψ (star y))) (Metric.ball 0 S.radius) := by
      intro y hy
      have hsy : star y ∈ Metric.ball (0 : C4) S.radius := by
        simpa [Metric.mem_ball, dist_zero_right, norm_star_C4] using hy
      exact (differentiableAt_conj_comp_conj
        ((hψ_diff _ hsy).differentiableAt (Metric.isOpen_ball.mem_nhds hsy))).differentiableWithinAt
    have hzero := identity_C4_of_real_eq_zero S.radius_pos (hψ_diff.sub hψ_conj) (fun x hx => by
      simp only [Pi.sub_apply, ψ, star_complexify]
      have him : (minkowski (fderiv ℂ S.F (complexify x) (complexify u))
          (fderiv ℂ S.F (complexify x) (complexify v))).im = 0 := S.real_metric x hx u v
      have hconj : star (minkowski (fderiv ℂ S.F (complexify x) (complexify u))
          (fderiv ℂ S.F (complexify x) (complexify v))) =
          minkowski (fderiv ℂ S.F (complexify x) (complexify u))
            (fderiv ℂ S.F (complexify x) (complexify v)) :=
        Complex.conj_eq_iff_im.mpr him
      rw [hconj, sub_self]) w hw
    exact sub_eq_zero.mp hzero
  -- Extend by C-bilinearity from real vectors to all a, b : C4
  have hreal_ab : ∀ u v : R4,
      minkowski (fderiv ℂ S.F z (complexify u)) (fderiv ℂ S.F z (complexify v)) =
        minkowski (star (fderiv ℂ S.F (star z) (star (complexify u))))
          (star (fderiv ℂ S.F (star z) (star (complexify v)))) := by
    intro u v
    rw [star_complexify, star_complexify, ← minkowski_star]
    exact hreal_uv u v z hz
  have hstar_smul_I : ∀ x : C4, star (fderiv ℂ S.F (star z) (star (Complex.I • x))) =
      Complex.I • star (fderiv ℂ S.F (star z) (star x)) := by
    intro x
    have h1 : star (Complex.I • x) = (-Complex.I) • star x := by
      simp [star_smul]
    rw [h1, map_smul, star_smul]
    simp
  rw [complexify_decomp a, complexify_decomp b]
  simp only [map_add, map_smul, star_add, hstar_smul_I, minkowski_add_left, minkowski_add_right,
    minkowski_smul_left, minkowski_smul_right, hreal_ab]

lemma hasFDerivAt_minkowski_comp {U V : C4 → C4} {U' V' : C4 →L[ℝ] C4} {w : C4}
    (hU : HasFDerivAt U U' w) (hV : HasFDerivAt V V' w) :
    ∃ L : C4 →L[ℝ] ℂ, HasFDerivAt (fun y => minkowski (U y) (V y)) L w ∧
      ∀ h : C4, L h = minkowski (U' h) (V w) + minkowski (U w) (V' h) := by
  let p1 : C4 →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℂ)
  let p2 : C4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ))
  let p3 : C4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ)))
  let p4 : C4 →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ)))
  have hu1 : HasFDerivAt (fun y => (U y).1) (p1.comp U') w := p1.hasFDerivAt.comp w hU
  have hu2 : HasFDerivAt (fun y => (U y).2.1) (p2.comp U') w := p2.hasFDerivAt.comp w hU
  have hu3 : HasFDerivAt (fun y => (U y).2.2.1) (p3.comp U') w := p3.hasFDerivAt.comp w hU
  have hu4 : HasFDerivAt (fun y => (U y).2.2.2) (p4.comp U') w := p4.hasFDerivAt.comp w hU
  have hv1 : HasFDerivAt (fun y => (V y).1) (p1.comp V') w := p1.hasFDerivAt.comp w hV
  have hv2 : HasFDerivAt (fun y => (V y).2.1) (p2.comp V') w := p2.hasFDerivAt.comp w hV
  have hv3 : HasFDerivAt (fun y => (V y).2.2.1) (p3.comp V') w := p3.hasFDerivAt.comp w hV
  have hv4 : HasFDerivAt (fun y => (V y).2.2.2) (p4.comp V') w := p4.hasFDerivAt.comp w hV
  have hterm := (((hu1.neg.mul hv2).sub (hu2.mul hv1)).add (hu3.mul hv3)).add (hu4.mul hv4)
  refine ⟨_, hterm, fun h => ?_⟩
  simp [minkowski, p1, p2, p3, p4]
  ring

lemma localReflection_linear_near_zero (S : CoordinateSlice (0 : C4)) :
    ∃ ε > 0, ∀ w ∈ Metric.ball (0 : C4) ε,
      localReflection S.F S.G w = fderiv ℝ (localReflection S.F S.G) 0 w := by
  let σ := localReflection S.F S.G
  -- Find a ball around 0 inside S.region where G(star w) is in ball 0 S.radius
  have hG0 : S.G (star (0 : C4)) = 0 := by simp [S.G_center]
  have hGcont : ContinuousAt (fun w => S.G (star w)) 0 := by
    have h1 : ContDiffAt ℂ 2 S.G (star (0 : C4)) := S.smoothG 0 S.center_mem
    have h2 : ContinuousAt (fun w : C4 => star w) 0 := by
      have h := conjC4.continuous.continuousAt (x := (0 : C4))
      rwa [conjC4_eq] at h
    exact h1.continuousAt.comp h2
  have hball_mem : ∀ᶠ w in 𝓝 (0 : C4),
      w ∈ S.region ∧ S.G (star w) ∈ Metric.ball (0 : C4) S.radius := by
    refine Filter.Eventually.and (S.isOpen_region.mem_nhds S.center_mem) ?_
    exact hGcont.eventually (Metric.isOpen_ball.mem_nhds (by simp [S.G_center, S.radius_pos]))
  rw [Metric.eventually_nhds_iff] at hball_mem
  obtain ⟨ε, hε, hε_prop⟩ := hball_mem
  have hσ_smooth : ∀ w ∈ Metric.ball (0 : C4) ε, ContDiffAt ℝ 2 σ w := by
    intro w hw
    obtain ⟨hw_reg, hw_Gball⟩ := hε_prop hw
    have hstar_Gball : star (S.G (star w)) ∈ Metric.ball (0 : C4) S.radius := by
      simpa [Metric.mem_ball, dist_zero_right, norm_star_C4] using hw_Gball
    have hF : ContDiffAt ℝ 2 S.F (star (S.G (star w))) :=
      ((S.smoothF _ hstar_Gball).contDiffAt (Metric.isOpen_ball.mem_nhds hstar_Gball)).restrict_scalars ℝ
    have hG : ContDiffAt ℝ 2 S.G (star w) := (S.smoothG w hw_reg).restrict_scalars ℝ
    have hstar1 : ContDiffAt ℝ 2 (fun y : C4 => star y) (S.G (star w)) := by
      have h : ContDiffAt ℝ 2 conjC4 (S.G (star w)) := conjC4.contDiff.contDiffAt
      rwa [conjC4_eq] at h
    have hstar2 : ContDiffAt ℝ 2 (fun y : C4 => star y) w := by
      have h : ContDiffAt ℝ 2 conjC4 w := conjC4.contDiff.contDiffAt
      rwa [conjC4_eq] at h
    exact hF.comp w (hstar1.comp w (hG.comp w hstar2))
  have hσ_fderiv : ∀ w ∈ Metric.ball (0 : C4) ε, ∀ a : C4,
      fderiv ℝ σ w a =
        fderiv ℂ S.F (star (S.G (star w))) (star (fderiv ℂ S.G (star w) (star a))) := by
    intro w hw a
    obtain ⟨hw_reg, hw_Gball⟩ := hε_prop hw
    have hstar_Gball : star (S.G (star w)) ∈ Metric.ball (0 : C4) S.radius := by
      simpa [Metric.mem_ball, dist_zero_right, norm_star_C4] using hw_Gball
    have hF : HasFDerivAt S.F ((fderiv ℂ S.F (star (S.G (star w)))).restrictScalars ℝ)
        (star (S.G (star w))) :=
      (((S.smoothF _ hstar_Gball).contDiffAt
        (Metric.isOpen_ball.mem_nhds hstar_Gball)).differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ
    have hG : HasFDerivAt S.G ((fderiv ℂ S.G (star w)).restrictScalars ℝ) (star w) :=
      ((S.smoothG w hw_reg).differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ
    have hstar1 : HasFDerivAt (fun y : C4 => star y) conjC4 (S.G (star w)) := by
      have h := conjC4.hasFDerivAt (x := S.G (star w))
      rwa [conjC4_eq] at h
    have hstar2 : HasFDerivAt (fun y : C4 => star y) conjC4 w := by
      have h := conjC4.hasFDerivAt (x := w)
      rwa [conjC4_eq] at h
    have hcomp := hF.comp w (hstar1.comp w (hG.comp w hstar2))
    dsimp only [σ, localReflection]
    rw [hcomp.fderiv]
    simp [conjC4_apply]
  have hσ_iso : ∀ w ∈ Metric.ball (0 : C4) ε, ∀ a b : C4,
      minkowski (fderiv ℝ σ w a) (fderiv ℝ σ w b) = minkowski a b := by
    intro w hw a b
    obtain ⟨hw_reg, hw_Gball⟩ := hε_prop hw
    have hstar_Gball : star (S.G (star w)) ∈ Metric.ball (0 : C4) S.radius := by
      simpa [Metric.mem_ball, dist_zero_right, norm_star_C4] using hw_Gball
    rw [hσ_fderiv w hw a, hσ_fderiv w hw b, minkowski_fderiv_conj S hstar_Gball]
    simp only [star_star]
    -- Show fderiv ℂ S.F (S.G (star w)) (fderiv ℂ S.G (star w) (star a)) = star a
    have hFG : ∀ v : C4, fderiv ℂ S.F (S.G (star w)) (fderiv ℂ S.G (star w) v) = v := by
      intro v
      have hF' : HasFDerivAt S.F (fderiv ℂ S.F (S.G (star w))) (S.G (star w)) :=
        (((S.smoothF _ hw_Gball).contDiffAt
          (Metric.isOpen_ball.mem_nhds hw_Gball)).differentiableAt (by norm_num)).hasFDerivAt
      have hG' : HasFDerivAt S.G (fderiv ℂ S.G (star w)) (star w) :=
        ((S.smoothG w hw_reg).differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := (hF'.comp (star w) hG').congr_of_eventuallyEq (S.rightInv w hw_reg).symm
      have hid := hcomp.unique (hasFDerivAt_id (star w))
      exact DFunLike.congr_fun hid v
    rw [hFG (star a), hFG (star b), star_star, star_star]
  -- Now prove fderiv ℝ (fderiv ℝ σ) w = 0 for all w ∈ ball 0 ε
  have h2zero : ∀ w ∈ Metric.ball (0 : C4) ε, fderiv ℝ (fderiv ℝ σ) w = 0 := by
    intro w hw
    have hsm : ContDiffAt ℝ 2 σ w := hσ_smooth w hw
    have hd1 : DifferentiableAt ℝ (fderiv ℝ σ) w :=
      (hsm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsymm : ∀ h a : C4, fderiv ℝ (fderiv ℝ σ) w h a = fderiv ℝ (fderiv ℝ σ) w a h :=
      hsm.isSymmSndFDerivAt (by simp)
    have hTskew : ∀ h a b : C4,
        minkowski (fderiv ℝ (fderiv ℝ σ) w h a) (fderiv ℝ σ w b) +
          minkowski (fderiv ℝ σ w a) (fderiv ℝ (fderiv ℝ σ) w h b) = 0 := by
      intro h a b
      have hUa : HasFDerivAt (fun y => fderiv ℝ σ y a)
          ((ContinuousLinearMap.apply ℝ C4 a).comp (fderiv ℝ (fderiv ℝ σ) w)) w :=
        (ContinuousLinearMap.apply ℝ C4 a).hasFDerivAt.comp w hd1.hasFDerivAt
      have hUb : HasFDerivAt (fun y => fderiv ℝ σ y b)
          ((ContinuousLinearMap.apply ℝ C4 b).comp (fderiv ℝ (fderiv ℝ σ) w)) w :=
        (ContinuousLinearMap.apply ℝ C4 b).hasFDerivAt.comp w hd1.hasFDerivAt
      obtain ⟨Lprod, hprod, hLprod⟩ := hasFDerivAt_minkowski_comp hUa hUb
      have hconst : (fun y => minkowski (fderiv ℝ σ y a) (fderiv ℝ σ y b)) =ᶠ[𝓝 w]
          fun _ => minkowski a b :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) (fun y hy => hσ_iso y hy a b)
      have hzero_deriv := (hprod.congr_of_eventuallyEq hconst.symm).unique
        (hasFDerivAt_const (minkowski a b) w)
      have happ := DFunLike.congr_fun hzero_deriv h
      rw [hLprod h] at happ
      simpa using happ
    have hTzero : ∀ h a b : C4, minkowski (fderiv ℝ (fderiv ℝ σ) w h a) (fderiv ℝ σ w b) = 0 := by
      intro h a b
      let T : C4 → C4 → C4 → ℂ := fun x y z =>
        minkowski (fderiv ℝ (fderiv ℝ σ) w x y) (fderiv ℝ σ w z)
      have h1 : ∀ x y z, T x y z = T y x z := fun x y z => by
        dsimp only [T]; rw [hsymm x y]
      have h2 : ∀ x y z, T x y z + T x z y = 0 := fun x y z => by
        dsimp only [T]
        have := hTskew x y z
        rwa [minkowski_symm (fderiv ℝ σ w y)] at this
      have h2T : T h a b + T h a b = 0 := by
        calc T h a b + T h a b
            = (T h a b + T h b a) + (T a b h + T a h b) - (T b h a + T b a h) := by
              rw [h1 a b h, h1 a h b, h1 b h a, h1 b a h]; ring
          _ = 0 + 0 - 0 := by rw [h2 h a b, h2 a b h, h2 b h a]
          _ = 0 := by ring
      have : (2 : ℂ) * T h a b = 0 := by linear_combination h2T
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    -- fderiv ℝ σ w is injective, hence surjective on finite-dimensional C4
    have hinj : Function.Injective (fderiv ℝ σ w).toLinearMap := by
      intro x y hxy
      change fderiv ℝ σ w x = fderiv ℝ σ w y at hxy
      have hsub : fderiv ℝ σ w (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have h0 : x - y = 0 := minkowski_nondeg fun z => by
        rw [← hσ_iso w hw (x - y) z, hsub, minkowski]
        simp
      exact sub_eq_zero.mp h0
    have hsurj : Function.Surjective (fderiv ℝ σ w) :=
      LinearMap.injective_iff_surjective.mp hinj
    apply ContinuousLinearMap.ext
    intro h
    apply ContinuousLinearMap.ext
    intro a
    change fderiv ℝ (fderiv ℝ σ) w h a = 0
    refine minkowski_nondeg fun y => ?_
    obtain ⟨b, rfl⟩ := hsurj y
    exact hTzero h a b
  have hd_const : ∀ w ∈ Metric.ball (0 : C4) ε, fderiv ℝ σ w = fderiv ℝ σ 0 := by
    intro w hw
    have hdiffOn : DifferentiableOn ℝ (fderiv ℝ σ) (Metric.ball 0 ε) := fun y hy =>
      ((hσ_smooth y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num) |>.differentiableWithinAt
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : C4) ε).isPreconnected
      hdiffOn h2zero hw (Metric.mem_ball_self hε)
  have hlin : ∃ a, Set.EqOn σ (fun w => fderiv ℝ σ 0 w + a) (Metric.ball 0 ε) := by
    refine Metric.isOpen_ball.exists_eq_add_of_fderiv_eq (convex_ball (0 : C4) ε).isPreconnected
      (fun y hy => ((hσ_smooth y hy).differentiableAt (by norm_num)).differentiableWithinAt)
      (fderiv ℝ σ 0).differentiable.differentiableOn ?_
    intro y hy
    rw [hd_const y hy, ContinuousLinearMap.fderiv]
  obtain ⟨a, ha⟩ := hlin
  have hσ0 : σ 0 = 0 := by simp [σ, localReflection, S.G_center, S.F_center]
  have ha0 : a = 0 := by
    have h0 := ha (Metric.mem_ball_self hε)
    dsimp only at h0
    rw [hσ0, map_zero, zero_add] at h0
    exact h0.symm
  refine ⟨ε, hε, fun w hw => ?_⟩
  simpa [ha0] using ha hw

lemma not_analyticWickGluing {c : ℝ} (hc : 0 < c) : ¬ AnalyticWickGluing c := by
  rintro ⟨F, hlocal, hdeck⟩
  -- Define the real tangent subspace V(p) = (fderiv ℂ F (complexify p)) '' (range complexify)
  let V : R4 → Submodule ℝ C4 := fun p =>
    LinearMap.range (((fderiv ℂ F (complexify p)).restrictScalars ℝ).toLinearMap.comp
      complexifyCLM.toLinearMap)
  -- Helper: fderiv ℂ F (complexify p) = fderiv ℂ S.F 0 for the chart S at p
  have hchart : ∀ p : R4, ∃ S : CoordinateSlice (0 : C4),
      (∀ᶠ z in 𝓝 (0 : C4), F (complexify p + z) = F (complexify p) + S.F z) ∧
      fderiv ℂ F (complexify p) = fderiv ℂ S.F 0 := by
    intro p
    obtain ⟨S, hS⟩ := hlocal p
    refine ⟨S, hS, ?_⟩
    have hF_eq : F =ᶠ[𝓝 (complexify p)] fun w => F (complexify p) + S.F (w - complexify p) := by
      have ht : Tendsto (fun w : C4 => w - complexify p) (𝓝 (complexify p)) (𝓝 0) := by
        simpa using (continuous_sub_right (complexify p)).tendsto (complexify p)
      filter_upwards [ht.eventually hS] with w hw
      simpa using hw
    have hS0 : HasFDerivAt S.F (fderiv ℂ S.F 0) (complexify p - complexify p) := by
      rw [sub_self]
      exact (((S.smoothF 0 (Metric.mem_ball_self S.radius_pos)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos))).differentiableAt
        (by norm_num)).hasFDerivAt
    have hsub : HasFDerivAt (fun w : C4 => w - complexify p) (ContinuousLinearMap.id ℂ C4)
        (complexify p) :=
      (hasFDerivAt_id (complexify p)).sub_const (complexify p)
    have hcomp : HasFDerivAt (fun w : C4 => F (complexify p) + S.F (w - complexify p))
        (fderiv ℂ S.F 0) (complexify p) := by
      have h1 := (hS0.comp (f := fun w : C4 => w - complexify p) (complexify p) hsub).const_add
        (F (complexify p))
      simpa [Function.comp_def] using h1
    exact (hcomp.congr_of_eventuallyEq hF_eq).fderiv
  -- Helper: for any S : CoordinateSlice 0, fderiv ℂ S.F 0 is bijective with inverse fderiv ℂ S.G 0
  have hS_inv : ∀ S : CoordinateSlice (0 : C4),
      (fderiv ℂ S.G 0).comp (fderiv ℂ S.F 0) = ContinuousLinearMap.id ℂ C4 ∧
      (fderiv ℂ S.F 0).comp (fderiv ℂ S.G 0) = ContinuousLinearMap.id ℂ C4 := by
    intro S
    have hF0 : HasFDerivAt S.F (fderiv ℂ S.F 0) 0 :=
      (((S.smoothF 0 (Metric.mem_ball_self S.radius_pos)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos))).differentiableAt
        (by norm_num)).hasFDerivAt
    have hG0 : HasFDerivAt S.G (fderiv ℂ S.G 0) 0 := by
      have h := S.smoothG 0 S.center_mem
      simp only [star_zero] at h
      exact (h.differentiableAt (by norm_num)).hasFDerivAt
    constructor
    · have hG0' : HasFDerivAt S.G (fderiv ℂ S.G 0) (S.F 0) := by rwa [S.F_center]
      have h1 : HasFDerivAt (S.G ∘ S.F) ((fderiv ℂ S.G 0).comp (fderiv ℂ S.F 0)) 0 :=
        hG0'.comp 0 hF0
      exact (h1.congr_of_eventuallyEq S.leftInv_atCenter.symm).unique (hasFDerivAt_id 0)
    · have hF0' : HasFDerivAt S.F (fderiv ℂ S.F 0) (S.G 0) := by rwa [S.G_center]
      have h1 : HasFDerivAt (S.F ∘ S.G) ((fderiv ℂ S.F 0).comp (fderiv ℂ S.G 0)) 0 :=
        hF0'.comp 0 hG0
      have hr : (S.F ∘ S.G) =ᶠ[𝓝 (0 : C4)] id := by
        simpa [star_zero] using S.rightInv 0 S.center_mem
      exact (h1.congr_of_eventuallyEq hr.symm).unique (hasFDerivAt_id 0)
  -- Helper: finrank ℝ (V p) = 4
  have hV_finrank : ∀ p : R4, Module.finrank ℝ (V p) = 4 := by
    intro p
    obtain ⟨S, _, hFp⟩ := hchart p
    have hlinj : Function.Injective ((fderiv ℂ F (complexify p)).restrictScalars ℝ).toLinearMap := by
      rw [hFp]
      intro a b hab
      have h1 := DFunLike.congr_fun (hS_inv S).1 (a - b)
      have hsub : fderiv ℂ S.F 0 (a - b) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hab
      simp [hsub] at h1
      exact sub_eq_zero.mp h1.symm
    have hcomp_inj : Function.Injective complexifyCLM.toLinearMap := by
      intro x y hxy
      rcases x with ⟨x1, x2, x3, x4⟩
      rcases y with ⟨y1, y2, y3, y4⟩
      simp only [ContinuousLinearMap.coe_coe, complexifyCLM_apply, complexify,
        Prod.mk.injEq, Complex.ofReal_inj] at hxy
      simp [hxy]
    have hr : Module.finrank ℝ (V p) = Module.finrank ℝ R4 :=
      LinearMap.finrank_range_of_inj (hlinj.comp hcomp_inj)
    rw [hr]
    simp [R4, Coordinates]
  -- Show V is locally constant on R4
  have hV_loc : ∀ p : R4, ∀ᶠ q in 𝓝 p, V q = V p := by
    intro p
    obtain ⟨S, hSF, hFp⟩ := hchart p
    obtain ⟨ε, hε, hσlin⟩ := localReflection_linear_near_zero S
    let L : C4 →L[ℝ] C4 := fderiv ℝ (localReflection S.F S.G) 0
    -- Compute L v = dF_0 (star (dG_0 (star v)))
    have hL_eq : ∀ v : C4, L v = fderiv ℂ S.F 0 (star (fderiv ℂ S.G 0 (star v))) := by
      intro v
      have hF0 : HasFDerivAt S.F ((fderiv ℂ S.F 0).restrictScalars ℝ) (star (S.G (star 0))) := by
        rw [star_zero, S.G_center, star_zero]
        exact (((S.smoothF 0 (Metric.mem_ball_self S.radius_pos)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos))).differentiableAt
          (by norm_num)).hasFDerivAt.restrictScalars ℝ
      have hG0 : HasFDerivAt S.G ((fderiv ℂ S.G 0).restrictScalars ℝ) (star 0) := by
        have h := S.smoothG 0 S.center_mem
        simpa [star_zero] using (h.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ
      have hstar0 : HasFDerivAt (fun y : C4 => star y) conjC4 0 := by
        have h := conjC4.hasFDerivAt (x := (0 : C4))
        rwa [conjC4_eq] at h
      have hstarG : HasFDerivAt (fun y : C4 => star y) conjC4 (S.G (star 0)) := by
        have h := conjC4.hasFDerivAt (x := S.G (star 0))
        rwa [conjC4_eq] at h
      have h1 : HasFDerivAt (fun y => S.G (star y))
          (((fderiv ℂ S.G 0).restrictScalars ℝ).comp conjC4) 0 := hG0.comp 0 hstar0
      have h2 : HasFDerivAt (fun y => star (S.G (star y)))
          (conjC4.comp (((fderiv ℂ S.G 0).restrictScalars ℝ).comp conjC4)) 0 := hstarG.comp 0 h1
      have hcomp : HasFDerivAt (localReflection S.F S.G)
          (((fderiv ℂ S.F 0).restrictScalars ℝ).comp
            (conjC4.comp (((fderiv ℂ S.G 0).restrictScalars ℝ).comp conjC4))) 0 := hF0.comp 0 h2
      have hLdef : L = ((fderiv ℂ S.F 0).restrictScalars ℝ).comp
          (conjC4.comp (((fderiv ℂ S.G 0).restrictScalars ℝ).comp conjC4)) := hcomp.fderiv
      rw [hLdef]
      simp [conjC4_apply]
    -- Show L (star v) = v → v ∈ V p
    have hfix_mem : ∀ v : C4, L (star v) = v → v ∈ V p := by
      intro v hv
      rw [hL_eq, star_star] at hv
      have hstarG : star (fderiv ℂ S.G 0 v) = fderiv ℂ S.G 0 v := by
        have h1 := congrArg (fderiv ℂ S.G 0) hv
        have h2 := DFunLike.congr_fun (hS_inv S).1 (star (fderiv ℂ S.G 0 v))
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
        rw [h2] at h1
        exact h1
      obtain ⟨u, hu⟩ := (star_eq_self_iff_exists_complexify _).mp hstarG
      refine ⟨u, ?_⟩
      change fderiv ℂ F (complexify p) (complexifyCLM u) = v
      rw [hFp, complexifyCLM_apply, hu]
      exact DFunLike.congr_fun (hS_inv S).2 v
    -- For x near 0 in R4, S.F (complexify x) = L (star (S.F (complexify x)))
    have hSF_cont : ContinuousAt S.F 0 :=
      (((S.smoothF 0 (Metric.mem_ball_self S.radius_pos)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos))).continuousAt)
    have hx_near : ∀ᶠ x in 𝓝 (0 : R4),
        complexify x ∈ Metric.ball (0 : C4) S.radius ∧
        star (S.F (complexify x)) ∈ Metric.ball (0 : C4) ε ∧
        S.G (S.F (complexify x)) = complexify x ∧
        (∀ᶠ z in 𝓝 (complexify x), F (complexify p + z) = F (complexify p) + S.F z) := by
      have h1 : ∀ᶠ z in 𝓝 (0 : C4), z ∈ Metric.ball (0 : C4) S.radius :=
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos)
      have h2 : ∀ᶠ z in 𝓝 (0 : C4), star (S.F z) ∈ Metric.ball (0 : C4) ε := by
        have hstar_cont : ContinuousAt (fun w : C4 => star w) (S.F 0) := by
          have h := conjC4.continuous.continuousAt (x := S.F 0)
          rwa [conjC4_eq] at h
        have hcont : ContinuousAt (fun z => star (S.F z)) 0 := hstar_cont.comp hSF_cont
        exact hcont.eventually (Metric.isOpen_ball.mem_nhds (by simp [S.F_center, hε]))
      have h3 : ∀ᶠ z in 𝓝 (0 : C4), S.G (S.F z) = z := S.leftInv_atCenter
      have h4 : ∀ᶠ z in 𝓝 (0 : C4), ∀ᶠ w in 𝓝 z, F (complexify p + w) = F (complexify p) + S.F w :=
        eventually_eventually_nhds.mpr hSF
      have hall := h1.and (h2.and (h3.and h4))
      have hct : Tendsto (fun x : R4 => complexify x) (𝓝 0) (𝓝 0) := by
        have h := complexifyCLM.continuous.tendsto (0 : R4)
        rw [complexifyCLM_eq, complexify_zero] at h
        exact h
      exact hct.eventually hall
    -- Convert to an open neighborhood around 0 in R4
    obtain ⟨U, hUsub, hUopen, h0U⟩ := eventually_nhds_iff.mp hx_near
    have hV_sub : ∀ x ∈ U, V (p + x) ≤ V p := by
      intro x hx
      have heq_on : (fun y : R4 => L (star (S.F (complexify y)))) =ᶠ[𝓝 x]
          (fun y : R4 => S.F (complexify y)) := by
        filter_upwards [hUopen.mem_nhds hx] with y hy
        obtain ⟨_, hyε, hyGF, _⟩ := hUsub y hy
        have h1 := hσlin (star (S.F (complexify y))) hyε
        simp only [localReflection, Function.comp_def, star_star, hyGF, star_complexify] at h1
        exact h1.symm
      obtain ⟨hx_rad, _, _, hx_F⟩ := hUsub x hx
      have hSFx : HasFDerivAt S.F ((fderiv ℂ S.F (complexify x)).restrictScalars ℝ)
          (complexify x) :=
        (((S.smoothF _ hx_rad).contDiffAt
          (Metric.isOpen_ball.mem_nhds hx_rad)).differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ
      have hcomp_R : HasFDerivAt (fun y : R4 => S.F (complexify y))
          (((fderiv ℂ S.F (complexify x)).restrictScalars ℝ).comp complexifyCLM) x := by
        have harg : HasFDerivAt (fun y : R4 => complexify y) complexifyCLM x := by
          have h := complexifyCLM.hasFDerivAt (x := x)
          rwa [complexifyCLM_eq] at h
        exact hSFx.comp x harg
      have hcomp_L : HasFDerivAt (fun y : R4 => L (star (S.F (complexify y))))
          ((L.comp conjC4).comp
            (((fderiv ℂ S.F (complexify x)).restrictScalars ℝ).comp complexifyCLM)) x := by
        have hLc : HasFDerivAt (fun w : C4 => L (star w)) (L.comp conjC4) (S.F (complexify x)) := by
          have h := (L.comp conjC4).hasFDerivAt (x := S.F (complexify x))
          have heq : (⇑(L.comp conjC4) : C4 → C4) = fun w => L (star w) :=
            funext fun w => by simp [conjC4_apply]
          rwa [heq] at h
        exact hLc.comp (g := fun w : C4 => L (star w)) (f := fun y : R4 => S.F (complexify y))
          x hcomp_R
      have hderiv_eq := (hcomp_L.congr_of_eventuallyEq heq_on.symm).unique hcomp_R
      -- Also fderiv ℂ F (complexify (p + x)) = fderiv ℂ S.F (complexify x)
      have hF_deriv_eq : fderiv ℂ F (complexify (p + x)) = fderiv ℂ S.F (complexify x) := by
        have hpx : complexify (p + x) = complexify p + complexify x := by
          simpa [complexifyCLM_apply] using map_add complexifyCLM p x
        rw [hpx]
        have hF_loc : F =ᶠ[𝓝 (complexify p + complexify x)]
            fun w => F (complexify p) + S.F (w - complexify p) := by
          have ht : Tendsto (fun w : C4 => w - complexify p)
              (𝓝 (complexify p + complexify x)) (𝓝 (complexify x)) := by
            simpa using (continuous_sub_right (complexify p)).tendsto (complexify p + complexify x)
          filter_upwards [ht.eventually hx_F] with w hw
          simpa using hw
        have hS_C : HasFDerivAt S.F (fderiv ℂ S.F (complexify x))
            ((complexify p + complexify x) - complexify p) := by
          rw [add_sub_cancel_left]
          exact (((S.smoothF _ hx_rad).contDiffAt
            (Metric.isOpen_ball.mem_nhds hx_rad)).differentiableAt (by norm_num)).hasFDerivAt
        have hsub : HasFDerivAt (fun w : C4 => w - complexify p) (ContinuousLinearMap.id ℂ C4)
            (complexify p + complexify x) :=
          (hasFDerivAt_id _).sub_const _
        have hcomp : HasFDerivAt (fun w : C4 => F (complexify p) + S.F (w - complexify p))
            (fderiv ℂ S.F (complexify x)) (complexify p + complexify x) := by
          have h1 := (hS_C.comp (f := fun w : C4 => w - complexify p)
            (complexify p + complexify x) hsub).const_add (F (complexify p))
          simpa [Function.comp_def] using h1
        exact (hcomp.congr_of_eventuallyEq hF_loc).fderiv
      rintro v ⟨u, rfl⟩
      apply hfix_mem
      have happ := DFunLike.congr_fun hderiv_eq u
      change L (star (fderiv ℂ F (complexify (p + x)) (complexifyCLM u))) =
        fderiv ℂ F (complexify (p + x)) (complexifyCLM u)
      simpa [conjC4_apply, complexifyCLM_apply, hF_deriv_eq] using happ
    -- Convert U (around 0) to neighborhood of p
    have hshift : Tendsto (fun q : R4 => q - p) (𝓝 p) (𝓝 0) := by
      simpa using (continuous_sub_right p).tendsto p
    filter_upwards [hshift.eventually (hUopen.mem_nhds h0U)] with q hq
    have hle : V q ≤ V p := by
      have : p + (q - p) = q := add_sub_cancel p q
      rw [← this]
      exact hV_sub (q - p) hq
    exact Submodule.eq_of_le_of_finrank_eq hle ((hV_finrank q).trans (hV_finrank p).symm)
  -- Since R4 is connected, V p = V 0 for all p : R4
  have hV_const : ∀ p : R4, V p = V 0 := by
    let Sset : Set R4 := {q | V q = V 0}
    have hopen : IsOpen Sset := isOpen_iff_mem_nhds.mpr fun q hq => by
      filter_upwards [hV_loc q] with r hr
      exact hr.trans hq
    have hopen_compl : IsOpen Ssetᶜ := isOpen_iff_mem_nhds.mpr fun q hq => by
      filter_upwards [hV_loc q] with r hr
      exact fun h => hq (hr.symm.trans h)
    have hclopen : IsClopen Sset := ⟨isOpen_compl_iff.mp hopen_compl, hopen⟩
    have huniv : Sset = Set.univ := hclopen.eq_univ ⟨0, rfl⟩
    intro p
    have : p ∈ Sset := by rw [huniv]; trivial
    exact this
  -- Use the deck transformation at p = 0
  let boostCLM : C4 →L[ℂ] C4 :=
    let p1 : C4 →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)
    let p2 : C4 →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
    let p34 : C4 →L[ℂ] ℂ × ℂ :=
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ))
    ((Real.exp c : ℂ) • p1).prod (((Real.exp (-c) : ℂ) • p2).prod p34)
  have hboostCLM : ∀ z : C4, boostCLM z = complexBoost c z := by
    intro z
    rcases z with ⟨z1, z2, z3, z4⟩
    simp [boostCLM, complexBoost]
  have hdeck_deriv : fderiv ℂ F deckStep = boostCLM.comp (fderiv ℂ F 0) := by
    have hdeck0 : (fun z => F (z + deckStep)) =ᶠ[𝓝 (0 : C4)] (fun z => boostCLM (F z)) := by
      have hd := hdeck 0
      rw [complexify_zero] at hd
      filter_upwards [hd] with z hz
      rw [hz, hboostCLM]
    have hF0_diff : DifferentiableAt ℂ F 0 := by
      obtain ⟨S, hS⟩ := hlocal 0
      rw [complexify_zero] at hS
      have hF_eq : F =ᶠ[𝓝 (0 : C4)] fun z => F 0 + S.F z := by
        filter_upwards [hS] with z hz
        simpa using hz
      have hS0 : DifferentiableAt ℂ S.F 0 :=
        ((S.smoothF 0 (Metric.mem_ball_self S.radius_pos)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos))).differentiableAt
          (by norm_num)
      exact ((differentiableAt_const (F 0)).add hS0).congr_of_eventuallyEq hF_eq
    have hFdeck_diff : DifferentiableAt ℂ F deckStep := by
      obtain ⟨S, hS⟩ := hlocal (0, 1, 0, 0)
      have hd_eq : complexify (0, 1, 0, 0) = deckStep := by simp [complexify, deckStep]
      rw [hd_eq] at hS
      have hF_eq : F =ᶠ[𝓝 deckStep] fun w => F deckStep + S.F (w - deckStep) := by
        have ht : Tendsto (fun w : C4 => w - deckStep) (𝓝 deckStep) (𝓝 0) := by
          simpa using (continuous_sub_right deckStep).tendsto deckStep
        filter_upwards [ht.eventually hS] with w hw
        simpa using hw
      have hS0 : DifferentiableAt ℂ S.F (deckStep - deckStep) := by
        rw [sub_self]
        exact ((S.smoothF 0 (Metric.mem_ball_self S.radius_pos)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self S.radius_pos))).differentiableAt
          (by norm_num)
      have hsub : DifferentiableAt ℂ (fun w : C4 => w - deckStep) deckStep :=
        differentiableAt_id.sub (differentiableAt_const _)
      exact ((differentiableAt_const _).add
        (hS0.comp (f := fun w : C4 => w - deckStep) deckStep hsub)).congr_of_eventuallyEq hF_eq
    have hlhs : HasFDerivAt (fun z => F (z + deckStep)) (fderiv ℂ F deckStep) 0 := by
      have hadd : HasFDerivAt (fun z : C4 => z + deckStep) (ContinuousLinearMap.id ℂ C4) 0 :=
        (hasFDerivAt_id 0).add_const deckStep
      have hFd' : HasFDerivAt F (fderiv ℂ F deckStep) (0 + deckStep) := by
        rw [zero_add]; exact hFdeck_diff.hasFDerivAt
      have h1 := hFd'.comp (f := fun z : C4 => z + deckStep) 0 hadd
      simpa [Function.comp_def] using h1
    have hrhs : HasFDerivAt (fun z => boostCLM (F z)) (boostCLM.comp (fderiv ℂ F 0)) 0 :=
      boostCLM.hasFDerivAt.comp 0 hF0_diff.hasFDerivAt
    exact (hlhs.congr_of_eventuallyEq hdeck0.symm).unique hrhs
  -- Therefore complexBoost c preserves V 0
  have hboost_V0 : ∀ v ∈ V 0, complexBoost c v ∈ V 0 := by
    rintro v ⟨u, rfl⟩
    have hmem : fderiv ℂ F deckStep (complexify u) ∈ V (0, 1, 0, 0) := by
      have hd_eq : complexify (0, 1, 0, 0) = deckStep := by simp [complexify, deckStep]
      refine ⟨u, ?_⟩
      change fderiv ℂ F (complexify (0, 1, 0, 0)) (complexifyCLM u) = _
      rw [hd_eq, complexifyCLM_apply]
    rw [hV_const (0, 1, 0, 0)] at hmem
    change complexBoost c (fderiv ℂ F (complexify 0) (complexifyCLM u)) ∈ V 0
    rw [complexify_zero, complexifyCLM_apply]
    simpa [hdeck_deriv, hboostCLM] using hmem
  -- Every v ∈ V 0 must have v.1 = 0
  obtain ⟨S0, _, hF0_eq⟩ := hchart 0
  have hv1_zero : ∀ v ∈ V 0, v.1 = 0 := by
    intro v hv
    have hv1 : complexBoost c v ∈ V 0 := hboost_V0 v hv
    have hv2 : complexBoost c (complexBoost c v) ∈ V 0 := hboost_V0 _ hv1
    let a1 : ℝ := -(1 + Real.exp (-c))
    let a0 : ℝ := Real.exp (-c)
    let w : C4 := complexBoost c (complexBoost c v) + a1 • complexBoost c v + a0 • v
    have hw_mem : w ∈ V 0 :=
      (V 0).add_mem ((V 0).add_mem hv2 ((V 0).smul_mem a1 hv1)) ((V 0).smul_mem a0 hv)
    have hw_eq : w = ((((Real.exp c - 1) * (Real.exp c - Real.exp (-c)) : ℝ) : ℂ) * v.1, 0, 0, 0) := by
      rcases v with ⟨z1, z2, z3, z4⟩
      simp only [w, complexBoost, a1, a0, Prod.smul_mk, Prod.mk_add_mk, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add,
        Complex.ofReal_neg, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    -- w ∈ V 0 means w = fderiv ℂ S0.F 0 (complexify u) for some u : R4
    obtain ⟨u, hu⟩ := hw_mem
    have hwu : fderiv ℂ S0.F 0 (complexify u) = w := by
      change fderiv ℂ F (complexify 0) (complexifyCLM u) = w at hu
      rwa [hF0_eq, complexifyCLM_apply] at hu
    have hu0 : u = 0 := by
      by_contra hune
      have hpos := S0.positive_metric 0
        (by rw [complexify_zero]; exact Metric.mem_ball_self S0.radius_pos) u hune
      simp only [pullbackMinkowski, complexify_zero] at hpos
      have hmink : minkowski w w = 0 := by rw [hw_eq]; simp [minkowski]
      rw [hwu, hmink] at hpos
      simp at hpos
    have hw0 : w = 0 := by rw [← hwu, hu0, complexify_zero, map_zero]
    rw [hw_eq] at hw0
    have hcoord := congrArg Prod.fst hw0
    simp only [Prod.fst_zero] at hcoord
    have hfac_pos : 0 < (Real.exp c - 1) * (Real.exp c - Real.exp (-c)) := by
      have h1 : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
      have h2 : Real.exp (-c) < Real.exp c := Real.exp_lt_exp.mpr (by linarith)
      nlinarith
    have hfac_ne : (((Real.exp c - 1) * (Real.exp c - Real.exp (-c)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hfac_pos.ne'
    exact (mul_eq_zero.mp hcoord).resolve_left hfac_ne
  -- Contradiction: fderiv ℂ S0.F 0 is surjective onto C4, so its first coordinate cannot vanish
  have hall_zero : ∀ z : C4, (fderiv ℂ S0.F 0 z).1 = 0 := by
    intro z
    rw [complexify_decomp z, map_add, map_smul]
    have hre : (fderiv ℂ S0.F 0 (complexify (reC4 z))).1 = 0 := by
      apply hv1_zero
      refine ⟨reC4 z, ?_⟩
      change fderiv ℂ F (complexify 0) (complexifyCLM (reC4 z)) = _
      rw [hF0_eq, complexifyCLM_apply]
    have him : (fderiv ℂ S0.F 0 (complexify (imC4 z))).1 = 0 := by
      apply hv1_zero
      refine ⟨imC4 z, ?_⟩
      change fderiv ℂ F (complexify 0) (complexifyCLM (imC4 z)) = _
      rw [hF0_eq, complexifyCLM_apply]
    simp [hre, him]
  have h10 : (fderiv ℂ S0.F 0 (fderiv ℂ S0.G 0 (1, 0, 0, 0))).1 = 1 := by
    have h1 := DFunLike.congr_fun (hS_inv S0).2 (1, 0, 0, 0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [h1]
  have h00 := hall_zero (fderiv ℂ S0.G 0 (1, 0, 0, 0))
  rw [h10] at h00
  exact one_ne_zero h00

end OMA.P_mo_473545

theorem OMA.solution : type_of% @OMA.S_mo_473545.main := by
  intro c hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_473545.complexDevelop_complexify c
  · exact OMA.P_mo_473545.complexDevelop_add_deckStep c
  · exact OMA.P_mo_473545.complexDevelop_analytic_and_bijective hc
  · intro p hp
    exact OMA.P_mo_473545.futureCone_futureVector hp
  · exact OMA.P_mo_473545.futureVector_boost
  · intro p
    exact OMA.P_mo_473545.exists_coordinateSlice_of_real (develop c p)
  · exact OMA.P_mo_473545.future_distinguishing hc
  · exact OMA.P_mo_473545.past_distinguishing hc
  · exact OMA.P_mo_473545.not_analyticWickGluing hc
