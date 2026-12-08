import OMAStatements.S_mo_501386

open OMA.S_mo_501386

namespace OMA.P_mo_501386

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap ContDiff ENNReal

universe u

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev E2 := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)
abbrev L2Seq : Type u := ↥(lp (fun _ : ULift.{u} ℕ => ℝ) 2)

def H : Type u := L2Seq.{u}

noncomputable instance : NormedAddCommGroup H.{u} := inferInstanceAs (NormedAddCommGroup L2Seq.{u})
noncomputable instance : InnerProductSpace ℝ H.{u} := inferInstanceAs (InnerProductSpace ℝ L2Seq.{u})
instance : CompleteSpace H.{u} := inferInstanceAs (CompleteSpace L2Seq.{u})

def toL2 (f : H.{u}) : L2Seq.{u} := f
def ofL2 (f : L2Seq.{u}) : H.{u} := f

noncomputable def bump0 : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def ψ (t : ℝ) : ℝ := bump0 t

lemma ψ_nonneg (t : ℝ) : 0 ≤ ψ t := bump0.nonneg
lemma ψ_le_one (t : ℝ) : ψ t ≤ 1 := bump0.le_one
lemma ψ_zero : ψ 0 = 1 := bump0.one_of_mem_closedBall (by simp [bump0])
lemma ψ_contDiff : ContDiff ℝ ∞ ψ := bump0.contDiff
lemma ψ_hasCompactSupport : HasCompactSupport ψ := bump0.hasCompactSupport

lemma abs_lt_one_of_ψ_ne_zero {t : ℝ} (ht : ψ t ≠ 0) : |t| < 1 := by
  have hmem : t ∈ Function.support (bump0 : ℝ → ℝ) := ht
  rw [bump0.support_eq] at hmem
  simpa [bump0, Real.dist_eq] using hmem

noncomputable def cSeq (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
noncomputable def LSeq (m : ℕ) : ℝ := (2 : ℝ) ^ (20 * (m + 1))
noncomputable def wSeq (m : ℕ) : ℝ := (4 : ℝ) ^ m

lemma LSeq_pos (m : ℕ) : 0 < LSeq m := by unfold LSeq; positivity
lemma LSeq_ge_one (m : ℕ) : 1 ≤ LSeq m := by
  unfold LSeq
  exact one_le_pow₀ (by norm_num)
lemma wSeq_pos (m : ℕ) : 0 < wSeq m := by unfold wSeq; positivity
lemma cSeq_pos (m : ℕ) : 0 < cSeq m := by unfold cSeq; positivity

noncomputable def ψm (m : ℕ) (t : ℝ) : ℝ := ψ (LSeq m * (t - cSeq m))
noncomputable def ψE1 (m : ℕ) (x : E1) : ℝ := ψm m (x.ofLp 0)

lemma ψm_nonneg (m : ℕ) (t : ℝ) : 0 ≤ ψm m t := ψ_nonneg _
lemma ψE1_nonneg (m : ℕ) (x : E1) : 0 ≤ ψE1 m x := ψm_nonneg m _

lemma abs_sub_lt_of_ψm_ne_zero {m : ℕ} {t : ℝ} (ht : ψm m t ≠ 0) :
    |t - cSeq m| < (LSeq m)⁻¹ := by
  have h1 := abs_lt_one_of_ψ_ne_zero ht
  rw [abs_mul, abs_of_pos (LSeq_pos m)] at h1
  have hL : 0 < LSeq m := LSeq_pos m
  have h2 : LSeq m * |t - cSeq m| < LSeq m * (LSeq m)⁻¹ := by
    rw [mul_inv_cancel₀ hL.ne']
    exact h1
  exact lt_of_mul_lt_mul_left h2 hL.le

lemma cSeq_sub_gt {m k : ℕ} (hmk : m < k) :
    cSeq k + (LSeq k)⁻¹ < cSeq m - (LSeq m)⁻¹ := by
  have hc1 : cSeq k ≤ cSeq m / 2 := by
    unfold cSeq
    have hle : m + 2 ≤ k + 1 := by omega
    calc (2 : ℝ)⁻¹ ^ (k + 1)
        ≤ (2 : ℝ)⁻¹ ^ (m + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      _ = (2 : ℝ)⁻¹ ^ (m + 1) / 2 := by rw [pow_succ]; ring
  have hL1 : (LSeq k)⁻¹ ≤ (LSeq m)⁻¹ := by
    apply inv_anti₀ (LSeq_pos m)
    unfold LSeq
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hL2 : 2 * (LSeq m)⁻¹ < cSeq m / 2 := by
    unfold LSeq cSeq
    rw [← inv_pow]
    have hpow : (2 : ℝ)⁻¹ ^ (20 * (m + 1)) ≤ (2 : ℝ)⁻¹ ^ (m + 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hlt : 2 * (2 : ℝ)⁻¹ ^ (m + 4) < (2 : ℝ)⁻¹ ^ (m + 1) / 2 := by
      have : (2 : ℝ)⁻¹ ^ (m + 4) = (2 : ℝ)⁻¹ ^ (m + 1) * (1 / 8) := by
        rw [show m + 4 = (m + 1) + 3 by omega, pow_add]
        norm_num
      rw [this]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
      linarith
    linarith
  linarith

lemma ψm_eq_zero_of_ne {m k : ℕ} {t : ℝ} (hmk : m ≠ k) (hm : ψm m t ≠ 0) :
    ψm k t = 0 := by
  by_contra hk
  have hm' := abs_sub_lt_of_ψm_ne_zero hm
  have hk' := abs_sub_lt_of_ψm_ne_zero hk
  rw [abs_lt] at hm' hk'
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have := cSeq_sub_gt hlt
    linarith
  · have := cSeq_sub_gt hgt
    linarith

lemma ψE1_eq_zero_of_ne {m k : ℕ} {x : E1} (hmk : m ≠ k) (hm : ψE1 m x ≠ 0) :
    ψE1 k x = 0 :=
  ψm_eq_zero_of_ne hmk hm

lemma abs_lt_one_of_ψm_ne_zero {m : ℕ} {t : ℝ} (hm : ψm m t ≠ 0) : |t| < 1 := by
  have hm' := abs_sub_lt_of_ψm_ne_zero hm
  have hc : cSeq m ≤ 1 / 2 := by
    unfold cSeq
    calc (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hL : (LSeq m)⁻¹ < 1 / 2 := by
    unfold LSeq
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    calc (1 / 2 : ℝ)⁻¹ = (2 : ℝ) ^ 1 := by norm_num
      _ < (2 : ℝ) ^ (20 * (m + 1)) := by
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hcp := cSeq_pos m
  rw [abs_lt] at hm' ⊢
  constructor <;> linarith

lemma mem_ball_of_ψE1_ne_zero {m : ℕ} {x : E1} (hm : ψE1 m x ≠ 0) :
    x ∈ Metric.ball (0 : E1) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm : ‖x‖ = |x.ofLp 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [hnorm]
  exact abs_lt_one_of_ψm_ne_zero hm

lemma ψm_self (m : ℕ) : ψm m (cSeq m) = 1 := by
  simp [ψm, ψ_zero]

lemma ψE1_center (m : ℕ) : ψE1 m (WithLp.toLp 2 (fun _ : Fin 1 => cSeq m)) = 1 := by
  simp [ψE1, ψm_self]

noncomputable def evalAt (x : E1) (a : H.{u}) : ℝ :=
  ∑' m : ℕ, (toL2 a) (ULift.up m) * (wSeq m * ψE1 m x)

lemma evalAt_eq_single {x : E1} {m : ℕ} (hm : ψE1 m x ≠ 0) (a : H.{u}) :
    evalAt x a = (toL2 a) (ULift.up m) * (wSeq m * ψE1 m x) := by
  unfold evalAt
  rw [tsum_eq_single m]
  intro k hkm
  rw [ψE1_eq_zero_of_ne (Ne.symm hkm) hm]
  ring

lemma evalAt_eq_zero {x : E1} (hx : ∀ m : ℕ, ψE1 m x = 0) (a : H.{u}) :
    evalAt x a = 0 := by
  unfold evalAt
  simp [hx]

lemma evalAt_add (x : E1) (a b : H.{u}) : evalAt x (a + b) = evalAt x a + evalAt x b := by
  by_cases h : ∃ m, ψE1 m x ≠ 0
  · rcases h with ⟨m, hm⟩
    rw [evalAt_eq_single hm, evalAt_eq_single hm, evalAt_eq_single hm]
    change (toL2 a + toL2 b) (ULift.up m) * (wSeq m * ψE1 m x) =
      (toL2 a) (ULift.up m) * (wSeq m * ψE1 m x) + (toL2 b) (ULift.up m) * (wSeq m * ψE1 m x)
    simp [lp.coeFn_add, add_mul]
  · push_neg at h
    simp [evalAt_eq_zero h]

lemma evalAt_smul (x : E1) (r : ℝ) (a : H.{u}) : evalAt x (r • a) = r * evalAt x a := by
  by_cases h : ∃ m, ψE1 m x ≠ 0
  · rcases h with ⟨m, hm⟩
    rw [evalAt_eq_single hm, evalAt_eq_single hm]
    change (r • toL2 a) (ULift.up m) * (wSeq m * ψE1 m x) =
      r * ((toL2 a) (ULift.up m) * (wSeq m * ψE1 m x))
    simp [lp.coeFn_smul, mul_assoc]
  · push_neg at h
    simp [evalAt_eq_zero h]

lemma continuous_evalAt (x : E1) : Continuous (evalAt.{u} x) := by
  by_cases h : ∃ m, ψE1 m x ≠ 0
  · rcases h with ⟨m, hm⟩
    have hfun : evalAt.{u} x = fun a : H.{u} => (toL2 a) (ULift.up m) * (wSeq m * ψE1 m x) := by
      ext a; exact evalAt_eq_single hm a
    rw [hfun]
    have hcoord : Continuous (fun a : H.{u} => (toL2 a) (ULift.up m)) := by
      have heq : (fun a : H.{u} => (toL2 a) (ULift.up m)) =
          fun a : H.{u} => inner ℝ (ofL2 (lp.single (E := fun _ : ULift.{u} ℕ => ℝ) 2 (ULift.up m) 1)) a := by
        ext a
        change (toL2 a) (ULift.up m) =
          inner ℝ (lp.single (E := fun _ : ULift.{u} ℕ => ℝ) 2 (ULift.up m) 1) (toL2 a)
        rw [lp.inner_single_left]
        simp
      rw [heq]
      exact continuous_const.inner continuous_id
    exact hcoord.mul continuous_const
  · push_neg at h
    have hfun : evalAt.{u} x = fun _ : H.{u} => (0 : ℝ) := by
      ext a; exact evalAt_eq_zero h a
    rw [hfun]
    exact continuous_const

noncomputable def coeCLMH : H.{u} →L[ℝ] (↥(Set.univ : Set E1) → ℝ) where
  toFun a x := evalAt x.1 a
  map_add' a b := by ext x; exact evalAt_add x.1 a b
  map_smul' r a := by ext x; exact evalAt_smul x.1 r a
  cont := by
    rw [continuous_pi_iff]
    intro x
    exact continuous_evalAt x.1

noncomputable instance instRKHS : RKHS ℝ H.{u} (Set.univ : Set E1) ℝ where
  coeCLM := coeCLMH
  coeCLM_injective := by
    intro a b hab
    change toL2 a = toL2 b
    ext k
    rcases k with ⟨m⟩
    let x0 : (Set.univ : Set E1) := ⟨WithLp.toLp 2 (fun _ : Fin 1 => cSeq m), Set.mem_univ _⟩
    have hx : evalAt x0.1 a = evalAt x0.1 b := congrFun hab x0
    have hm : ψE1 m x0.1 ≠ 0 := by simp [x0, ψE1_center]
    rw [evalAt_eq_single hm, evalAt_eq_single hm] at hx
    have h1 : ψE1 m x0.1 = 1 := ψE1_center m
    rw [h1, mul_one] at hx
    exact mul_right_cancel₀ (wSeq_pos m).ne' hx

lemma coe_H_apply (f : H.{u}) (x : (Set.univ : Set E1)) : f x = evalAt x.1 f := rfl

lemma kerFun_eq_single {x : (Set.univ : Set E1)} {m : ℕ} (hm : ψE1 m x.1 ≠ 0) :
    RKHS.kerFun H.{u} x 1 = ofL2 (lp.single 2 (ULift.up m) (wSeq m * ψE1 m x.1)) := by
  apply ext_inner_right ℝ
  intro f
  rw [RKHS.kerFun_inner]
  change inner ℝ (1 : ℝ) (evalAt x.1 f) =
    inner ℝ (lp.single (E := fun _ : ULift.{u} ℕ => ℝ) 2 (ULift.up m) (wSeq m * ψE1 m x.1)) (toL2 f)
  rw [lp.inner_single_left, evalAt_eq_single hm]
  simp [mul_comm]

lemma kerFun_eq_zero {x : (Set.univ : Set E1)} (hx : ∀ m, ψE1 m x.1 = 0) :
    RKHS.kerFun H.{u} x 1 = 0 := by
  apply ext_inner_right ℝ
  intro f
  rw [RKHS.kerFun_inner, inner_zero_left]
  change inner ℝ (1 : ℝ) (evalAt x.1 f) = 0
  rw [evalAt_eq_zero hx]
  simp

lemma scalarKernel_eq_tsum (x y : (Set.univ : Set E1)) :
    scalarKernel H.{u} x y = ∑' m : ℕ, (wSeq m) ^ 2 * ψE1 m x.1 * ψE1 m y.1 := by
  have hsk : scalarKernel H.{u} x y = inner ℝ (RKHS.kerFun H.{u} y 1) (RKHS.kerFun H.{u} x 1) := by
    have hk := RKHS.kernel_inner H.{u} x y (1 : ℝ) (1 : ℝ)
    simpa [scalarKernel] using hk
  rw [hsk]
  by_cases hx : ∃ m, ψE1 m x.1 ≠ 0
  · rcases hx with ⟨m, hm⟩
    rw [tsum_eq_single m]
    · rw [kerFun_eq_single hm]
      by_cases hy : ∃ k, ψE1 k y.1 ≠ 0
      · rcases hy with ⟨k, hk⟩
        rw [kerFun_eq_single hk]
        change inner ℝ (lp.single (E := fun _ : ULift.{u} ℕ => ℝ) 2 (ULift.up k) (wSeq k * ψE1 k y.1))
          (lp.single (E := fun _ : ULift.{u} ℕ => ℝ) 2 (ULift.up m) (wSeq m * ψE1 m x.1)) = _
        rw [lp.inner_single_left]
        by_cases hkm : k = m
        · subst hkm
          simp [lp.single_apply]
          ring
        · have hne : ULift.up.{u} k ≠ ULift.up.{u} m := fun h => hkm (ULift.up.inj h)
          simp [lp.single_apply, hne, ψE1_eq_zero_of_ne hkm hk]
      · push_neg at hy
        rw [kerFun_eq_zero hy, inner_zero_left, hy m]
        ring
    · intro k hkm
      rw [ψE1_eq_zero_of_ne (Ne.symm hkm) hm]
      ring
  · push_neg at hx
    rw [kerFun_eq_zero hx, inner_zero_right]
    simp [hx]

-- Part A: Global Sobolev H^(3/4) membership of scalarKernel on E2

noncomputable def ΦFun (z : E2) : ℂ :=
  Complex.ofReal (ψ ((splitCoordinates z).1.ofLp 0) * ψ ((splitCoordinates z).2.ofLp 0))

lemma ΦFun_contDiff : ContDiff ℝ ∞ ΦFun := by
  unfold ΦFun splitCoordinates
  have h1 : ContDiff ℝ ∞ (fun z : E2 => z.ofLp (Sum.inl 0)) :=
    (EuclideanSpace.proj (Sum.inl (0 : Fin 1)) : E2 →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ (fun z : E2 => z.ofLp (Sum.inr 0)) :=
    (EuclideanSpace.proj (Sum.inr (0 : Fin 1)) : E2 →L[ℝ] ℝ).contDiff
  exact Complex.ofRealCLM.contDiff.comp ((ψ_contDiff.comp h1).mul (ψ_contDiff.comp h2))

lemma ΦFun_hasCompactSupport : HasCompactSupport ΦFun := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) 2) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hne : ψ ((splitCoordinates z).1.ofLp 0) * ψ ((splitCoordinates z).2.ofLp 0) ≠ 0 := by
    intro h0
    apply hz
    simp [ΦFun, h0]
  have h1 : |z.ofLp (Sum.inl 0)| < 1 := abs_lt_one_of_ψ_ne_zero (left_ne_zero_of_mul hne)
  have h2 : |z.ofLp (Sum.inr 0)| < 1 := abs_lt_one_of_ψ_ne_zero (right_ne_zero_of_mul hne)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 1 ⊕ Fin 1, ‖z.ofLp i‖ ^ 2 ≤ 4 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    have s1 : ‖z.ofLp (Sum.inl 0)‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (z.ofLp (Sum.inl 0))]
    have s2 : ‖z.ofLp (Sum.inr 0)‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (z.ofLp (Sum.inr 0))]
    linarith
  calc √(∑ i : Fin 1 ⊕ Fin 1, ‖z.ofLp i‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt hsum
    _ = 2 := by norm_num

noncomputable def ΦS : 𝓢(E2, ℂ) := ΦFun_hasCompactSupport.toSchwartzMap ΦFun_contDiff

noncomputable def zCenter (m : ℕ) : E2 := WithLp.toLp 2 (fun _ : Fin 1 ⊕ Fin 1 => cSeq m)

noncomputable def kmFun (m : ℕ) (z : E2) : ℂ :=
  ((wSeq m ^ 2 : ℝ) : ℂ) * ΦFun (LSeq m • (z - zCenter m))

lemma kmFun_eq (m : ℕ) (z : E2) :
    kmFun m z = Complex.ofReal ((wSeq m) ^ 2 * ψE1 m (splitCoordinates z).1 * ψE1 m (splitCoordinates z).2) := by
  unfold kmFun ΦFun splitCoordinates zCenter ψE1 ψm
  simp [Complex.ofReal_mul, mul_assoc]

lemma kmFun_contDiff (m : ℕ) : ContDiff ℝ ∞ (kmFun m) := by
  unfold kmFun
  have haff : ContDiff ℝ ∞ (fun z : E2 => LSeq m • (z - zCenter m)) :=
    (contDiff_id.sub contDiff_const).const_smul (LSeq m)
  exact contDiff_const.mul (ΦFun_contDiff.comp haff)

lemma kmFun_hasCompactSupport (m : ℕ) : HasCompactSupport (kmFun m) := by
  unfold kmFun
  have hcomp : HasCompactSupport (fun z : E2 => ΦFun (LSeq m • (z - zCenter m))) := by
    let e : E2 ≃ₜ E2 :=
      (Homeomorph.subRight (zCenter m)).trans (Homeomorph.smulOfNeZero (LSeq m) (LSeq_pos m).ne')
    exact ΦFun_hasCompactSupport.comp_homeomorph e
  exact hcomp.mul_left

noncomputable def kmS (m : ℕ) : 𝓢(E2, ℂ) :=
  (kmFun_hasCompactSupport m).toSchwartzMap (kmFun_contDiff m)

lemma finrank_E2 : Module.finrank ℝ E2 = 2 := by
  simp [E2, finrank_euclideanSpace]

lemma finrank_E1 : Module.finrank ℝ E1 = 1 := by
  simp [E1, finrank_euclideanSpace]

lemma norm_fourier_kmS (m : ℕ) (ξ : E2) :
    ‖(𝓕 (kmS m)) ξ‖ = wSeq m ^ 2 * (LSeq m ^ 2)⁻¹ * ‖(𝓕 ΦS) ((LSeq m)⁻¹ • ξ)‖ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h1 : (∫ v : E2, Real.fourierChar (-inner ℝ v ξ) • (kmS m : E2 → ℂ) v) =
      ((wSeq m ^ 2 : ℝ) : ℂ) *
        ∫ v : E2, Real.fourierChar (-inner ℝ v ξ) • ΦFun (LSeq m • (v - zCenter m)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext v
    simp only [kmS, HasCompactSupport.toSchwartzMap_toFun, kmFun, Circle.smul_def]
    ring
  rw [h1]
  have hshift : (∫ v : E2, Real.fourierChar (-inner ℝ v ξ) • ΦFun (LSeq m • (v - zCenter m))) =
      (Real.fourierChar (-inner ℝ (zCenter m) ξ) : ℂ) *
        ∫ u : E2, Real.fourierChar (-inner ℝ u ξ) • ΦFun (LSeq m • u) := by
    rw [← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun v : E2 => Real.fourierChar (-inner ℝ v ξ) • ΦFun (LSeq m • (v - zCenter m)))
      (zCenter m)]
    congr 1; ext u
    simp only [add_sub_cancel_right]
    have hchar : Real.fourierChar (-inner ℝ (u + zCenter m) ξ) =
        Real.fourierChar (-inner ℝ (zCenter m) ξ) * Real.fourierChar (-inner ℝ u ξ) := by
      rw [inner_add_left, neg_add, add_comm]
      exact AddChar.map_add_eq_mul Real.fourierChar _ _
    simp only [hchar, Circle.smul_def, Circle.coe_mul, smul_eq_mul, mul_assoc]
  rw [hshift]
  have hscale : (∫ u : E2, Real.fourierChar (-inner ℝ u ξ) • ΦFun (LSeq m • u)) =
      ((LSeq m ^ 2)⁻¹ : ℝ) •
        ∫ y : E2, Real.fourierChar (-inner ℝ y ((LSeq m)⁻¹ • ξ)) • ΦFun y := by
    have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E2))
      (fun y : E2 => Real.fourierChar (-inner ℝ y ((LSeq m)⁻¹ • ξ)) • ΦFun y)
      (LSeq m) (hR := (LSeq_pos m).le)
    rw [finrank_E2] at hcomp
    rw [← hcomp]
    congr 1; ext u
    have hinn : inner ℝ (LSeq m • u) ((LSeq m)⁻¹ • ξ) = inner ℝ u ξ := by
      rw [inner_smul_left, inner_smul_right]
      simp [(LSeq_pos m).ne']
    rw [hinn]
  rw [hscale]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos (wSeq_pos m) 2),
    Circle.norm_coe, one_mul, norm_smul, abs_of_pos (inv_pos.mpr (pow_pos (LSeq_pos m) 2)),
    ΦS, HasCompactSupport.toSchwartzMap_toFun]
  ring

noncomputable def um (m : ℕ) : Lp ℂ 2 (volume : Measure E2) := (kmS m).toLp 2

noncomputable def weightFun (ξ : E2) : ℝ := (1 + ‖ξ‖ ^ 2) ^ ((3 / 4 : ℝ) / 2)

lemma weightFun_hasTemperateGrowth : weightFun.HasTemperateGrowth := by
  unfold weightFun
  fun_prop

noncomputable def wm (m : ℕ) : Lp ℂ 2 (volume : Measure E2) :=
  (SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 (kmS m))).toLp 2

lemma norm_Lp2_eq_sqrt_integral {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (f : Lp ℂ 2 μ) :
    ‖f‖ = √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have h1 : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := norm_sq_eq_re_inner (𝕜 := ℂ) f
    rw [h1, L2.inner_def]
    have h2 : (∫ x, inner ℂ (f x) (f x) ∂μ) = ∫ x, Complex.ofReal (‖f x‖ ^ 2) ∂μ := by
      refine integral_congr_ae (ae_of_all _ (fun x => ?_))
      simpa [Complex.ofReal_pow] using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)
    rw [h2, integral_complex_ofReal]
    simp
  rw [← h, Real.sqrt_sq (norm_nonneg f)]

lemma norm_um_le (m : ℕ) :
    ‖um m‖ ≤ (2 : ℝ)⁻¹ ^ m * ‖ΦS.toLp 2 (volume : Measure E2)‖ := by
  have hsq : ‖um m‖ ^ 2 = (wSeq m ^ 2 * (LSeq m)⁻¹) ^ 2 * ‖ΦS.toLp 2 (volume : Measure E2)‖ ^ 2 := by
    rw [norm_Lp2_eq_sqrt_integral, norm_Lp2_eq_sqrt_integral]
    rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
        Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    have h1 : (∫ z : E2, ‖(um m : E2 → ℂ) z‖ ^ 2) = ∫ z : E2, ‖kmFun m z‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(kmS m).coeFn_toLp 2 (volume : Measure E2)] with z hz
      unfold um
      rw [hz]
      rfl
    have h2 : (∫ z : E2, ‖(ΦS.toLp 2 (volume : Measure E2) : E2 → ℂ) z‖ ^ 2) =
        ∫ z : E2, ‖ΦFun z‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ΦS.coeFn_toLp 2 (volume : Measure E2)] with z hz
      rw [hz]
      rfl
    rw [h1, h2]
    have h3 : (∫ z : E2, ‖kmFun m z‖ ^ 2) =
        wSeq m ^ 4 * ∫ z : E2, ‖ΦFun (LSeq m • (z - zCenter m))‖ ^ 2 := by
      rw [← integral_const_mul]
      congr 1; ext z
      simp only [kmFun, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos (wSeq_pos m) 2), mul_pow]
      ring
    rw [h3]
    have hshift : (∫ z : E2, ‖ΦFun (LSeq m • (z - zCenter m))‖ ^ 2) =
        ∫ u : E2, ‖ΦFun (LSeq m • u)‖ ^ 2 :=
      MeasureTheory.integral_sub_right_eq_self (fun u => ‖ΦFun (LSeq m • u)‖ ^ 2) (zCenter m)
    rw [hshift]
    have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E2))
      (fun y : E2 => ‖ΦFun y‖ ^ 2) (LSeq m) (hR := (LSeq_pos m).le)
    rw [finrank_E2] at hscale
    rw [hscale]
    simp only [smul_eq_mul]
    ring
  have hnorm : ‖um m‖ = wSeq m ^ 2 * (LSeq m)⁻¹ * ‖ΦS.toLp 2 (volume : Measure E2)‖ := by
    have hpos : 0 ≤ wSeq m ^ 2 * (LSeq m)⁻¹ * ‖ΦS.toLp 2 (volume : Measure E2)‖ :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (LSeq_pos m).le)) (norm_nonneg _)
    nlinarith [norm_nonneg (um m), sq_nonneg (‖um m‖ - wSeq m ^ 2 * (LSeq m)⁻¹ * ‖ΦS.toLp 2 (volume : Measure E2)‖)]
  rw [hnorm]
  gcongr
  unfold wSeq LSeq
  rw [← inv_pow]
  have h1 : ((4 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (4 * m) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1; omega
  rw [h1]
  have h2 : (2 : ℝ) ^ (4 * m) * (2 : ℝ)⁻¹ ^ (20 * (m + 1)) = (2 : ℝ)⁻¹ ^ (16 * m + 20) := by
    rw [inv_pow, inv_pow]
    rw [show (2 : ℝ) ^ (20 * (m + 1)) = (2 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (16 * m + 20) by
      rw [← pow_add]; congr 1; omega]
    field_simp
  rw [h2]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma norm_wm_le (m : ℕ) :
    ‖wm m‖ ≤ (2 : ℝ)⁻¹ ^ m * ‖(SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 ΦS)).toLp 2 (volume : Measure E2)‖ := by
  set CΦ := ‖(SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 ΦS)).toLp 2 (volume : Measure E2)‖
  have hsq : ‖wm m‖ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ m * CΦ) ^ 2 := by
    unfold wm
    rw [norm_Lp2_eq_sqrt_integral, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    have hCsq : CΦ ^ 2 = ∫ η : E2, (weightFun η) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2 := by
      rw [show CΦ = ‖(SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 ΦS)).toLp 2 (volume : Measure E2)‖ from rfl]
      rw [norm_Lp2_eq_sqrt_integral, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
      refine integral_congr_ae ?_
      filter_upwards [(SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 ΦS)).coeFn_toLp 2 (volume : Measure E2)] with η hη
      rw [hη, SchwartzMap.smulLeftCLM_apply_apply weightFun_hasTemperateGrowth]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hLhs : (∫ ξ : E2, ‖((SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 (kmS m))).toLp 2 (volume : Measure E2) : E2 → ℂ) ξ‖ ^ 2) =
        ∫ ξ : E2, (weightFun ξ) ^ 2 * ‖(𝓕 (kmS m)) ξ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 (kmS m))).coeFn_toLp 2 (volume : Measure E2)] with ξ hξ
      rw [hξ, SchwartzMap.smulLeftCLM_apply_apply weightFun_hasTemperateGrowth]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hLhs, mul_pow, hCsq]
    have hsub : (∫ ξ : E2, (weightFun ξ) ^ 2 * ‖(𝓕 (kmS m)) ξ‖ ^ 2) =
        wSeq m ^ 4 * (LSeq m ^ 4)⁻¹ *
          ∫ ξ : E2, (weightFun ξ) ^ 2 * ‖(𝓕 ΦS) ((LSeq m)⁻¹ • ξ)‖ ^ 2 := by
      rw [← integral_const_mul]
      congr 1; ext ξ
      rw [norm_fourier_kmS]
      ring
    rw [hsub]
    have hchg := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E2))
      (fun η : E2 => (weightFun (LSeq m • η)) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2) (LSeq m)⁻¹
      (hR := inv_nonneg.mpr (LSeq_pos m).le)
    rw [finrank_E2, inv_pow, inv_inv] at hchg
    have hchg' : (∫ ξ : E2, (weightFun ξ) ^ 2 * ‖(𝓕 ΦS) ((LSeq m)⁻¹ • ξ)‖ ^ 2) =
        LSeq m ^ 2 * ∫ η : E2, (weightFun (LSeq m • η)) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2 := by
      rw [← smul_eq_mul, ← hchg]
      congr 1; ext ξ
      rw [smul_inv_smul₀ (LSeq_pos m).ne']
    rw [hchg']
    have hwt : ∀ η : E2, (weightFun (LSeq m • η)) ^ 2 ≤
        (LSeq m) ^ (3 / 2 : ℝ) * (weightFun η) ^ 2 := by
      intro η
      unfold weightFun
      have hsq1 : ((1 + ‖LSeq m • η‖ ^ 2) ^ ((3 / 4 : ℝ) / 2)) ^ 2 =
          (1 + ‖LSeq m • η‖ ^ 2) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hsq2 : ((1 + ‖η‖ ^ 2) ^ ((3 / 4 : ℝ) / 2)) ^ 2 =
          (1 + ‖η‖ ^ 2) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hsq1, hsq2]
      have hle : 1 + ‖LSeq m • η‖ ^ 2 ≤ (LSeq m) ^ 2 * (1 + ‖η‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (LSeq_pos m), mul_pow]
        have h1 : 1 ≤ (LSeq m) ^ 2 := one_le_pow₀ (LSeq_ge_one m)
        nlinarith
      calc (1 + ‖LSeq m • η‖ ^ 2) ^ (3 / 4 : ℝ)
          ≤ ((LSeq m) ^ 2 * (1 + ‖η‖ ^ 2)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = ((LSeq m) ^ 2) ^ (3 / 4 : ℝ) * (1 + ‖η‖ ^ 2) ^ (3 / 4 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (LSeq m) ^ (3 / 2 : ℝ) * (1 + ‖η‖ ^ 2) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (LSeq m) 2, ← Real.rpow_mul (LSeq_pos m).le]
            norm_num
    have hintΦ : Integrable (fun η : E2 => (weightFun η) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2) := by
      have hmem := (SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 ΦS)).memLp 2 (volume : Measure E2)
      have hint := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      refine hint.congr ?_
      filter_upwards with η
      simp only [SchwartzMap.smulLeftCLM_apply_apply weightFun_hasTemperateGrowth,
        ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hint_le : (∫ η : E2, (weightFun (LSeq m • η)) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2) ≤
        (LSeq m) ^ (3 / 2 : ℝ) * ∫ η : E2, (weightFun η) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg ?_ (hintΦ.const_mul _) ?_
      · exact ae_of_all _ (fun η => by positivity)
      · exact ae_of_all _ (fun η => by
          dsimp only
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hwt η) (sq_nonneg _))
    have hcoeff : wSeq m ^ 4 * (LSeq m ^ 4)⁻¹ * LSeq m ^ 2 * (LSeq m) ^ (3 / 2 : ℝ) ≤
        ((2 : ℝ)⁻¹ ^ m) ^ 2 := by
      have hLpow : (LSeq m) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (30 * (m + 1)) := by
        unfold LSeq
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have : (20 * (m + 1) : ℕ) * (3 / 2 : ℝ) = ((30 * (m + 1) : ℕ) : ℝ) := by
          push_cast; ring
        rw [this, Real.rpow_natCast]
      rw [hLpow]
      unfold wSeq LSeq
      have hw4 : ((4 : ℝ) ^ m) ^ 4 = (2 : ℝ) ^ (8 * m) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        congr 1; omega
      rw [hw4]
      have hcalc : (2 : ℝ) ^ (8 * m) * (((2 : ℝ) ^ (20 * (m + 1))) ^ 4)⁻¹ *
          ((2 : ℝ) ^ (20 * (m + 1))) ^ 2 * (2 : ℝ) ^ (30 * (m + 1)) =
          (2 : ℝ)⁻¹ ^ (2 * m + 10) := by
        rw [← pow_mul, ← pow_mul, inv_pow]
        have h1 : (2 : ℝ) ^ (20 * (m + 1) * 4) =
            (2 : ℝ) ^ (8 * m) * (2 : ℝ) ^ (20 * (m + 1) * 2) * (2 : ℝ) ^ (30 * (m + 1)) *
            (2 : ℝ) ^ (2 * m + 10) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
        rw [h1]
        field_simp
      rw [hcalc, ← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hnn_int : 0 ≤ ∫ η : E2, (weightFun η) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2 :=
      integral_nonneg (fun _ => by positivity)
    calc wSeq m ^ 4 * (LSeq m ^ 4)⁻¹ *
          (LSeq m ^ 2 * ∫ η : E2, (weightFun (LSeq m • η)) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2)
        ≤ wSeq m ^ 4 * (LSeq m ^ 4)⁻¹ *
          (LSeq m ^ 2 * ((LSeq m) ^ (3 / 2 : ℝ) * ∫ η : E2, (weightFun η) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2)) := by
          gcongr
      _ = (wSeq m ^ 4 * (LSeq m ^ 4)⁻¹ * LSeq m ^ 2 * (LSeq m) ^ (3 / 2 : ℝ)) *
          ∫ η : E2, (weightFun η) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2 := by ring
      _ ≤ ((2 : ℝ)⁻¹ ^ m) ^ 2 * ∫ η : E2, (weightFun η) ^ 2 * ‖(𝓕 ΦS) η‖ ^ 2 := by
          gcongr
  have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ m * CΦ := by positivity
  nlinarith [norm_nonneg (wm m)]

lemma summable_um : Summable um := by
  refine Summable.of_norm_bounded (g := fun m => (2 : ℝ)⁻¹ ^ m * ‖ΦS.toLp 2 (volume : Measure E2)‖) ?_ norm_um_le
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

lemma summable_wm : Summable wm := by
  refine Summable.of_norm_bounded
    (g := fun m => (2 : ℝ)⁻¹ ^ m * ‖(SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 ΦS)).toLp 2 (volume : Measure E2)‖)
    ?_ norm_wm_le
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

lemma coeFn_sum_range {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (f : ℕ → Lp ℂ 2 μ) (N : ℕ) :
    ∀ᵐ x ∂μ, ((∑ m ∈ Finset.range N, f m : Lp ℂ 2 μ) : E → ℂ) x =
      ∑ m ∈ Finset.range N, (f m : E → ℂ) x := by
  induction N with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simpa using hx
  | succ N ih =>
    filter_upwards [ih, Lp.coeFn_add (∑ m ∈ Finset.range N, f m) (f N)] with x hx1 hx2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hx1]
    exact hx2

lemma memLocalSobolevTwo_kernel :
    MemLocalSobolevTwo (productDomain (Set.univ : Set E1)) (3 / 4)
      (fun z => scalarKernel H.{u} ⟨(splitCoordinates z.val).1, z.property.1⟩
        ⟨(splitCoordinates z.val).2, z.property.2⟩) := by
  let g : Lp ℂ 2 (volume : Measure E2) := ∑' m, um m
  let w : Lp ℂ 2 (volume : Measure E2) := ∑' m, wm m
  have hsob : MemWholeSobolevTwo (3 / 4) g := by
    change Integrable (fun ξ : E2 =>
      Real.rpow (1 + ‖ξ‖ ^ (2 : ℕ)) (3 / 4) *
        ‖(Lp.fourierTransformₗᵢ E2 ℂ g) ξ‖ ^ (2 : ℕ)) volume
    let Fclm : Lp ℂ 2 (volume : Measure E2) →L[ℂ] Lp ℂ 2 (volume : Measure E2) :=
      (Lp.fourierTransformₗᵢ E2 ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    have hF_g : Lp.fourierTransformₗᵢ E2 ℂ g = ∑' m, Lp.fourierTransformₗᵢ E2 ℂ (um m) := by
      exact Fclm.map_tsum summable_um
    have hsum_F : Summable (fun m => Lp.fourierTransformₗᵢ E2 ℂ (um m)) :=
      Fclm.summable summable_um
    have htend_F : Tendsto (fun N => ∑ m ∈ Finset.range N, Lp.fourierTransformₗᵢ E2 ℂ (um m))
        atTop (𝓝 (Lp.fourierTransformₗᵢ E2 ℂ g)) := by
      rw [hF_g]
      exact hsum_F.hasSum.tendsto_sum_nat
    have htend_w : Tendsto (fun N => ∑ m ∈ Finset.range N, wm m) atTop (𝓝 w) :=
      summable_wm.hasSum.tendsto_sum_nat
    obtain ⟨φ1, hφ1_mono, hφ1_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp htend_F).exists_seq_tendsto_ae
    obtain ⟨φ2, hφ2_mono, hφ2_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (htend_w.comp hφ1_mono.tendsto_atTop)).exists_seq_tendsto_ae
    have hterm_w : ∀ᵐ ξ ∂(volume : Measure E2), ∀ m : ℕ,
        (wm m : E2 → ℂ) ξ = weightFun ξ • ((Lp.fourierTransformₗᵢ E2 ℂ (um m) : E2 → ℂ) ξ) := by
      rw [ae_all_iff]
      intro m
      have hF_um : Lp.fourierTransformₗᵢ E2 ℂ (um m) = (𝓕 (kmS m)).toLp 2 := by
        exact SchwartzMap.toLp_fourier_eq (kmS m)
      rw [hF_um]
      filter_upwards [(SchwartzMap.smulLeftCLM ℂ weightFun (𝓕 (kmS m))).coeFn_toLp 2 (volume : Measure E2),
        (𝓕 (kmS m)).coeFn_toLp 2 (volume : Measure E2)] with ξ hξ1 hξ2
      rw [show (wm m : E2 → ℂ) ξ = _ from hξ1, hξ2,
        SchwartzMap.smulLeftCLM_apply_apply weightFun_hasTemperateGrowth]
    have hfin_w : ∀ᵐ ξ ∂(volume : Measure E2), ∀ N : ℕ,
        ((∑ m ∈ Finset.range N, wm m : Lp ℂ 2 (volume : Measure E2)) : E2 → ℂ) ξ =
        weightFun ξ • ((∑ m ∈ Finset.range N, Lp.fourierTransformₗᵢ E2 ℂ (um m) : Lp ℂ 2 (volume : Measure E2)) : E2 → ℂ) ξ := by
      rw [ae_all_iff]
      intro N
      filter_upwards [coeFn_sum_range wm N,
        coeFn_sum_range (fun m => Lp.fourierTransformₗᵢ E2 ℂ (um m)) N,
        hterm_w] with ξ h1 h2 h3
      rw [h1, h2, Finset.smul_sum]
      exact Finset.sum_congr rfl (fun m _ => h3 m)
    have hae_w : ∀ᵐ ξ ∂(volume : Measure E2),
        (w : E2 → ℂ) ξ = weightFun ξ • ((Lp.fourierTransformₗᵢ E2 ℂ g : E2 → ℂ) ξ) := by
      filter_upwards [hφ1_ae, hφ2_ae, hfin_w] with ξ h1 h2 hfin
      have h1' : Tendsto (fun n => weightFun ξ •
          ((∑ m ∈ Finset.range (φ1 (φ2 n)), Lp.fourierTransformₗᵢ E2 ℂ (um m) : Lp ℂ 2 (volume : Measure E2)) : E2 → ℂ) ξ)
          atTop (𝓝 (weightFun ξ • ((Lp.fourierTransformₗᵢ E2 ℂ g : E2 → ℂ) ξ))) :=
        (h1.comp hφ2_mono.tendsto_atTop).const_smul (weightFun ξ)
      have h2' : Tendsto (fun n => weightFun ξ •
          ((∑ m ∈ Finset.range (φ1 (φ2 n)), Lp.fourierTransformₗᵢ E2 ℂ (um m) : Lp ℂ 2 (volume : Measure E2)) : E2 → ℂ) ξ)
          atTop (𝓝 ((w : E2 → ℂ) ξ)) :=
        h2.congr (fun n => hfin (φ1 (φ2 n)))
      exact tendsto_nhds_unique h2' h1'
    have hint_w : Integrable (fun ξ : E2 => ‖(w : E2 → ℂ) ξ‖ ^ (2 : ℕ)) volume := by
      have hmem := Lp.memLp w
      have hint := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hint
    refine hint_w.congr ?_
    filter_upwards [hae_w] with ξ hξ
    rw [hξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold weightFun
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hae : ∀ᵐ z ∂(volume : Measure E2),
      g z = Complex.ofReal (scalarKernel H.{u} ⟨(splitCoordinates z).1, Set.mem_univ _⟩
        ⟨(splitCoordinates z).2, Set.mem_univ _⟩) := by
    have htend : Tendsto (fun N => ∑ m ∈ Finset.range N, um m) atTop (𝓝 g) :=
      summable_um.hasSum.tendsto_sum_nat
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
    have hterm : ∀ᵐ z ∂(volume : Measure E2), ∀ m : ℕ, (um m : E2 → ℂ) z = kmFun m z := by
      rw [ae_all_iff]
      intro m
      filter_upwards [(kmS m).coeFn_toLp 2 (volume : Measure E2)] with z hz
      simpa [um, kmS] using hz
    have hfin : ∀ᵐ z ∂(volume : Measure E2), ∀ N : ℕ,
        ((∑ m ∈ Finset.range N, um m : Lp ℂ 2 (volume : Measure E2)) : E2 → ℂ) z =
        ∑ m ∈ Finset.range N, kmFun m z := by
      rw [ae_all_iff]
      intro N
      filter_upwards [coeFn_sum_range um N, hterm] with z hz1 hz2
      rw [hz1]
      exact Finset.sum_congr rfl (fun m _ => hz2 m)
    filter_upwards [hφ_ae, hfin] with z hz_lim hz_fin
    have hpt : Tendsto (fun n => ∑ m ∈ Finset.range (φ n), kmFun m z) atTop
        (𝓝 (Complex.ofReal (scalarKernel H.{u} ⟨(splitCoordinates z).1, Set.mem_univ _⟩
          ⟨(splitCoordinates z).2, Set.mem_univ _⟩))) := by
      rw [scalarKernel_eq_tsum]
      have hconv : Tendsto (fun N => ∑ m ∈ Finset.range N, kmFun m z) atTop
          (𝓝 (Complex.ofReal (∑' m : ℕ, (wSeq m) ^ 2 * ψE1 m (splitCoordinates z).1 * ψE1 m (splitCoordinates z).2))) := by
        by_cases hx : ∃ m, ψE1 m (splitCoordinates z).1 ≠ 0
        · rcases hx with ⟨m, hm⟩
          rw [tsum_eq_single m (fun k hkm => by rw [ψE1_eq_zero_of_ne (Ne.symm hkm) hm]; ring)]
          refine tendsto_atTop_of_eventually_const (i₀ := m + 1) (fun N hN => ?_)
          rw [Finset.sum_eq_single m]
          · exact kmFun_eq m z
          · intro k _ hkm
            rw [kmFun_eq, ψE1_eq_zero_of_ne (Ne.symm hkm) hm]
            simp
          · intro hm_not
            exact absurd (Finset.mem_range.mpr (by omega)) hm_not
        · push_neg at hx
          simp only [hx, mul_zero, zero_mul, tsum_zero, Complex.ofReal_zero]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) (fun N _ => ?_)
          exact Finset.sum_eq_zero (fun k _ => by rw [kmFun_eq, hx k]; simp)
      exact hconv.comp hφ_mono.tendsto_atTop
    have hlim' : Tendsto (fun n => ∑ m ∈ Finset.range (φ n), kmFun m z) atTop (𝓝 (g z)) := by
      refine hz_lim.congr (fun n => hz_fin (φ n))
    exact tendsto_nhds_unique hlim' hpt
  intro a r _ _
  refine ⟨g, hsob, ?_⟩
  filter_upwards [ae_restrict_of_ae hae] with z hz _
  exact hz

-- Part B: Counterexample function f0 ∈ H not in MemLocalSobolevTwo Set.univ (3/4)

noncomputable def aSeq (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ m

lemma memℓp_aSeq : Memℓp (fun k : ULift.{u} ℕ => aSeq k.down) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h : (fun k : ULift.{u} ℕ => ‖aSeq k.down‖ ^ (2 : ℝ≥0∞).toReal) =
      fun k : ULift.{u} ℕ => (4 : ℝ)⁻¹ ^ k.down := by
    ext ⟨m⟩
    simp only [ENNReal.toReal_ofNat, aSeq, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m), Real.rpow_two]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h]
  exact (Equiv.ulift.summable_iff (f := fun m : ℕ => (4 : ℝ)⁻¹ ^ m)).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

noncomputable def f0 : H.{u} := ofL2 ⟨fun k : ULift.{u} ℕ => aSeq k.down, memℓp_aSeq⟩

lemma ψE1_contDiff (m : ℕ) : ContDiff ℝ ∞ (fun x : E1 => Complex.ofReal (ψE1 m x)) := by
  unfold ψE1 ψm
  have hproj : ContDiff ℝ ∞ (fun x : E1 => x.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff
  exact Complex.ofRealCLM.contDiff.comp (ψ_contDiff.comp (contDiff_const.mul (hproj.sub contDiff_const)))

lemma ψE1_hasCompactSupport (m : ℕ) : HasCompactSupport (fun x : E1 => Complex.ofReal (ψE1 m x)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E1) 1) ?_
  intro x hx
  have hne : ψE1 m x ≠ 0 := by
    intro h0; apply hx; simp [h0]
  exact Metric.ball_subset_closedBall (mem_ball_of_ψE1_ne_zero hne)

noncomputable def φmS (m : ℕ) : 𝓢(E1, ℂ) :=
  (ψE1_hasCompactSupport m).toSchwartzMap (ψE1_contDiff m)

lemma integral_ψE1_sq_pos : 0 < ∫ x : E1, (ψ (x.ofLp 0)) ^ 2 := by
  have hcont : Continuous (fun x : E1 => (ψ (x.ofLp 0)) ^ 2) := by
    have hproj : Continuous (fun x : E1 => x.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous
    exact (ψ_contDiff.continuous.comp hproj).pow 2
  have hsupp : HasCompactSupport (fun x : E1 => (ψ (x.ofLp 0)) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E1) 1) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hne : ψ (x.ofLp 0) ≠ 0 := by
      intro h0; apply hx; simp [h0]
    have hnorm : ‖x‖ = |x.ofLp 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm]
    exact (abs_lt_one_of_ψ_ne_zero hne).le
  have hint : Integrable (fun x : E1 => (ψ (x.ofLp 0)) ^ 2) :=
    hcont.integrable_of_hasCompactSupport hsupp
  refine MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint |>.mpr ?_
  have hopen : IsOpen (Function.support (fun x : E1 => (ψ (x.ofLp 0)) ^ 2)) :=
    hcont.isOpen_support
  have hne : (Function.support (fun x : E1 => (ψ (x.ofLp 0)) ^ 2)).Nonempty :=
    ⟨0, by simp [ψ_zero]⟩
  exact hopen.measure_pos volume hne

lemma not_memLocalSobolevTwo_f0 :
    ¬ MemLocalSobolevTwo (Set.univ : Set E1) (3 / 4) (fun x => f0.{u} x) := by
  intro hloc
  obtain ⟨g, hsob, hae⟩ := hloc (0 : E1) 1 (by norm_num) (Set.subset_univ _)
  set ghat : Lp ℂ 2 (volume : Measure E1) := Lp.fourierTransformₗᵢ E1 ℂ g
  have hghat_int : Integrable (fun ξ : E1 => (ghat : E1 → ℂ) ξ) volume := by
    have hneg : Integrable (fun ξ : E1 => (1 + ‖ξ‖ ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
      have hdim : Module.finrank ℝ E1 < 2 * (3 / 4 : ℝ) := by
        rw [finrank_E1]; norm_num
      have hraw := integrable_rpow_neg_one_add_norm_sq (E := E1) (μ := (volume : Measure E1)) hdim
      simpa [show -(2 * (3 / 4 : ℝ)) / 2 = -(3 / 4 : ℝ) by norm_num] using hraw
    have hdom : Integrable (fun ξ : E1 =>
        (1 + ‖ξ‖ ^ 2) ^ (-(3 / 4 : ℝ)) +
          Real.rpow (1 + ‖ξ‖ ^ (2 : ℕ)) (3 / 4) * ‖(ghat : E1 → ℂ) ξ‖ ^ (2 : ℕ)) volume :=
      hneg.add hsob
    refine Integrable.mono' hdom (Lp.aestronglyMeasurable ghat) (ae_of_all _ (fun ξ => ?_))
    set a : ℝ := (1 + ‖ξ‖ ^ 2) ^ (-(3 / 4 : ℝ) / 2)
    set b : ℝ := (1 + ‖ξ‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) * ‖(ghat : E1 → ℂ) ξ‖
    have hab : a * b = ‖(ghat : E1 → ℂ) ξ‖ := by
      have hprod : a * (1 + ‖ξ‖ ^ 2) ^ ((3 / 4 : ℝ) / 2) = 1 := by
        dsimp only [a]
        rw [← Real.rpow_add (by positivity)]
        norm_num
      dsimp only [b]
      rw [← mul_assoc, hprod, one_mul]
    have ha2 : a ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (-(3 / 4 : ℝ)) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hb2 : b ^ 2 = Real.rpow (1 + ‖ξ‖ ^ (2 : ℕ)) (3 / 4) * ‖(ghat : E1 → ℂ) ξ‖ ^ (2 : ℕ) := by
      dsimp only [b]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    nlinarith [sq_nonneg (a - b)]
  let I2 : ℝ := ∫ x : E1, (ψ (x.ofLp 0)) ^ 2
  let I1 : ℝ := ∫ x : E1, ψ (x.ofLp 0)
  let M : ℝ := ∫ ξ : E1, ‖(ghat : E1 → ℂ) ξ‖
  have hbound : ∀ m : ℕ, (2 : ℝ) ^ m * I2 ≤ I1 * M := by
    intro m
    have hpl : inner ℂ ((φmS m).toLp 2 (volume : Measure E1)) g =
        inner ℂ ((𝓕 (φmS m)).toLp 2 (volume : Measure E1)) ghat := by
      have h1 := Lp.inner_fourier_eq ((φmS m).toLp 2 (volume : Measure E1)) g
      rw [SchwartzMap.toLp_fourier_eq] at h1
      exact h1.symm
    have hlhs : inner ℂ ((φmS m).toLp 2 (volume : Measure E1)) g =
        Complex.ofReal ((2 : ℝ) ^ m * (LSeq m)⁻¹ * I2) := by
      rw [L2.inner_def]
      have h1 : (∫ x : E1, inner ℂ (((φmS m).toLp 2 (volume : Measure E1) : E1 → ℂ) x) ((g : E1 → ℂ) x)) =
          ∫ x : E1, Complex.ofReal (aSeq m * wSeq m * (ψE1 m x) ^ 2) := by
        refine integral_congr_ae ?_
        have hball : ∀ᵐ x ∂(volume : Measure E1), x ∈ Metric.ball (0 : E1) 1 →
            (g : E1 → ℂ) x = Complex.ofReal (evalAt x f0.{u}) := by
          rw [← ae_restrict_iff' measurableSet_ball]
          filter_upwards [hae] with x hx
          have hx' : (g : E1 → ℂ) x = Complex.ofReal (f0.{u} ⟨x, Set.mem_univ x⟩) :=
            hx (Set.mem_univ x)
          rwa [coe_H_apply] at hx'
        filter_upwards [(φmS m).coeFn_toLp 2 (volume : Measure E1), hball] with x hφ hx
        rw [hφ]
        by_cases hψ : ψE1 m x = 0
        · simp [φmS, hψ]
        · have hmem := mem_ball_of_ψE1_ne_zero hψ
          rw [hx hmem, evalAt_eq_single hψ f0.{u}]
          change inner ℂ ((ψE1 m x : ℂ)) (((aSeq m * (wSeq m * ψE1 m x) : ℝ) : ℂ)) = _
          rw [RCLike.inner_apply, Complex.conj_ofReal]
          push_cast
          ring
      rw [h1, integral_complex_ofReal]
      congr 1
      have haw : aSeq m * wSeq m = (2 : ℝ) ^ m := by
        unfold aSeq wSeq
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, inv_pow]
        rw [show 2 * m = m + m by omega, pow_add]
        field_simp
      rw [haw, integral_const_mul]
      have hshift : (∫ x : E1, (ψE1 m x) ^ 2) = (LSeq m)⁻¹ * I2 := by
        let xCenter : E1 := WithLp.toLp 2 (fun _ : Fin 1 => cSeq m)
        have hsub : (∫ x : E1, (ψE1 m x) ^ 2) =
            ∫ u : E1, (ψ ((LSeq m • u).ofLp 0)) ^ 2 := by
          have := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure E1))
            (fun u : E1 => (ψ ((LSeq m • u).ofLp 0)) ^ 2) xCenter
          rw [← this]
          rfl
        rw [hsub]
        have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E1))
          (fun y : E1 => (ψ (y.ofLp 0)) ^ 2) (LSeq m) (hR := (LSeq_pos m).le)
        rw [finrank_E1, pow_one] at hsc
        simpa [I2, smul_eq_mul] using hsc
      rw [hshift]
      ring
    have hrhs_norm : ‖inner ℂ ((𝓕 (φmS m)).toLp 2 (volume : Measure E1)) ghat‖ ≤
        (LSeq m)⁻¹ * I1 * M := by
      rw [L2.inner_def]
      have hcongr : (∫ ξ : E1, inner ℂ (((𝓕 (φmS m)).toLp 2 (volume : Measure E1) : E1 → ℂ) ξ) ((ghat : E1 → ℂ) ξ)) =
          ∫ ξ : E1, inner ℂ ((𝓕 (φmS m)) ξ) ((ghat : E1 → ℂ) ξ) := by
        refine integral_congr_ae ?_
        filter_upwards [(𝓕 (φmS m)).coeFn_toLp 2 (volume : Measure E1)] with ξ hξ
        rw [hξ]
      rw [hcongr]
      have hfourier_le : ∀ ξ : E1, ‖(𝓕 (φmS m)) ξ‖ ≤ (LSeq m)⁻¹ * I1 := by
        intro ξ
        rw [SchwartzMap.fourier_coe, Real.fourier_eq]
        calc ‖∫ x : E1, Real.fourierChar (-inner ℝ x ξ) • (φmS m : E1 → ℂ) x‖
            ≤ ∫ x : E1, ‖Real.fourierChar (-inner ℝ x ξ) • (φmS m : E1 → ℂ) x‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ x : E1, ψE1 m x := by
              congr 1; ext x
              simp [φmS, norm_smul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (ψE1_nonneg m x)]
          _ = (LSeq m)⁻¹ * I1 := by
              let xCenter : E1 := WithLp.toLp 2 (fun _ : Fin 1 => cSeq m)
              have hsub : (∫ x : E1, ψE1 m x) = ∫ u : E1, ψ ((LSeq m • u).ofLp 0) := by
                have := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure E1))
                  (fun u : E1 => ψ ((LSeq m • u).ofLp 0)) xCenter
                rw [← this]
                rfl
              rw [hsub]
              have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E1))
                (fun y : E1 => ψ (y.ofLp 0)) (LSeq m) (hR := (LSeq_pos m).le)
              rw [finrank_E1, pow_one] at hsc
              simpa [I1, smul_eq_mul] using hsc
      calc ‖∫ ξ : E1, inner ℂ ((𝓕 (φmS m)) ξ) ((ghat : E1 → ℂ) ξ)‖
          ≤ ∫ ξ : E1, ‖inner ℂ ((𝓕 (φmS m)) ξ) ((ghat : E1 → ℂ) ξ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ξ : E1, ((LSeq m)⁻¹ * I1) * ‖(ghat : E1 → ℂ) ξ‖ := by
            refine integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
              (hghat_int.norm.const_mul _) (ae_of_all _ (fun ξ => ?_))
            calc ‖inner ℂ ((𝓕 (φmS m)) ξ) ((ghat : E1 → ℂ) ξ)‖
                ≤ ‖(𝓕 (φmS m)) ξ‖ * ‖(ghat : E1 → ℂ) ξ‖ := norm_inner_le_norm _ _
              _ ≤ ((LSeq m)⁻¹ * I1) * ‖(ghat : E1 → ℂ) ξ‖ :=
                mul_le_mul_of_nonneg_right (hfourier_le ξ) (norm_nonneg _)
        _ = (LSeq m)⁻¹ * I1 * M := by
            rw [integral_const_mul]
    have hnorm_eq : ‖inner ℂ ((φmS m).toLp 2 (volume : Measure E1)) g‖ =
        (2 : ℝ) ^ m * (LSeq m)⁻¹ * I2 := by
      have hI2 : 0 ≤ I2 := integral_nonneg (fun _ => sq_nonneg _)
      have hpre : 0 ≤ (2 : ℝ) ^ m * (LSeq m)⁻¹ :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (LSeq_pos m).le)
      rw [hlhs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpre hI2)]
    rw [hpl] at hnorm_eq
    have hineq : (2 : ℝ) ^ m * (LSeq m)⁻¹ * I2 ≤ (LSeq m)⁻¹ * I1 * M := by
      linarith
    have hLpos : 0 < (LSeq m)⁻¹ := inv_pos.mpr (LSeq_pos m)
    nlinarith
  have hI2pos : 0 < I2 := integral_ψE1_sq_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (I1 * M / I2)
  have h1 := hbound m
  have h2 : (m : ℝ) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self (n := m)
  have h3 : I1 * M / I2 < (2 : ℝ) ^ m := lt_trans hm h2
  have h4 : I1 * M < (2 : ℝ) ^ m * I2 := (div_lt_iff₀ hI2pos).mp h3
  linarith

end OMA.P_mo_501386

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501386.main) := by
  intro hmain
  have hiff := hmain 1 (Set.univ : Set OMA.P_mo_501386.E1) isOpen_univ
    OMA.P_mo_501386.H (3 / 4) (by norm_num)
  have hAll := hiff.mpr OMA.P_mo_501386.memLocalSobolevTwo_kernel
  exact OMA.P_mo_501386.not_memLocalSobolevTwo_f0 (hAll OMA.P_mo_501386.f0)
