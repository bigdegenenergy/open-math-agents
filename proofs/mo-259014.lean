import OMAStatements.S_mo_259014

open OMA.S_mo_259014
open MeasureTheory Filter Set
open scoped Topology

namespace OMA.P_mo_259014

lemma smooth_partial {f : E 2 → E 2} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma weak {f : E 2 → E 2} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    HasWeakPartial f i (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  refine ⟨hf.continuous.locallyIntegrable, (smooth_partial hf i).continuous.locallyIntegrable, ?_⟩
  intro φ hφ hs
  have hφ' : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) :=
    (hφ'.smul hf.continuous).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ _).smul_right
  have h2 : Integrable (fun x => φ x • fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    (hφ.continuous.smul (smooth_partial hf i).continuous).integrable_of_hasCompactSupport hs.smul_right
  have h3 : Integrable (fun x => φ x • f x) :=
    (hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hs.smul_right
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h1 h2 h3
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
  rw [h, neg_neg]

lemma bmo_bound {u : E 2 → E 2} {K : ℝ} (hu : ∀ x, ‖u x‖ ≤ K) :
    bmoSeminorm u ≤ ENNReal.ofReal (2 * K) := by
  unfold bmoSeminorm
  refine iSup_le fun x => iSup_le fun r => iSup_le fun hr => ?_
  let μ : Measure (E 2) := volume.restrict (Metric.ball x r)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  letI : NeZero (volume (Metric.ball x r)) := ⟨(Metric.measure_ball_pos volume x hr).ne'⟩
  letI : NeZero μ := Measure.restrict.neZero
  let ν : Measure (E 2) := (μ univ)⁻¹ • μ
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((μ univ)⁻¹ • μ))
  change (⨍⁻ y, ‖u y - ⨍ z, u z ∂μ‖ₑ ∂μ) ≤ _
  have ha : ‖⨍ z, u z ∂μ‖ ≤ K := by
    rw [average_eq']
    simpa [← show ν = (μ univ)⁻¹ • μ from rfl] using
      (norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall hu))
  calc
    _ ≤ ⨍⁻ _y, ENNReal.ofReal (2 * K) ∂μ := by
      apply laverage_mono_ae
      exact Filter.Eventually.of_forall fun y => by
        change ‖u y - ⨍ z, u z ∂μ‖ₑ ≤ _
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by linarith [hu y])
    _ = _ := laverage_const μ _

noncomputable def mag {ι : Type*} [Fintype ι] (F : ι → E 2 → E 2) (x : E 2) : ℝ :=
  Real.sqrt (∑ i, ‖F i x‖ ^ 2)

lemma mag_cont {ι : Type*} [Fintype ι] {F : ι → E 2 → E 2}
    (h : ∀ i, Continuous (F i)) : Continuous (mag F) := by
  unfold mag
  fun_prop

lemma mag_compact {ι : Type*} [Fintype ι] {F : ι → E 2 → E 2}
    (h : ∀ i, HasCompactSupport (F i)) : HasCompactSupport (mag F) := by
  classical
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion h)
  intro x hx
  by_contra hn
  have hz : ∀ i, F i x = 0 := fun i => by
    by_contra hne
    exact hn (mem_iUnion.mpr ⟨i, subset_tsupport _ hne⟩)
  exact hx (by simp [mag, hz])

lemma mag_scale {ι : Type*} [Fintype ι] (F : ι → E 2 → E 2) {t : ℝ} (ht : 0 ≤ t) :
    mag (fun i => t • F i) = t • mag F := by
  funext x
  simp only [mag, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_pow,
    ← Finset.mul_sum, smul_eq_mul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma weak_scale {f : E 2 → E 2} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) (t : ℝ) :
    HasWeakPartial (t • f) i (t • (fun x => fderiv ℝ f x (EuclideanSpace.single i 1))) := by
  change HasWeakPartial (t • f) i (fun x => t • fderiv ℝ f x (EuclideanSpace.single i 1))
  simpa only [fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply] using
    weak (f := t • f) (hf.const_smul t) i

set_option maxHeartbeats 1000000 in
lemma counter (c : ℝ) (u : E 2 → E 2) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hus : HasCompactSupport u)
    (hg0 : fderiv ℝ u 0 (EuclideanSpace.single (0 : Fin 2) 1) = EuclideanSpace.single 0 1)
    (h : ∀ (u : E 2 → E 2) (G : Fin 2 → E 2 → E 2) (H : Fin 2 → Fin 2 → E 2 → E 2),
        LocallyIntegrable u → bmoSeminorm u < ⊤ →
        (∀ i, HasWeakPartial u i (G i)) →
        (∀ i j, HasWeakPartial (G i) j (H i j)) →
        (∀ i j, MemLp (H i j) (ENNReal.ofReal 2)) →
        eLpNorm (fun x => Real.sqrt (∑ i, ‖G i x‖ ^ 2)) (ENNReal.ofReal (2 * 2)) ≤
          ENNReal.ofReal c * bmoSeminorm u *
            eLpNorm (fun x => Real.sqrt (∑ i, ∑ j, ‖H i j x‖ ^ 2)) (ENNReal.ofReal 2)) :
    False := by
  let G : Fin 2 → E 2 → E 2 := fun i x => fderiv ℝ u x (EuclideanSpace.single i 1)
  let H : Fin 2 → Fin 2 → E 2 → E 2 := fun i j x => fderiv ℝ (G i) x (EuclideanSpace.single j 1)
  have hg0' : G 0 0 = EuclideanSpace.single 0 1 := hg0
  let J : Fin 2 × Fin 2 → E 2 → E 2 := fun ij => H ij.1 ij.2
  have hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (G i) := smooth_partial hu
  have hgs : ∀ i, HasCompactSupport (G i) := fun i => hus.fderiv_apply ℝ _
  have hh : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (H i j) := fun i => smooth_partial (hg i)
  have hhs : ∀ i j, HasCompactSupport (H i j) := fun i j => (hgs i).fderiv_apply ℝ _
  obtain ⟨K, hK⟩ := hus.exists_bound_of_continuous hu.continuous
  let L := eLpNorm (mag G) (ENNReal.ofReal (2 * 2)) volume
  let R := eLpNorm (mag J) (ENNReal.ofReal 2) volume
  have hL : L ≠ 0 := by
    intro hz
    have he := (eLpNorm_eq_zero_iff (μ := volume) (mag_cont (F := G) (fun i => (hg i).continuous)).aestronglyMeasurable
      (p := ENNReal.ofReal (2 * 2)) (by norm_num)).mp hz
    have heq := ((mag_cont (F := G) (fun i => (hg i).continuous)).ae_eq_iff_eq volume continuous_zero).mp he
    have he0 := congrFun heq (0 : E 2)
    change Real.sqrt (∑ i, ‖G i 0‖ ^ 2) = 0 at he0
    have hp : 0 < ∑ i, ‖G i 0‖ ^ 2 := by
      rw [Fin.sum_univ_two, hg0']
      simp only [EuclideanSpace.norm_single, norm_one, one_pow]
      positivity
    exact (Real.sqrt_pos.2 hp).ne' he0
  have hR : R < ⊤ := ((mag_cont (F := J) (fun ij => (hh ij.1 ij.2).continuous)).memLp_of_hasCompactSupport
    (μ := volume) (p := ENNReal.ofReal 2) (mag_compact (F := J) (fun ij => hhs ij.1 ij.2))).2
  let A := ENNReal.ofReal c * ENNReal.ofReal (2 * K) * R
  have hA : A ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hR.ne
  obtain ⟨d, hd, hdA⟩ := ENNReal.exists_pos_mul_lt hA hL
  let s := min d 1
  have hs : 0 < s := lt_min hd (by norm_num)
  have hs' : s ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by simp))
  have hsA : s * A < L := (show s * A ≤ d * A by gcongr; exact min_le_left _ _).trans_lt hdA
  let t := s.toReal
  have ht : 0 < t := ENNReal.toReal_pos hs.ne' hs'
  have hts : ENNReal.ofReal t = s := ENNReal.ofReal_toReal hs'
  have hbnd := bmo_bound (u := t • u) (K := t * K) (fun x => by
    simpa [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht] using mul_le_mul_of_nonneg_left (hK x) ht.le)
  have hineq := h (t • u) (fun i => t • G i) (fun i j => t • H i j)
    (hu.continuous.const_smul t).locallyIntegrable (hbnd.trans_lt ENNReal.ofReal_lt_top)
    (fun i => weak_scale hu i t) (fun i j => weak_scale (hg i) j t)
    (fun i j => ((hh i j).continuous.memLp_of_hasCompactSupport (μ := volume) (p := ENNReal.ofReal 2) (hhs i j)).const_smul t)
  have hineq' : eLpNorm (mag (fun i => t • G i)) (ENNReal.ofReal (2 * 2)) volume ≤
    ENNReal.ofReal c * bmoSeminorm (t • u) * eLpNorm (mag (fun ij : Fin 2 × Fin 2 => t • J ij)) (ENNReal.ofReal 2) volume := by
    have heq : mag (fun ij : Fin 2 × Fin 2 => t • J ij) =
        (fun x => Real.sqrt (∑ i, ∑ j, ‖(t • H i j) x‖ ^ 2)) := by
      funext x
      unfold mag
      rw [Fintype.sum_prod_type]
    rw [heq]
    exact hineq
  rw [mag_scale G ht.le, mag_scale J ht.le, eLpNorm_const_smul, eLpNorm_const_smul,
    Real.enorm_eq_ofReal ht.le, hts] at hineq'
  have hbnd' : bmoSeminorm (t • u) ≤ s * ENNReal.ofReal (2 * K) := by
    convert hbnd using 1
    rw [← hts, ← ENNReal.ofReal_mul ht.le]
    congr 1
    ring
  have hle : s * L ≤ s * (s * A) := calc
    _ ≤ ENNReal.ofReal c * bmoSeminorm (t • u) * (s * R) := hineq'
    _ ≤ ENNReal.ofReal c * (s * ENNReal.ofReal (2 * K)) * (s * R) := by gcongr
    _ = _ := by unfold A; ac_rfl
  exact (not_le_of_gt ((ENNReal.mul_lt_mul_iff_right hs.ne' hs').2 hsA)) hle

end OMA.P_mo_259014

open OMA.P_mo_259014

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259014.main) := by
  intro h
  obtain ⟨c, hc, h⟩ := h 2 2 (by decide) (by decide) 2 (by norm_num)
  let b : ContDiffBump (0 : E 2) := ⟨1, 2, by norm_num, by norm_num⟩
  let u : E 2 → E 2 := fun x => b x • x
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := b.contDiff.smul contDiff_id
  have hus : HasCompactSupport u := b.hasCompactSupport.smul_right
  have hu_id : u =ᶠ[𝓝 (0 : E 2)] id := by
    filter_upwards [b.eventuallyEq_one] with x hx
    change b x • x = x
    rw [show b x = 1 from hx, one_smul]
  apply counter c u hu hus _ h
  rw [hu_id.fderiv_eq, fderiv_id]
  rfl
