import OMAStatements.S_mo_363229

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_363229

namespace OMA.P_mo_363229

noncomputable section

lemma isOpen_positiveTime {n : ℕ} : IsOpen (positiveTime n) :=
  isOpen_lt continuous_const continuous_fst

lemma lineDeriv_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} (hg : DifferentiableAt ℝ g x) :
    HasLineDerivAt ℝ g (fderiv ℝ g x v) x v := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
    simpa [zero_smul, add_zero] using hg.hasFDerivAt
  exact h0.comp_hasDerivAt 0 h1

lemma D_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} (hg : DifferentiableAt ℝ g x) :
    D v g x = fderiv ℝ g x v :=
  (lineDeriv_eq_fderiv hg).lineDeriv

lemma contDiff_D_space {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin n) :
    ContDiff ℝ 1 (D (e i) f) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have heq : D (e i) f = fun x => fderiv ℝ f x (e i) := by
    ext x
    exact D_eq_fderiv (hdiff x)
  rw [heq]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma continuous_D2_space {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    Continuous (D (e j) (D (e i) f)) := by
  have h1 : ContDiff ℝ 1 (D (e i) f) := contDiff_D_space hf i
  have hdiff : Differentiable ℝ (D (e i) f) := h1.differentiable (by norm_num)
  have heq : D (e j) (D (e i) f) = fun x => fderiv ℝ (D (e i) f) x (e j) := by
    ext x
    exact D_eq_fderiv (hdiff x)
  rw [heq]
  exact ((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const)

lemma continuous_lap {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (lap f) := by
  unfold lap
  exact continuous_finset_sum _ fun i _ => continuous_D2_space hf i i

lemma D_timeDir_stationary {n : ℕ} (f : Space n → ℝ) (p : Spacetime n) :
    D timeDir (stationary f) p = 0 := by
  have hconst : (fun t : ℝ => stationary f (p + t • timeDir)) = fun _ => f p.2 := by
    ext t
    simp [stationary, timeDir]
  change deriv (fun t : ℝ => stationary f (p + t • timeDir)) 0 = 0
  rw [hconst, deriv_const]

lemma D_spaceDir_stationary {n : ℕ} (f : Space n → ℝ) (i : Fin n) (p : Spacetime n) :
    D (spaceDir i) (stationary f) p = D (e i) f p.2 := by
  have heq : (fun t : ℝ => stationary f (p + t • spaceDir i)) = fun t => f (p.2 + t • e i) := by
    ext t
    simp [stationary, spaceDir]
  change deriv (fun t : ℝ => stationary f (p + t • spaceDir i)) 0 =
    deriv (fun t : ℝ => f (p.2 + t • e i)) 0
  rw [heq]

lemma classicalHeat_stationary {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) :
    ClassicalHeat (stationary f) where
  continuousOn := (hf.continuous.comp continuous_snd).continuousOn
  timeDifferentiable := fun p _ => by
    have hconst : (fun t : ℝ => stationary f (p + t • timeDir)) = fun _ => f p.2 := by
      ext t
      simp [stationary, timeDir]
    change DifferentiableAt ℝ (fun t : ℝ => stationary f (p + t • timeDir)) 0
    rw [hconst]
    exact differentiableAt_const _
  timeContinuous := by
    have h0 : D timeDir (stationary f) = fun _ => 0 := funext (D_timeDir_stationary f)
    rw [h0]
    exact continuousOn_const
  spaceDifferentiable := fun p _ i => by
    have heq : (fun t : ℝ => stationary f (p + t • spaceDir i)) = fun t => f (p.2 + t • e i) := by
      ext t
      simp [stationary, spaceDir]
    change DifferentiableAt ℝ (fun t : ℝ => stationary f (p + t • spaceDir i)) 0
    rw [heq]
    exact (lineDeriv_eq_fderiv (hf.differentiable (by norm_num) p.2)).lineDifferentiableAt
  spaceContinuous := fun i => by
    have heq : D (spaceDir i) (stationary f) = fun p => D (e i) f p.2 :=
      funext (D_spaceDir_stationary f i)
    rw [heq]
    exact ((contDiff_D_space hf i).continuous.comp continuous_snd).continuousOn
  secondDifferentiable := fun p _ i j => by
    have h1 : ContDiff ℝ 1 (D (e i) f) := contDiff_D_space hf i
    have heq : (fun t : ℝ => D (spaceDir i) (stationary f) (p + t • spaceDir j)) =
        fun t => D (e i) f (p.2 + t • e j) := by
      ext t
      rw [D_spaceDir_stationary]
      simp [spaceDir]
    change DifferentiableAt ℝ (fun t : ℝ => D (spaceDir i) (stationary f) (p + t • spaceDir j)) 0
    rw [heq]
    exact (lineDeriv_eq_fderiv (h1.differentiable (by norm_num) p.2)).lineDifferentiableAt
  secondContinuous := fun i j => by
    have heq : D (spaceDir j) (D (spaceDir i) (stationary f)) =
        fun p => D (e j) (D (e i) f) p.2 := by
      ext p
      have hsub : (fun t : ℝ => D (spaceDir i) (stationary f) (p + t • spaceDir j)) =
          fun t => D (e i) f (p.2 + t • e j) := by
        ext t
        rw [D_spaceDir_stationary]
        simp [spaceDir]
      change deriv (fun t : ℝ => D (spaceDir i) (stationary f) (p + t • spaceDir j)) 0 =
        deriv (fun t : ℝ => D (e i) f (p.2 + t • e j)) 0
      rw [hsub]
    rw [heq]
    exact ((continuous_D2_space hf i j).comp continuous_snd).continuousOn

lemma D_eqOn_of_eqOn {n : ℕ} {u v : Spacetime n → ℝ} (dir : Spacetime n)
    (huv : EqOn u v (positiveTime n)) :
    EqOn (D dir u) (D dir v) (positiveTime n) := by
  intro p hp
  have hcont : Continuous (fun t : ℝ => p + t • dir) := by fun_prop
  have hnhds : (fun t : ℝ => p + t • dir) ⁻¹' positiveTime n ∈ 𝓝 (0 : ℝ) := by
    apply hcont.continuousAt.preimage_mem_nhds
    simpa [zero_smul, add_zero] using isOpen_positiveTime.mem_nhds hp
  have hev : (fun t : ℝ => u (p + t • dir)) =ᶠ[𝓝 (0 : ℝ)] fun t => v (p + t • dir) :=
    Filter.mem_of_superset hnhds fun t ht => huv ht
  exact hev.deriv_eq

lemma residual_eq_of_eqOn_stationary {n : ℕ} {f : Space n → ℝ} {u : Spacetime n → ℝ}
    (huv : EqOn u (stationary f) (positiveTime n)) {p : Spacetime n} (hp : p ∈ positiveTime n) :
    OMA.S_mo_363229.residual u p = -lap f p.2 := by
  have ht : D timeDir u p = 0 := by
    rw [D_eqOn_of_eqOn timeDir huv hp, D_timeDir_stationary]
  have hs : spatialLap u p = lap f p.2 := by
    unfold spatialLap lap
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : EqOn (D (spaceDir i) u) (D (spaceDir i) (stationary f)) (positiveTime n) :=
      D_eqOn_of_eqOn (spaceDir i) huv
    rw [D_eqOn_of_eqOn (spaceDir i) h1 hp]
    have hsub : (fun t : ℝ => D (spaceDir i) (stationary f) (p + t • spaceDir i)) =
        fun t => D (e i) f (p.2 + t • e i) := by
      ext t
      rw [D_spaceDir_stationary]
      simp [spaceDir]
    change deriv (fun t : ℝ => D (spaceDir i) (stationary f) (p + t • spaceDir i)) 0 =
      deriv (fun t : ℝ => D (e i) f (p.2 + t • e i)) 0
    rw [hsub]
  simp [OMA.S_mo_363229.residual, ht, hs]

lemma continuousOn_residual {n : ℕ} {u : Spacetime n → ℝ} (hu : ClassicalHeat u) :
    ContinuousOn (OMA.S_mo_363229.residual u) (positiveTime n) := by
  unfold OMA.S_mo_363229.residual spatialLap
  exact hu.timeContinuous.sub (continuousOn_finset_sum _ fun i _ => hu.secondContinuous i i)

lemma cost_eq_zero_iff {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f)
    {u : Spacetime n → ℝ} (hu : ClassicalHeat u) :
    cost f u = 0 ↔ (∀ x, lap f x = 0) ∧ EqOn u (stationary f) (positiveTime n) := by
  constructor
  · intro hcost
    let g : Spacetime n → ℝ := fun p => (OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2
    have hg_cont : ContinuousOn g (positiveTime n) := by
      have h1 := continuousOn_residual hu
      have h2 := hu.continuousOn.sub (hf.continuous.comp continuous_snd).continuousOn
      exact (h1.pow 2).add (h2.pow 2)
    have hmeas : AEMeasurable (fun p => ENNReal.ofReal (g p)) (volume.restrict (positiveTime n)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn hg_cont).aemeasurable
        isOpen_positiveTime.measurableSet
    have hae : (fun p => ENNReal.ofReal (g p)) =ᵐ[volume.restrict (positiveTime n)] 0 :=
      (lintegral_eq_zero_iff' hmeas).mp hcost
    have hzero : ∀ p ∈ positiveTime n, g p = 0 := by
      intro p hp
      by_contra hne
      have hgnn : 0 ≤ g p := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hgpos : 0 < g p := lt_of_le_of_ne hgnn (Ne.symm hne)
      have hcont_at : ContinuousAt g p := hg_cont.continuousAt (isOpen_positiveTime.mem_nhds hp)
      have hU_mem : {q | 0 < g q} ∩ positiveTime n ∈ 𝓝 p :=
        Filter.inter_mem (hcont_at.eventually (Ioi_mem_nhds hgpos))
          (isOpen_positiveTime.mem_nhds hp)
      rcases mem_nhds_iff.mp hU_mem with ⟨V, hV_sub, hV_open, hpV⟩
      have hV_pos : volume V ≠ 0 := hV_open.measure_ne_zero volume ⟨p, hpV⟩
      have hV_sub_bad : V ⊆ {q | ENNReal.ofReal (g q) ≠ 0} ∩ positiveTime n := by
        intro q hq
        have hq' := hV_sub hq
        exact ⟨by simpa [ENNReal.ofReal_eq_zero] using hq'.1, hq'.2⟩
      have hnull : volume.restrict (positiveTime n) {q | ENNReal.ofReal (g q) ≠ 0} = 0 :=
        ae_iff.mp hae
      have hV_le : volume V ≤ volume.restrict (positiveTime n) {q | ENNReal.ofReal (g q) ≠ 0} := by
        rw [Measure.restrict_apply' isOpen_positiveTime.measurableSet]
        exact measure_mono hV_sub_bad
      exact hV_pos (le_antisymm (hV_le.trans hnull.le) zero_le')
    have heq : EqOn u (stationary f) (positiveTime n) := by
      intro p hp
      have hgp := hzero p hp
      have h2 : (u p - f p.2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (OMA.S_mo_363229.residual u p), sq_nonneg (u p - f p.2)]
      have h3 : u p - f p.2 = 0 := sq_eq_zero_iff.mp h2
      exact sub_eq_zero.mp h3
    refine ⟨fun x => ?_, heq⟩
    have hp1 : ((1 : ℝ), x) ∈ positiveTime n := by simp [positiveTime]
    have hgp := hzero ((1 : ℝ), x) hp1
    have h1 : (OMA.S_mo_363229.residual u ((1 : ℝ), x)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (OMA.S_mo_363229.residual u ((1 : ℝ), x)),
        sq_nonneg (u ((1 : ℝ), x) - f x)]
    have hr : OMA.S_mo_363229.residual u ((1 : ℝ), x) = 0 := sq_eq_zero_iff.mp h1
    rw [residual_eq_of_eqOn_stationary heq hp1] at hr
    linarith
  · rintro ⟨hlap, heq⟩
    have h0 : ∀ p ∈ positiveTime n,
        ENNReal.ofReal ((OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2) = 0 := by
      intro p hp
      rw [residual_eq_of_eqOn_stationary heq hp, hlap p.2, heq hp]
      simp [stationary]
    unfold cost
    rw [setLIntegral_congr_fun isOpen_positiveTime.measurableSet h0]
    simp

/-- Degree-4 1D polynomial bump vanishing with its first derivative at a and b. -/
def polyBump (a b s : ℝ) : ℝ := ((s - a) * (b - s)) ^ 2

def polyBump' (a b s : ℝ) : ℝ := 2 * ((s - a) * (b - s)) * (a + b - 2 * s)

def polyBump'' (a b s : ℝ) : ℝ := 2 * (a + b - 2 * s) ^ 2 - 4 * ((s - a) * (b - s))

lemma hasDerivAt_polyBump (a b s : ℝ) :
    HasDerivAt (polyBump a b) (polyBump' a b s) s := by
  have ha : HasDerivAt (fun t : ℝ => t - a) 1 s := (hasDerivAt_id s).sub_const a
  have hb : HasDerivAt (fun t : ℝ => b - t) (-1) s := (hasDerivAt_id s).const_sub b
  have h1 : HasDerivAt (fun t : ℝ => (t - a) * (b - t)) (a + b - 2 * s) s := by
    refine (ha.mul hb).congr_deriv ?_
    ring
  refine (h1.pow 2).congr_deriv ?_
  unfold polyBump'
  ring

lemma hasDerivAt_polyBump' (a b s : ℝ) :
    HasDerivAt (polyBump' a b) (polyBump'' a b s) s := by
  have ha : HasDerivAt (fun t : ℝ => t - a) 1 s := (hasDerivAt_id s).sub_const a
  have hb : HasDerivAt (fun t : ℝ => b - t) (-1) s := (hasDerivAt_id s).const_sub b
  have h1 : HasDerivAt (fun t : ℝ => (t - a) * (b - t)) (a + b - 2 * s) s := by
    refine (ha.mul hb).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun t : ℝ => a + b - 2 * t) (-2) s := by
    refine (((hasDerivAt_id s).const_mul 2).const_sub (a + b)).congr_deriv ?_
    ring
  refine ((h1.const_mul 2).mul h2).congr_deriv ?_
  unfold polyBump''
  ring

lemma polyBump_nonneg (a b s : ℝ) : 0 ≤ polyBump a b s := sq_nonneg _
lemma polyBump_left (a b : ℝ) : polyBump a b a = 0 := by simp [polyBump]
lemma polyBump_right (a b : ℝ) : polyBump a b b = 0 := by simp [polyBump]
lemma polyBump'_left (a b : ℝ) : polyBump' a b a = 0 := by simp [polyBump']
lemma polyBump'_right (a b : ℝ) : polyBump' a b b = 0 := by simp [polyBump']

lemma continuous_polyBump (a b : ℝ) : Continuous (polyBump a b) := by
  unfold polyBump; fun_prop

lemma continuous_polyBump' (a b : ℝ) : Continuous (polyBump' a b) := by
  unfold polyBump'; fun_prop

lemma continuous_polyBump'' (a b : ℝ) : Continuous (polyBump'' a b) := by
  unfold polyBump''; fun_prop

lemma integral_polyBump_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ s in Icc a b, polyBump a b s := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  apply intervalIntegral.integral_pos hab (continuous_polyBump a b).continuousOn
  · intro s _
    exact polyBump_nonneg a b s
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    unfold polyBump
    have hpos : 0 < ((a + b) / 2 - a) * (b - (a + b) / 2) := by
      apply mul_pos <;> linarith
    exact sq_pos_of_pos hpos

lemma interval_ibp_twice {a b : ℝ} {h h' h'' : ℝ → ℝ}
    (hh1 : ∀ s ∈ Set.uIcc a b, HasDerivAt h (h' s) s)
    (hh2 : ∀ s ∈ Set.uIcc a b, HasDerivAt h' (h'' s) s)
    (hc1 : Continuous h') (hc2 : Continuous h'') :
    ∫ s in a..b, h'' s * polyBump a b s = ∫ s in a..b, h s * polyBump'' a b s := by
  have hstep1 : ∫ s in a..b, polyBump a b s * h'' s =
      polyBump a b b * h' b - polyBump a b a * h' a -
        ∫ s in a..b, polyBump' a b s * h' s :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ => hasDerivAt_polyBump a b s) hh2
      ((continuous_polyBump' a b).intervalIntegrable a b) (hc2.intervalIntegrable a b)
  have hstep2 : ∫ s in a..b, polyBump' a b s * h' s =
      polyBump' a b b * h b - polyBump' a b a * h a -
        ∫ s in a..b, polyBump'' a b s * h s :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ => hasDerivAt_polyBump' a b s) hh1
      ((continuous_polyBump'' a b).intervalIntegrable a b) (hc1.intervalIntegrable a b)
  rw [polyBump_left, polyBump_right] at hstep1
  rw [polyBump'_left, polyBump'_right] at hstep2
  have hcomm1 : (∫ s in a..b, h'' s * polyBump a b s) = ∫ s in a..b, polyBump a b s * h'' s := by
    congr 1; ext s; ring
  have hcomm2 : (∫ s in a..b, h s * polyBump'' a b s) = ∫ s in a..b, polyBump'' a b s * h s := by
    congr 1; ext s; ring
  rw [hcomm1, hcomm2, hstep1, hstep2]
  ring

lemma insertNth_add_smul_e {m : ℕ} (i : Fin (m + 1)) (s h : ℝ) (y : Space m) :
    i.insertNth s y + h • e i = i.insertNth (s + h) y := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [e]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [e, Fin.succAbove_ne]

lemma hasDerivAt_insertNth {m : ℕ} {g : Space (m + 1) → ℝ} (i : Fin (m + 1))
    (y : Space m) (s : ℝ) (hg : LineDifferentiableAt ℝ g (i.insertNth s y) (e i)) :
    HasDerivAt (fun t : ℝ => g (i.insertNth t y)) (D (e i) g (i.insertNth s y)) s := by
  have h0 : HasDerivAt (fun h : ℝ => g (i.insertNth s y + h • e i))
      (D (e i) g (i.insertNth s y)) (0 : ℝ) :=
    hg.hasLineDerivAt
  have h0' : HasDerivAt (fun h : ℝ => g (i.insertNth s y + h • e i))
      (D (e i) g (i.insertNth s y)) (s - s) := by
    simpa using h0
  have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - s) s h0' hsub
  have heq : ((fun h : ℝ => g (i.insertNth s y + h • e i)) ∘ fun t : ℝ => t - s) =
      fun t => g (i.insertNth t y) := by
    ext t
    simp only [Function.comp_apply]
    rw [insertNth_add_smul_e]
    ring_nf
  simpa [heq] using hcomp

def box {m : ℕ} (a b : Space (m + 1)) : Set (Space (m + 1)) :=
  Set.univ.pi fun i => Icc (a i) (b i)

def phi {m : ℕ} (a b : Space (m + 1)) (x : Space (m + 1)) : ℝ :=
  ∏ i, polyBump (a i) (b i) (x i)

def phiLap {m : ℕ} (a b : Space (m + 1)) (x : Space (m + 1)) : ℝ :=
  ∑ i, polyBump'' (a i) (b i) (x i) *
    ∏ j ∈ Finset.univ.erase i, polyBump (a j) (b j) (x j)

lemma continuous_phi {m : ℕ} (a b : Space (m + 1)) : Continuous (phi a b) := by
  unfold phi
  exact continuous_finset_prod _ fun i _ => (continuous_polyBump (a i) (b i)).comp (continuous_apply i)

lemma continuous_phiLap {m : ℕ} (a b : Space (m + 1)) : Continuous (phiLap a b) := by
  unfold phiLap
  refine continuous_finset_sum _ fun i _ => ?_
  refine ((continuous_polyBump'' (a i) (b i)).comp (continuous_apply i)).mul ?_
  exact continuous_finset_prod _ fun j _ => (continuous_polyBump (a j) (b j)).comp (continuous_apply j)

lemma phi_nonneg {m : ℕ} (a b x : Space (m + 1)) : 0 ≤ phi a b x :=
  Finset.prod_nonneg fun i _ => polyBump_nonneg (a i) (b i) (x i)

lemma isCompact_box {m : ℕ} (a b : Space (m + 1)) : IsCompact (box a b) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma measurableSet_box {m : ℕ} (a b : Space (m + 1)) : MeasurableSet (box a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma integral_phi_pos {m : ℕ} {a b : Space (m + 1)} (hab : ∀ i, a i < b i) :
    0 < ∫ x in box a b, phi a b x := by
  have hvol : (volume : Measure (Space (m + 1))).restrict (box a b) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (Icc (a i) (b i))) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) (fun i => Icc (a i) (b i))
  change 0 < ∫ x, ∏ i, polyBump (a i) (b i) (x i) ∂((volume : Measure (Space (m + 1))).restrict (box a b))
  rw [hvol, MeasureTheory.integral_fintype_prod_eq_prod]
  exact Finset.prod_pos fun i _ => integral_polyBump_pos (hab i)

lemma prod_erase_insertNth {m : ℕ} (i : Fin (m + 1)) (F : Fin (m + 1) → ℝ → ℝ)
    (s : ℝ) (y : Space m) :
    ∏ j ∈ Finset.univ.erase i, F j ((i.insertNth s y : Space (m + 1)) j) =
      ∏ k : Fin m, F (i.succAbove k) (y k) := by
  refine (Finset.prod_bij (fun (k : Fin m) _ => i.succAbove k) ?_ ?_ ?_ ?_).symm
  · intro k _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩
  · intro k₁ _ k₂ _ h
    exact Fin.succAbove_right_injective h
  · intro j hj
    rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1 with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_univ k, rfl⟩
  · intro k _
    simp

lemma integral_box_coord {m : ℕ} {a b : Space (m + 1)} (i : Fin (m + 1))
    {F : Space (m + 1) → ℝ} (hF : Continuous F) :
    ∫ x in box a b, F x =
      ∫ y in Set.univ.pi (fun k : Fin m => Icc (a (i.succAbove k)) (b (i.succAbove k))),
        ∫ s in Icc (a i) (b i), F (i.insertNth s y) := by
  let e_i := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  let K' : Set (Space m) := Set.univ.pi (fun k : Fin m => Icc (a (i.succAbove k)) (b (i.succAbove k)))
  have hmp : MeasurePreserving e_i volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hpre : e_i ⁻¹' box a b = Icc (a i) (b i) ×ˢ K' := by
    ext ⟨s, y⟩
    simp only [mem_preimage, mem_prod, box, K', mem_univ_pi, e_i,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun k => by simpa using h (i.succAbove k)⟩
    · rintro ⟨hs, hy⟩ j
      refine Fin.succAboveCases (i := i) ?_ ?_ j
      · simpa using hs
      · intro k; simpa using hy k
  have h1 : ∫ x in box a b, F x = ∫ z in Icc (a i) (b i) ×ˢ K', F (e_i z) := by
    rw [← hpre, hmp.setIntegral_preimage_emb e_i.measurableEmbedding]
  rw [h1]
  have hcomp_cont : Continuous (fun z : ℝ × Space m => F (e_i z)) := by
    have : (fun z : ℝ × Space m => F (e_i z)) = fun z => F (i.insertNth z.1 z.2) := by
      ext ⟨s, y⟩; rfl
    rw [this]
    refine hF.comp (continuous_pi fun j => ?_)
    refine Fin.succAboveCases (i := i) ?_ ?_ j
    · simpa using continuous_fst
    · intro k
      have hk : (fun z : ℝ × Space m => (i.insertNth z.1 z.2 : Space (m + 1)) (i.succAbove k)) =
          fun z => z.2 k := by
        ext ⟨s, y⟩; simp
      rw [hk]
      exact (continuous_apply k).comp continuous_snd
  have hint : IntegrableOn (fun z : ℝ × Space m => F (e_i z)) (Icc (a i) (b i) ×ˢ K') volume :=
    hcomp_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [MeasureTheory.setIntegral_prod _ hint]
  have hint' : Integrable (fun z : ℝ × Space m => F (e_i z))
      ((volume.restrict (Icc (a i) (b i))).prod (volume.restrict K')) := by
    rwa [Measure.prod_restrict]
  rw [← MeasureTheory.integral_prod _ hint', MeasureTheory.integral_prod_symm _ hint']
  rfl

lemma integral_lap_mul_phi {m : ℕ} {a b : Space (m + 1)} (hab : ∀ i, a i ≤ b i)
    {g : Space (m + 1) → ℝ}
    (hg0 : Continuous g)
    (hg1d : ∀ x i, LineDifferentiableAt ℝ g x (e i))
    (hg1c : ∀ i, Continuous (D (e i) g))
    (hg2d : ∀ x i, LineDifferentiableAt ℝ (D (e i) g) x (e i))
    (hg2c : ∀ i, Continuous (D (e i) (D (e i) g))) :
    ∫ x in box a b, lap g x * phi a b x = ∫ x in box a b, g x * phiLap a b x := by
  have hL : (∫ x in box a b, lap g x * phi a b x) =
      ∑ i, ∫ x in box a b, D (e i) (D (e i) g) x * phi a b x := by
    unfold lap
    simp_rw [Finset.sum_mul]
    exact MeasureTheory.integral_finset_sum _ fun i _ =>
      ((hg2c i).mul (continuous_phi a b)).continuousOn.integrableOn_compact (isCompact_box a b)
  have hR : (∫ x in box a b, g x * phiLap a b x) =
      ∑ i, ∫ x in box a b, g x * (polyBump'' (a i) (b i) (x i) *
        ∏ j ∈ Finset.univ.erase i, polyBump (a j) (b j) (x j)) := by
    unfold phiLap
    simp_rw [Finset.mul_sum]
    exact MeasureTheory.integral_finset_sum _ fun i _ => by
      refine (hg0.mul (((continuous_polyBump'' (a i) (b i)).comp (continuous_apply i)).mul
        (continuous_finset_prod _ fun j _ =>
          (continuous_polyBump (a j) (b j)).comp (continuous_apply j)))).continuousOn.integrableOn_compact
        (isCompact_box a b)
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_box_coord (F := fun x => D (e i) (D (e i) g) x * phi a b x) i
    ((hg2c i).mul (continuous_phi a b))]
  rw [integral_box_coord (F := fun x => g x * (polyBump'' (a i) (b i) (x i) *
      ∏ j ∈ Finset.univ.erase i, polyBump (a j) (b j) (x j))) i
    (hg0.mul (((continuous_polyBump'' (a i) (b i)).comp (continuous_apply i)).mul
      (continuous_finset_prod _ fun j _ =>
        (continuous_polyBump (a j) (b j)).comp (continuous_apply j))))]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun y _ => ?_
  let P : ℝ := ∏ k : Fin m, polyBump (a (i.succAbove k)) (b (i.succAbove k)) (y k)
  have hphi_eq : ∀ s : ℝ, phi a b (i.insertNth s y) = polyBump (a i) (b i) s * P := by
    intro s
    unfold phi
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Fin.insertNth_apply_same]
    congr 1
    exact prod_erase_insertNth i (fun j r => polyBump (a j) (b j) r) s y
  have hrhs_eq : ∀ s : ℝ,
      polyBump'' (a i) (b i) ((i.insertNth s y : Space (m + 1)) i) *
        ∏ j ∈ Finset.univ.erase i, polyBump (a j) (b j) ((i.insertNth s y : Space (m + 1)) j) =
      polyBump'' (a i) (b i) s * P := by
    intro s
    simp only [Fin.insertNth_apply_same]
    congr 1
    exact prod_erase_insertNth i (fun j r => polyBump (a j) (b j) r) s y
  simp_rw [hphi_eq, hrhs_eq, ← mul_assoc, MeasureTheory.integral_mul_const]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (hab i), ← intervalIntegral.integral_of_le (hab i)]
  have hcont_ins : Continuous (fun s : ℝ => (i.insertNth s y : Space (m + 1))) := by
    refine continuous_pi fun j => ?_
    refine Fin.succAboveCases (i := i) ?_ ?_ j
    · simp only [Fin.insertNth_apply_same]; exact continuous_id
    · intro k; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
  exact interval_ibp_twice
    (fun s _ => hasDerivAt_insertNth i y s (hg1d _ i))
    (fun s _ => hasDerivAt_insertNth i y s (hg2d _ i))
    ((hg1c i).comp hcont_ins) ((hg2c i).comp hcont_ins)

lemma slice_space_D {n : ℕ} {u : Spacetime n → ℝ} (t : ℝ) (i : Fin n) (x : Space n) :
    D (e i) (fun y => u (t, y)) x = D (spaceDir i) u (t, x) := by
  have heq : (fun h : ℝ => u (t, x + h • e i)) = fun h => u ((t, x) + h • spaceDir i) := by
    ext h; simp [spaceDir]
  change deriv (fun h : ℝ => u (t, x + h • e i)) 0 =
    deriv (fun h : ℝ => u ((t, x) + h • spaceDir i)) 0
  rw [heq]

lemma slice_space_D2 {n : ℕ} {u : Spacetime n → ℝ} (t : ℝ) (i : Fin n) (x : Space n) :
    D (e i) (D (e i) (fun y => u (t, y))) x = D (spaceDir i) (D (spaceDir i) u) (t, x) := by
  have heq : (fun h : ℝ => D (e i) (fun y => u (t, y)) (x + h • e i)) =
      fun h => D (spaceDir i) u ((t, x) + h • spaceDir i) := by
    ext h
    rw [slice_space_D]
    simp [spaceDir]
  change deriv (fun h : ℝ => D (e i) (fun y => u (t, y)) (x + h • e i)) 0 =
    deriv (fun h : ℝ => D (spaceDir i) u ((t, x) + h • spaceDir i)) 0
  rw [heq]

lemma integral_spatialLap_slice {m : ℕ} {a b : Space (m + 1)} (hab : ∀ i, a i ≤ b i)
    {u : Spacetime (m + 1) → ℝ} (hu : ClassicalHeat u) {t : ℝ} (ht : 0 < t) :
    ∫ x in box a b, spatialLap u (t, x) * phi a b x =
      ∫ x in box a b, u (t, x) * phiLap a b x := by
  have hmem : ∀ x, (t, x) ∈ positiveTime (m + 1) := fun _ => ht
  have hcont_slice : Continuous (fun x : Space (m + 1) => (t, x)) :=
    continuous_const.prodMk continuous_id
  have hlap_eq : ∀ x, spatialLap u (t, x) = lap (fun y => u (t, y)) x := fun x => by
    unfold spatialLap lap
    exact Finset.sum_congr rfl fun i _ => (slice_space_D2 t i x).symm
  simp_rw [hlap_eq]
  refine integral_lap_mul_phi hab ?_ ?_ ?_ ?_ ?_
  · exact hu.continuousOn.comp_continuous hcont_slice hmem
  · intro x i
    have heq : (fun h : ℝ => u (t, x + h • e i)) = fun h => u ((t, x) + h • spaceDir i) := by
      ext h; simp [spaceDir]
    change DifferentiableAt ℝ (fun h : ℝ => u (t, x + h • e i)) 0
    rw [heq]
    exact hu.spaceDifferentiable (t, x) ht i
  · intro i
    have heq : D (e i) (fun y => u (t, y)) = fun x => D (spaceDir i) u (t, x) :=
      funext (slice_space_D t i)
    rw [heq]
    exact (hu.spaceContinuous i).comp_continuous hcont_slice hmem
  · intro x i
    have heq : (fun h : ℝ => D (e i) (fun y => u (t, y)) (x + h • e i)) =
        fun h => D (spaceDir i) u ((t, x) + h • spaceDir i) := by
      ext h
      rw [slice_space_D]
      simp [spaceDir]
    change DifferentiableAt ℝ (fun h : ℝ => D (e i) (fun y => u (t, y)) (x + h • e i)) 0
    rw [heq]
    exact hu.secondDifferentiable (t, x) ht i i
  · intro i
    have heq : D (e i) (D (e i) (fun y => u (t, y))) =
        fun x => D (spaceDir i) (D (spaceDir i) u) (t, x) :=
      funext (slice_space_D2 t i)
    rw [heq]
    exact (hu.secondContinuous i i).comp_continuous hcont_slice hmem

lemma hasDerivAt_time_slice {n : ℕ} {u : Spacetime n → ℝ} (hu : ClassicalHeat u)
    (x : Space n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => u (s, x)) (D timeDir u (t, x)) t := by
  have h0 : HasDerivAt (fun h : ℝ => u ((t, x) + h • timeDir))
      (D timeDir u (t, x)) (0 : ℝ) :=
    (hu.timeDifferentiable (t, x) ht).hasLineDerivAt
  have h0' : HasDerivAt (fun h : ℝ => u ((t, x) + h • timeDir))
      (D timeDir u (t, x)) (t - t) := by
    simpa using h0
  have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t h0' hsub
  have heq : ((fun h : ℝ => u ((t, x) + h • timeDir)) ∘ fun s : ℝ => s - t) =
      fun s => u (s, x) := by
    ext s
    simp [Function.comp_apply, timeDir]
  simpa [heq] using hcomp

lemma integral_box_le_cost {m : ℕ} {a b : Space (m + 1)} {f : Space (m + 1) → ℝ}
    (hf : ContDiff ℝ 2 f) {u : Spacetime (m + 1) → ℝ} (hu : ClassicalHeat u)
    (hcost : cost f u < ⊤) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    ∫ p in Ioc t₁ t₂ ×ˢ box a b, ((OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2) ≤
      (cost f u).toReal := by
  let g : Spacetime (m + 1) → ℝ := fun p => (OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2
  have hsub : Icc t₁ t₂ ×ˢ box a b ⊆ positiveTime (m + 1) := by
    intro p hp
    exact lt_of_lt_of_le ht₁ hp.1.1
  have hsub_ioc : Ioc t₁ t₂ ×ˢ box a b ⊆ positiveTime (m + 1) :=
    (Set.prod_mono Ioc_subset_Icc_self Subset.rfl).trans hsub
  have hg_cont : ContinuousOn g (positiveTime (m + 1)) := by
    have h1 := continuousOn_residual hu
    have h2 := hu.continuousOn.sub (hf.continuous.comp continuous_snd).continuousOn
    exact (h1.pow 2).add (h2.pow 2)
  have hint_icc : IntegrableOn g (Icc t₁ t₂ ×ˢ box a b) volume :=
    (hg_cont.mono hsub).integrableOn_compact (isCompact_Icc.prod (isCompact_box a b))
  have hint : IntegrableOn g (Ioc t₁ t₂ ×ˢ box a b) volume :=
    hint_icc.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hnn : ∀ p, 0 ≤ g p := fun p => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hofReal : ENNReal.ofReal (∫ p in Ioc t₁ t₂ ×ˢ box a b, g p) ≤ cost f u := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact MeasureTheory.lintegral_mono_set hsub_ioc
  have hle := ENNReal.toReal_mono hcost.ne hofReal
  rwa [ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg
    (measurableSet_Ioc.prod (measurableSet_box a b)) fun p _ => hnn p)] at hle

lemma young_abs {α a b : ℝ} (hα : 0 < α) :
    |a * b| ≤ a ^ 2 / (2 * α) + α * b ^ 2 / 2 := by
  have h : 0 ≤ (|a| - α * |b|) ^ 2 := sq_nonneg _
  have h1 : 2 * α * |a * b| ≤ a ^ 2 + α ^ 2 * b ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_abs a, sq_abs b]
  have h2α : 0 < 2 * α := by positivity
  rw [div_add_div _ _ h2α.ne' two_ne_zero]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma time_integral_identity {m : ℕ} {a b : Space (m + 1)} (hab_le : ∀ i, a i ≤ b i)
    {f : Space (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    {u : Spacetime (m + 1) → ℝ} (hu : ClassicalHeat u)
    {T : ℝ} (hT : 1 ≤ T) :
    (∫ x in box a b, u (T, x) * phi a b x) - (∫ x in box a b, u (1, x) * phi a b x) -
      (∫ x in box a b, lap f x * phi a b x) * (T - 1) =
    ∫ p in Ioc 1 T ×ˢ box a b,
      (OMA.S_mo_363229.residual u p * phi a b p.2 + (u p - f p.2) * phiLap a b p.2) := by
  have hK_compact : IsCompact (box a b) := isCompact_box a b
  have hK_meas : MeasurableSet (box a b) := measurableSet_box a b
  have hC_eq : ∫ x in box a b, lap f x * phi a b x = ∫ x in box a b, f x * phiLap a b x :=
    integral_lap_mul_phi hab_le hf.continuous
      (fun x i => (lineDeriv_eq_fderiv (hf.differentiable (by norm_num) x)).lineDifferentiableAt)
      (fun i => (contDiff_D_space hf i).continuous)
      (fun x i => (lineDeriv_eq_fderiv ((contDiff_D_space hf i).differentiable (by norm_num) x)).lineDifferentiableAt)
      (fun i => continuous_D2_space hf i i)
  have hsub : Icc 1 T ×ˢ box a b ⊆ positiveTime (m + 1) := by
    intro p hp; exact lt_of_lt_of_le zero_lt_one hp.1.1
  have hint_dt : IntegrableOn (fun p : Spacetime (m + 1) => D timeDir u p * phi a b p.2)
      (Ioc 1 T ×ˢ box a b) volume :=
    ((hu.timeContinuous.mul ((continuous_phi a b).comp continuous_snd).continuousOn).mono hsub
      |>.integrableOn_compact (isCompact_Icc.prod hK_compact)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hftc : (∫ x in box a b, u (T, x) * phi a b x) - (∫ x in box a b, u (1, x) * phi a b x) =
      ∫ p in Ioc 1 T ×ˢ box a b, D timeDir u p * phi a b p.2 := by
    have h1 : ∫ p in Ioc 1 T ×ˢ box a b, D timeDir u p * phi a b p.2 =
        ∫ x in box a b, ∫ t in Ioc 1 T, D timeDir u (t, x) * phi a b x := by
      rw [Measure.volume_eq_prod] at hint_dt ⊢
      have hint' : Integrable (fun p : Spacetime (m + 1) => D timeDir u p * phi a b p.2)
          ((volume.restrict (Ioc 1 T)).prod (volume.restrict (box a b))) := by
        rwa [Measure.prod_restrict]
      rw [MeasureTheory.setIntegral_prod _ hint_dt,
        ← MeasureTheory.integral_prod _ hint',
        MeasureTheory.integral_prod_symm _ hint']
    rw [h1]
    have h2 : ∀ x ∈ box a b, (∫ t in Ioc 1 T, D timeDir u (t, x) * phi a b x) =
        u (T, x) * phi a b x - u (1, x) * phi a b x := by
      intro x _
      rw [MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hT]
      have hderiv : ∀ t ∈ Set.uIcc 1 T, HasDerivAt (fun s => u (s, x)) (D timeDir u (t, x)) t := by
        intro t ht
        rw [Set.uIcc_of_le hT] at ht
        exact hasDerivAt_time_slice hu x (lt_of_lt_of_le zero_lt_one ht.1)
      have hint_t : IntervalIntegrable (fun t => D timeDir u (t, x)) volume 1 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hT]
        exact hu.timeContinuous.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht => lt_of_lt_of_le zero_lt_one ht.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t]
      ring
    rw [MeasureTheory.setIntegral_congr_fun hK_meas h2]
    have hint_T : IntegrableOn (fun x => u (T, x) * phi a b x) (box a b) volume :=
      ((hu.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => lt_of_lt_of_le zero_lt_one hT)).mul (continuous_phi a b)).continuousOn.integrableOn_compact
        hK_compact
    have hint_1 : IntegrableOn (fun x => u (1, x) * phi a b x) (box a b) volume :=
      ((hu.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => show (0 : ℝ) < 1 from zero_lt_one)).mul (continuous_phi a b)).continuousOn.integrableOn_compact
        hK_compact
    rw [MeasureTheory.integral_sub hint_T hint_1]
  have hint_rhs : IntegrableOn
      (fun p : Spacetime (m + 1) =>
        OMA.S_mo_363229.residual u p * phi a b p.2 + (u p - f p.2) * phiLap a b p.2)
      (Ioc 1 T ×ˢ box a b) volume := by
    have hc1 := (continuousOn_residual hu).mul ((continuous_phi a b).comp continuous_snd).continuousOn
    have hc2 := (hu.continuousOn.sub (hf.continuous.comp continuous_snd).continuousOn).mul
      ((continuous_phiLap a b).comp continuous_snd).continuousOn
    exact (((hc1.add hc2).mono hsub).integrableOn_compact
      (isCompact_Icc.prod hK_compact)).mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  rw [hftc]
  rw [Measure.volume_eq_prod] at hint_dt hint_rhs ⊢
  rw [MeasureTheory.setIntegral_prod _ hint_dt, MeasureTheory.setIntegral_prod _ hint_rhs]
  have hslice : ∀ t ∈ Ioc 1 T,
      (∫ x in box a b, D timeDir u (t, x) * phi a b x) - (∫ x in box a b, lap f x * phi a b x) =
        ∫ x in box a b, (OMA.S_mo_363229.residual u (t, x) * phi a b x + (u (t, x) - f x) * phiLap a b x) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1.le
    have hcont_t : Continuous (fun x : Space (m + 1) => (t, x)) :=
      continuous_const.prodMk continuous_id
    have hdt : ∀ x, D timeDir u (t, x) * phi a b x =
        OMA.S_mo_363229.residual u (t, x) * phi a b x + spatialLap u (t, x) * phi a b x := by
      intro x; simp [OMA.S_mo_363229.residual]; ring
    simp_rw [hdt]
    have hi1 : IntegrableOn (fun x => OMA.S_mo_363229.residual u (t, x) * phi a b x) (box a b) volume :=
      (((continuousOn_residual hu).comp_continuous hcont_t (fun _ => htpos)).mul
        (continuous_phi a b)).continuousOn.integrableOn_compact hK_compact
    have hi2 : IntegrableOn (fun x => spatialLap u (t, x) * phi a b x) (box a b) volume :=
      (((continuousOn_finset_sum _ fun i _ => hu.secondContinuous i i).comp_continuous
        hcont_t (fun _ => htpos)).mul (continuous_phi a b)).continuousOn.integrableOn_compact hK_compact
    have hi3 : IntegrableOn (fun x => u (t, x) * phiLap a b x) (box a b) volume :=
      ((hu.continuousOn.comp_continuous hcont_t (fun _ => htpos)).mul
        (continuous_phiLap a b)).continuousOn.integrableOn_compact hK_compact
    have hi4 : IntegrableOn (fun x => f x * phiLap a b x) (box a b) volume :=
      (hf.continuous.mul (continuous_phiLap a b)).continuousOn.integrableOn_compact hK_compact
    have hi34 : IntegrableOn (fun x => u (t, x) * phiLap a b x - f x * phiLap a b x) (box a b) volume :=
      hi3.sub hi4
    rw [MeasureTheory.integral_add hi1 hi2, integral_spatialLap_slice hab_le hu htpos, hC_eq,
      add_sub_assoc, ← MeasureTheory.integral_sub hi3 hi4,
      ← MeasureTheory.integral_add hi1 hi34]
    refine MeasureTheory.setIntegral_congr_fun hK_meas fun x _ => by ring
  have hC_int : (∫ x in box a b, lap f x * phi a b x) * (T - 1) =
      ∫ _ in Ioc 1 T, (∫ x in box a b, lap f x * phi a b x) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT, mul_comm]
  have hint_dt' : Integrable (fun p : Spacetime (m + 1) => D timeDir u p * phi a b p.2)
      ((volume.restrict (Ioc 1 T)).prod (volume.restrict (box a b))) := by
    rwa [Measure.prod_restrict]
  rw [hC_int, ← MeasureTheory.integral_sub hint_dt'.integral_prod_left (integrableOn_const (by simp))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hslice

lemma time_integral_bound {m : ℕ} {a b : Space (m + 1)}
    {f : Space (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    {u : Spacetime (m + 1) → ℝ} (hu : ClassicalHeat u)
    (hcost : cost f u < ⊤)
    {M₁ M₂ α : ℝ} (hM₁ : ∀ x ∈ box a b, ‖phi a b x‖ ≤ M₁)
    (hM₂ : ∀ x ∈ box a b, ‖phiLap a b x‖ ≤ M₂)
    (hα : 0 < α) {T : ℝ} (hT : 1 ≤ T) :
    |∫ p in Ioc 1 T ×ˢ box a b,
      (OMA.S_mo_363229.residual u p * phi a b p.2 + (u p - f p.2) * phiLap a b p.2)| ≤
      (cost f u).toReal / (2 * α) + α * (M₁ ^ 2 + M₂ ^ 2) * (volume (box a b)).toReal / 2 * (T - 1) := by
  have hK_compact : IsCompact (box a b) := isCompact_box a b
  have hK_meas : MeasurableSet (box a b) := measurableSet_box a b
  have hsub : Icc 1 T ×ˢ box a b ⊆ positiveTime (m + 1) := by
    intro p hp; exact lt_of_lt_of_le zero_lt_one hp.1.1
  have hcost_le := integral_box_le_cost (a := a) (b := b) hf hu hcost zero_lt_one (t₂ := T)
  have hpt : ∀ p ∈ Ioc 1 T ×ˢ box a b,
      ‖OMA.S_mo_363229.residual u p * phi a b p.2 + (u p - f p.2) * phiLap a b p.2‖ ≤
        ((OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2) / (2 * α) +
          α * (M₁ ^ 2 + M₂ ^ 2) / 2 := by
    intro p hp
    rw [Real.norm_eq_abs]
    have h1 := young_abs (a := OMA.S_mo_363229.residual u p) (b := phi a b p.2) hα
    have h2 := young_abs (a := u p - f p.2) (b := phiLap a b p.2) hα
    have hm1 : (phi a b p.2) ^ 2 ≤ M₁ ^ 2 := by
      have := hM₁ p.2 hp.2
      rw [Real.norm_eq_abs] at this
      nlinarith [sq_abs (phi a b p.2), abs_nonneg (phi a b p.2)]
    have hm2 : (phiLap a b p.2) ^ 2 ≤ M₂ ^ 2 := by
      have := hM₂ p.2 hp.2
      rw [Real.norm_eq_abs] at this
      nlinarith [sq_abs (phiLap a b p.2), abs_nonneg (phiLap a b p.2)]
    have htri := abs_add_le (OMA.S_mo_363229.residual u p * phi a b p.2) ((u p - f p.2) * phiLap a b p.2)
    have hdiv : ((OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2) / (2 * α) =
        (OMA.S_mo_363229.residual u p) ^ 2 / (2 * α) + (u p - f p.2) ^ 2 / (2 * α) := add_div _ _ _
    nlinarith
  have hint_g : IntegrableOn
      (fun p : Spacetime (m + 1) => (OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2)
      (Ioc 1 T ×ˢ box a b) volume := by
    have hc1 := continuousOn_residual hu
    have hc2 := hu.continuousOn.sub (hf.continuous.comp continuous_snd).continuousOn
    exact ((((hc1.pow 2).add (hc2.pow 2)).mono hsub).integrableOn_compact
      (isCompact_Icc.prod hK_compact)).mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hmeas_prod : MeasurableSet (Ioc 1 T ×ˢ box a b) := measurableSet_Ioc.prod hK_meas
  have hfin_prod : volume (Ioc 1 T ×ˢ box a b) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) hK_compact.measure_lt_top
  have hnorm : |∫ p in Ioc 1 T ×ˢ box a b,
      (OMA.S_mo_363229.residual u p * phi a b p.2 + (u p - f p.2) * phiLap a b p.2)| ≤
      ∫ p in Ioc 1 T ×ˢ box a b,
        (((OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2) / (2 * α) +
          α * (M₁ ^ 2 + M₂ ^ 2) / 2) := by
    calc |∫ p in Ioc 1 T ×ˢ box a b,
          (OMA.S_mo_363229.residual u p * phi a b p.2 + (u p - f p.2) * phiLap a b p.2)|
        = ‖∫ p in Ioc 1 T ×ˢ box a b,
          (OMA.S_mo_363229.residual u p * phi a b p.2 + (u p - f p.2) * phiLap a b p.2)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ p in Ioc 1 T ×ˢ box a b,
          ‖OMA.S_mo_363229.residual u p * phi a b p.2 + (u p - f p.2) * phiLap a b p.2‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ _ := MeasureTheory.setIntegral_mono_on
          (((continuousOn_residual hu).mul ((continuous_phi a b).comp continuous_snd).continuousOn
            |>.add ((hu.continuousOn.sub (hf.continuous.comp continuous_snd).continuousOn).mul
              ((continuous_phiLap a b).comp continuous_snd).continuousOn)
            |>.norm.mono hsub).integrableOn_compact (isCompact_Icc.prod hK_compact)
            |>.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl))
          ((hint_g.div_const (2 * α)).add (integrableOn_const hfin_prod.ne))
          hmeas_prod hpt
  rw [MeasureTheory.integral_add (hint_g.div_const (2 * α)) (integrableOn_const hfin_prod.ne),
    MeasureTheory.integral_div, MeasureTheory.setIntegral_const, smul_eq_mul] at hnorm
  have hvol_prod : volume.real (Ioc 1 T ×ˢ box a b) = (T - 1) * (volume (box a b)).toReal := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [hvol_prod] at hnorm
  have hdiv_le : (∫ p in Ioc 1 T ×ˢ box a b,
      ((OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2)) / (2 * α) ≤
      (cost f u).toReal / (2 * α) :=
    div_le_div_of_nonneg_right hcost_le (by positivity)
  nlinarith

lemma slice_sq_lower_bound {m : ℕ} {a b : Space (m + 1)}
    {f : Space (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    {u : Spacetime (m + 1) → ℝ} (hu : ClassicalHeat u)
    {M₁ : ℝ} (hM₁ : ∀ x ∈ box a b, ‖phi a b x‖ ≤ M₁)
    {T : ℝ} (hTpos : 0 < T)
    (hAB : 1 ≤ |(∫ x in box a b, u (T, x) * phi a b x) - (∫ x in box a b, f x * phi a b x)|) :
    1 / (M₁ ^ 2 * (volume (box a b)).toReal + 1) ≤ ∫ x in box a b, (u (T, x) - f x) ^ 2 := by
  have hK_compact : IsCompact (box a b) := isCompact_box a b
  have hK_meas : MeasurableSet (box a b) := measurableSet_box a b
  have hV_nn : 0 ≤ (volume (box a b)).toReal := ENNReal.toReal_nonneg
  have hV_fin : volume (box a b) ≠ ⊤ := hK_compact.measure_lt_top.ne
  let β : ℝ := 1 / (M₁ ^ 2 * (volume (box a b)).toReal + 1)
  have hβ : 0 < β := by
    have : 0 ≤ M₁ ^ 2 * (volume (box a b)).toReal := mul_nonneg (sq_nonneg _) hV_nn
    positivity
  have hcont_T : Continuous (fun x : Space (m + 1) => (T, x)) :=
    continuous_const.prodMk continuous_id
  have hdiff : (∫ x in box a b, u (T, x) * phi a b x) - (∫ x in box a b, f x * phi a b x) =
      ∫ x in box a b, (u (T, x) - f x) * phi a b x := by
    have hi1 : IntegrableOn (fun x => u (T, x) * phi a b x) (box a b) volume :=
      ((hu.continuousOn.comp_continuous hcont_T (fun _ => hTpos)).mul
        (continuous_phi a b)).continuousOn.integrableOn_compact hK_compact
    have hi2 : IntegrableOn (fun x => f x * phi a b x) (box a b) volume :=
      (hf.continuous.mul (continuous_phi a b)).continuousOn.integrableOn_compact hK_compact
    rw [← MeasureTheory.integral_sub hi1 hi2]
    refine MeasureTheory.setIntegral_congr_fun hK_meas fun x _ => by ring
  rw [hdiff] at hAB
  have hpt : ∀ x ∈ box a b, ‖(u (T, x) - f x) * phi a b x‖ ≤
      (u (T, x) - f x) ^ 2 / (2 * β) + β * M₁ ^ 2 / 2 := by
    intro x hx
    rw [Real.norm_eq_abs]
    have hy := young_abs (a := u (T, x) - f x) (b := phi a b x) hβ
    have hm1 : (phi a b x) ^ 2 ≤ M₁ ^ 2 := by
      have := hM₁ x hx
      rw [Real.norm_eq_abs] at this
      nlinarith [sq_abs (phi a b x), abs_nonneg (phi a b x)]
    nlinarith
  have hint_sq : IntegrableOn (fun x => (u (T, x) - f x) ^ 2) (box a b) volume :=
    (((hu.continuousOn.comp_continuous hcont_T (fun _ => hTpos)).sub hf.continuous).pow 2)
      |>.continuousOn.integrableOn_compact hK_compact
  have hnorm : |∫ x in box a b, (u (T, x) - f x) * phi a b x| ≤
      ∫ x in box a b, ((u (T, x) - f x) ^ 2 / (2 * β) + β * M₁ ^ 2 / 2) := by
    calc |∫ x in box a b, (u (T, x) - f x) * phi a b x|
        = ‖∫ x in box a b, (u (T, x) - f x) * phi a b x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in box a b, ‖(u (T, x) - f x) * phi a b x‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ _ := MeasureTheory.setIntegral_mono_on
          ((((hu.continuousOn.comp_continuous hcont_T (fun _ => hTpos)).sub hf.continuous).mul
            (continuous_phi a b)).norm.continuousOn.integrableOn_compact hK_compact)
          ((hint_sq.div_const (2 * β)).add (integrableOn_const hV_fin))
          hK_meas hpt
  rw [MeasureTheory.integral_add (hint_sq.div_const (2 * β)) (integrableOn_const hV_fin),
    MeasureTheory.integral_div, MeasureTheory.setIntegral_const, smul_eq_mul] at hnorm
  have hβ_mul : β * M₁ ^ 2 * (volume (box a b)).toReal ≤ 1 := by
    dsimp [β]
    have hden : 0 < M₁ ^ 2 * (volume (box a b)).toReal + 1 := by
      have : 0 ≤ M₁ ^ 2 * (volume (box a b)).toReal := mul_nonneg (sq_nonneg _) hV_nn
      linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  have hvolK : volume.real (box a b) = (volume (box a b)).toReal := rfl
  rw [hvolK] at hnorm
  have hhalf : 1 / 2 ≤ (∫ x in box a b, (u (T, x) - f x) ^ 2) / (2 * β) := by nlinarith
  rw [le_div_iff₀ (by positivity)] at hhalf
  linarith

lemma abs_sub_ge_one_of_linear_growth {AT A1 B C K₀ T : ℝ}
    (hC_pos : 0 < |C|) (hT1 : 1 ≤ T)
    (hT_ge : 1 + 2 * (1 + K₀ + |A1 - B|) / |C| ≤ T)
    (hbd : |AT - A1 - C * (T - 1)| ≤ K₀ + (|C| / 2) * (T - 1)) :
    1 ≤ |AT - B| := by
  have htri : |C| * (T - 1) ≤ |AT - B| + |A1 - B| + |AT - A1 - C * (T - 1)| := by
    have h1 : C * (T - 1) = (AT - B) - (A1 - B) - (AT - A1 - C * (T - 1)) := by ring
    have h2 : |C| * (T - 1) = |C * (T - 1)| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hT1)]
    have h3 := abs_sub ((AT - B) - (A1 - B)) (AT - A1 - C * (T - 1))
    have h4 := abs_sub (AT - B) (A1 - B)
    calc |C| * (T - 1) = |C * (T - 1)| := h2
      _ = |(AT - B) - (A1 - B) - (AT - A1 - C * (T - 1))| := congrArg abs h1
      _ ≤ |(AT - B) - (A1 - B)| + |AT - A1 - C * (T - 1)| := h3
      _ ≤ |AT - B| + |A1 - B| + |AT - A1 - C * (T - 1)| := by linarith
  have hstep : 1 + K₀ + |A1 - B| ≤ (|C| / 2) * (T - 1) := by
    have hT' : 2 * (1 + K₀ + |A1 - B|) / |C| ≤ T - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hT' (by positivity : 0 ≤ |C| / 2)
    have hsimp : |C| / 2 * (2 * (1 + K₀ + |A1 - B|) / |C|) = 1 + K₀ + |A1 - B| := by
      field_simp [hC_pos.ne']
    linarith
  linarith

lemma harmonic_of_cost_lt_top {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f)
    {u : Spacetime n → ℝ} (hu : ClassicalHeat u) (hcost : cost f u < ⊤) :
    ∀ x, lap f x = 0 := by
  cases n with
  | zero =>
    intro x
    simp [lap]
  | succ m =>
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨x₀, hx₀⟩
    have hcont_lap : Continuous (lap f) := continuous_lap hf
    have hpos_c : 0 < (lap f x₀) ^ 2 / 2 := by positivity
    have hnhds : {x : Space (m + 1) | (lap f x₀) ^ 2 / 2 ≤ lap f x₀ * lap f x} ∈ 𝓝 x₀ := by
      have hcont_mul : Continuous (fun x => lap f x₀ * lap f x) :=
        continuous_const.mul hcont_lap
      have hlt : (lap f x₀) ^ 2 / 2 < lap f x₀ * lap f x₀ := by nlinarith [sq_pos_of_ne_zero hx₀]
      exact hcont_mul.continuousAt.eventually (Ici_mem_nhds hlt)
    rw [Metric.mem_nhds_iff] at hnhds
    rcases hnhds with ⟨ε, hε, hball⟩
    let a : Space (m + 1) := fun i => x₀ i - ε / 2
    let b : Space (m + 1) := fun i => x₀ i + ε / 2
    have hab : ∀ i, a i < b i := fun i => by dsimp [a, b]; linarith
    have hab_le : ∀ i, a i ≤ b i := fun i => (hab i).le
    have hbox_sub : box a b ⊆ Metric.ball x₀ ε := by
      intro x hx
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      have hxi := hx i (mem_univ i)
      rw [Real.dist_eq, abs_lt]
      dsimp [a, b] at hxi ⊢
      constructor <;> linarith [hxi.1, hxi.2]
    have hK_compact : IsCompact (box a b) := isCompact_box a b
    have hK_meas : MeasurableSet (box a b) := measurableSet_box a b
    set C : ℝ := ∫ x in box a b, lap f x * phi a b x
    have hC_ne : C ≠ 0 := by
      have hphi_pos : 0 < ∫ x in box a b, phi a b x := integral_phi_pos hab
      have hmul : (lap f x₀) ^ 2 / 2 * ∫ x in box a b, phi a b x ≤ lap f x₀ * C := by
        dsimp [C]
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_mono_on ?_ ?_ hK_meas fun x hx => ?_
        · exact (continuous_const.mul (continuous_phi a b)).continuousOn.integrableOn_compact hK_compact
        · exact (continuous_const.mul (hcont_lap.mul (continuous_phi a b))).continuousOn.integrableOn_compact hK_compact
        · have hx' : (lap f x₀) ^ 2 / 2 ≤ lap f x₀ * lap f x := hball (hbox_sub hx)
          have hpn : 0 ≤ phi a b x := phi_nonneg a b x
          nlinarith
      intro hC0
      rw [hC0, mul_zero] at hmul
      linarith [mul_pos hpos_c hphi_pos]
    have hC_pos : 0 < |C| := abs_pos.mpr hC_ne
    obtain ⟨M₁, hM₁⟩ := hK_compact.exists_bound_of_continuousOn (continuous_phi a b).continuousOn
    obtain ⟨M₂, hM₂⟩ := hK_compact.exists_bound_of_continuousOn (continuous_phiLap a b).continuousOn
    let V : ℝ := (volume (box a b)).toReal
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    let E : ℝ := (cost f u).toReal
    have hE_nn : 0 ≤ E := ENNReal.toReal_nonneg
    let α : ℝ := |C| / ((M₁ ^ 2 + M₂ ^ 2) * V + 1)
    have hα : 0 < α :=
      div_pos hC_pos (add_pos_of_nonneg_of_pos (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hV_nn) one_pos)
    have hα_mul : α * (M₁ ^ 2 + M₂ ^ 2) * V ≤ |C| := by
      have hden : 0 < (M₁ ^ 2 + M₂ ^ 2) * V + 1 :=
        add_pos_of_nonneg_of_pos (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hV_nn) one_pos
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [hC_pos]
    let K₀ : ℝ := E / (2 * α)
    let A1 : ℝ := ∫ x in box a b, u (1, x) * phi a b x
    let B : ℝ := ∫ x in box a b, f x * phi a b x
    let T₁ : ℝ := 1 + 2 * (1 + K₀ + |A1 - B|) / |C|
    have hK₀_nn : 0 ≤ K₀ := div_nonneg hE_nn (mul_nonneg two_pos.le hα.le)
    have hT₁_ge : 1 ≤ T₁ := by
      have hnum : 0 ≤ 1 + K₀ + |A1 - B| :=
        add_nonneg (add_nonneg zero_le_one hK₀_nn) (abs_nonneg _)
      have hdiv : 0 ≤ 2 * (1 + K₀ + |A1 - B|) / |C| :=
        div_nonneg (mul_nonneg two_pos.le hnum) hC_pos.le
      exact le_add_of_nonneg_right hdiv
    have hAB_ge : ∀ T : ℝ, T₁ ≤ T →
        1 ≤ |(∫ x in box a b, u (T, x) * phi a b x) - B| := by
      intro T hT
      have hT1 : 1 ≤ T := hT₁_ge.trans hT
      have hid := time_integral_identity hab_le hf hu hT1
      have hbd := time_integral_bound hf hu hcost hM₁ hM₂ hα hT1
      have hA_bd : |(∫ x in box a b, u (T, x) * phi a b x) - A1 - C * (T - 1)| ≤
          K₀ + (|C| / 2) * (T - 1) := by
        rw [hid]
        have hT1_nn : 0 ≤ T - 1 := sub_nonneg.mpr hT1
        have hterm : α * (M₁ ^ 2 + M₂ ^ 2) * V / 2 * (T - 1) ≤ (|C| / 2) * (T - 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα_mul two_pos.le) hT1_nn
        exact hbd.trans (add_le_add le_rfl hterm)
      exact abs_sub_ge_one_of_linear_growth hC_pos hT1 hT hA_bd
    let β : ℝ := 1 / (M₁ ^ 2 * V + 1)
    have hβ : 0 < β :=
      div_pos one_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hV_nn) one_pos)
    let T₂ : ℝ := T₁ + E / β + 1
    have hT12 : T₁ ≤ T₂ := by
      have hdiv : 0 ≤ E / β := div_nonneg hE_nn hβ.le
      have h1 : T₁ ≤ T₁ + E / β := le_add_of_nonneg_right hdiv
      exact h1.trans (le_add_of_nonneg_right zero_le_one)
    have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one hT₁_ge
    have hcost_le := integral_box_le_cost (a := a) (b := b) hf hu hcost hT₁_pos (t₂ := T₂)
    have hsub : Icc T₁ T₂ ×ˢ box a b ⊆ positiveTime (m + 1) := by
      intro p hp; exact lt_of_lt_of_le hT₁_pos hp.1.1
    have hint_u : IntegrableOn (fun p : Spacetime (m + 1) => (u p - f p.2) ^ 2)
        (Ioc T₁ T₂ ×ˢ box a b) volume :=
      ((((hu.continuousOn.sub (hf.continuous.comp continuous_snd).continuousOn).pow 2).mono hsub)
        |>.integrableOn_compact (isCompact_Icc.prod hK_compact)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hint_full : IntegrableOn
        (fun p : Spacetime (m + 1) => (OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2)
        (Ioc T₁ T₂ ×ˢ box a b) volume :=
      (((((continuousOn_residual hu).pow 2).add
        ((hu.continuousOn.sub (hf.continuous.comp continuous_snd).continuousOn).pow 2)).mono hsub)
        |>.integrableOn_compact (isCompact_Icc.prod hK_compact)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hu_le_E : ∫ p in Ioc T₁ T₂ ×ˢ box a b, (u p - f p.2) ^ 2 ≤ E := by
      calc ∫ p in Ioc T₁ T₂ ×ˢ box a b, (u p - f p.2) ^ 2
          ≤ ∫ p in Ioc T₁ T₂ ×ˢ box a b,
              ((OMA.S_mo_363229.residual u p) ^ 2 + (u p - f p.2) ^ 2) :=
            MeasureTheory.setIntegral_mono_on hint_u hint_full
              (measurableSet_Ioc.prod hK_meas) fun p _ =>
                by nlinarith [sq_nonneg (OMA.S_mo_363229.residual u p)]
        _ ≤ E := hcost_le
    rw [Measure.volume_eq_prod] at hint_u hu_le_E
    rw [MeasureTheory.setIntegral_prod _ hint_u] at hu_le_E
    have hint_u' : Integrable (fun p : Spacetime (m + 1) => (u p - f p.2) ^ 2)
        ((volume.restrict (Ioc T₁ T₂)).prod (volume.restrict (box a b))) := by
      rwa [Measure.prod_restrict]
    have hlb : β * (T₂ - T₁) ≤ ∫ t in Ioc T₁ T₂, ∫ x in box a b, (u (t, x) - f x) ^ 2 := by
      have hconst : β * (T₂ - T₁) = ∫ _ in Ioc T₁ T₂, β := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT12, mul_comm]
      rw [hconst]
      refine MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
        hint_u'.integral_prod_left measurableSet_Ioc fun t ht => ?_
      exact slice_sq_lower_bound hf hu hM₁ (lt_of_lt_of_le hT₁_pos ht.1.le) (hAB_ge t ht.1.le)
    have hgt : E < β * (T₂ - T₁) := by
      have hdiff : T₂ - T₁ = E / β + 1 := by
        dsimp only [T₂]; ring
      rw [hdiff, mul_add, mul_div_cancel₀ _ hβ.ne', mul_one]
      exact lt_add_of_pos_right E hβ
    exact not_le_of_gt hgt (hlb.trans hu_le_E)

end

end OMA.P_mo_363229

theorem OMA.solution : type_of% @OMA.S_mo_363229.main := by
  intro n f hf
  have hstat_heat : ClassicalHeat (stationary f) := OMA.P_mo_363229.classicalHeat_stationary hf
  have h1 : (∃ u : Spacetime n → ℝ, ClassicalHeat u ∧ cost f u < ⊤) ↔ ∀ x, lap f x = 0 := by
    constructor
    · rintro ⟨u, hu, hcost⟩
      exact OMA.P_mo_363229.harmonic_of_cost_lt_top hf hu hcost
    · intro hlap
      refine ⟨stationary f, hstat_heat, ?_⟩
      have hzero : cost f (stationary f) = 0 :=
        (OMA.P_mo_363229.cost_eq_zero_iff hf hstat_heat).mpr ⟨hlap, fun _ _ => rfl⟩
      rw [hzero]
      exact ENNReal.zero_lt_top
  have h2 : ∀ u : Spacetime n → ℝ, ClassicalHeat u →
      (cost f u = 0 ↔ (∀ x, lap f x = 0) ∧ EqOn u (stationary f) (positiveTime n)) :=
    fun u hu => OMA.P_mo_363229.cost_eq_zero_iff hf hu
  refine ⟨h1, h2, ?_⟩
  intro u hu
  by_cases hlap : ∀ x, lap f x = 0
  · have hstat_zero : cost f (stationary f) = 0 := (h2 _ hstat_heat).mpr ⟨hlap, fun _ _ => rfl⟩
    constructor
    · intro hmin
      right
      have hle : cost f u ≤ 0 := hstat_zero ▸ hmin (stationary f) hstat_heat
      exact ((h2 u hu).mp (le_antisymm hle zero_le')).2
    · rintro (hnot | heq)
      · exact absurd hlap hnot
      · intro w _
        have hzero : cost f u = 0 := (h2 u hu).mpr ⟨hlap, heq⟩
        rw [hzero]
        exact zero_le'
  · constructor
    · intro _
      left
      exact hlap
    · intro _ w hw
      have hw_top : cost f w = ⊤ := by
        by_contra hlt
        exact hlap (h1.mp ⟨w, hw, lt_top_iff_ne_top.mpr hlt⟩)
      rw [hw_top]
      exact le_top
