import OMAStatements.S_mo_507766

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Interval
open OMA.S_mo_507766

namespace OMA.P_mo_507766

/- The reversal argument follows the method of Gekhtman, Machado, Solan and Yifrach,
The Structure of Almost Stationary Measures, Section 6, https://arxiv.org/abs/2608.01466.
Squared integrals of a finite family of continuous tests replace entropy. -/

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

private theorem continuousFlow (c : ℝ) : Continuous (flow c) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [flow] <;> fun_prop

private theorem continuousUnipotent : Continuous unipotent := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unipotent] <;> fun_prop

private theorem flow_zero (c : ℝ) : flow c 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flow, Matrix.SpecialLinearGroup.coe_one]

private theorem unipotent_zero : unipotent 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent, Matrix.SpecialLinearGroup.coe_one]

private theorem flow_add (c t r : ℝ) : flow c (t + r) = flow c t * flow c r := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  have h₁ : c * (t + r) = c * t + c * r := by ring
  have h₂ : -(c * (t + r)) = -(c * t) + -(c * r) := by ring
  fin_cases i <;> fin_cases j <;>
    simp [flow, Matrix.mul_fin_two, h₁, h₂, Real.exp_add, mul_comm]

private theorem flow_unipotent (c t v : ℝ) :
    flow c t * unipotent v = unipotent (Real.exp (2 * c * t) * v) * flow c t := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  have h : 2 * c * t + -(c * t) = c * t := by ring
  fin_cases i <;> fin_cases j <;>
    simp [flow, unipotent, Matrix.mul_fin_two]
  calc
    Real.exp (c * t) * v = Real.exp (2 * c * t + -(c * t)) * v := by rw [h]
    _ = Real.exp (2 * c * t) * v * Real.exp (-(c * t)) := by rw [Real.exp_add]; ring

private theorem rescale (μ : ProbabilityMeasure X) (g : G) (η : ℝ)
    (hg : ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |(∫ x, f (g • x) ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤ η)
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 < M) (hb : ∀ x, |f x| ≤ M) :
    |(∫ x, f (g • x) ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤ M * η := by
  have hh := hg (fun x => M⁻¹ * f x) (measurable_const.mul hf) (fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM), ← div_eq_inv_mul]
    exact (div_le_one hM).mpr (hb x))
  change |(∫ x, M⁻¹ * f (g • x) ∂(μ : Measure X)) -
    ∫ x, M⁻¹ * f x ∂(μ : Measure X)| ≤ η at hh
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hM),
    ← div_eq_inv_mul] at hh
  simpa only [mul_comm] using (div_le_iff₀ hM).mp hh

private theorem shift_control {ell : G → ℝ} (hell : Continuous ell) (hzero : ell 1 = 0)
    (c M : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (μ : ProbabilityMeasure X) (ε : ℝ),
      AlmostInvariant ell μ ε → ∀ t : ℝ, |t| ≤ M →
      ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |(∫ x, f (flow c t • x) ∂(μ : Measure X)) -
        ∫ x, f x ∂(μ : Measure X)| ≤ (N : ℝ) * ε := by
  have hlt : ∀ᶠ s : ℝ in 𝓝 0, ell (flow c s) < 1 := by
    have h := (hell.comp (continuousFlow c)).continuousAt (x := (0 : ℝ))
    have hz : ell (flow c 0) < 1 := by rw [flow_zero, hzero]; norm_num
    exact h.eventually (gt_mem_nhds hz)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (M / r))
  have hn₀ : (0 : ℝ) < n := by linarith [lt_of_le_of_lt (le_max_left 1 (M/r)) hn]
  refine ⟨n, by exact_mod_cast hn₀, ?_⟩
  intro μ ε hμ t ht f hf hbf
  let a := t / (n : ℝ)
  have ha : a ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, show a = t / (n : ℝ) from rfl,
      abs_div, abs_of_pos hn₀, div_lt_iff₀ hn₀]
    have hn' := (div_lt_iff₀ hr).mp (lt_of_le_of_lt (le_max_right 1 (M/r)) hn)
    linarith
  have hs : flow c a ∈ PBall ell := ⟨by simp [flow], le_of_lt (hball ha)⟩
  let J := fun k : ℕ => ∫ x, f (flow c ((k : ℝ) * a) • x) ∂(μ : Measure X)
  have hstep (k : ℕ) : |J (k + 1) - J k| ≤ ε := by
    have hh := hμ _ hs (fun x => f (flow c ((k : ℝ) * a) • x))
      (hf.comp ((continuous_const.smul continuous_id :
        Continuous (fun x : X => flow c ((k : ℝ) * a) • x))).measurable)
      (fun x => hbf _)
    simpa [J, Nat.cast_succ, add_mul, ← mul_smul, ← flow_add] using hh
  have hb (k : ℕ) : |J k - J 0| ≤ (k : ℝ) * ε := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        |J (k + 1) - J 0| = |(J (k + 1) - J k) + (J k - J 0)| := by congr 1 <;> ring
        _ ≤ |J (k + 1) - J k| + |J k - J 0| := abs_add_le ..
        _ ≤ ε + (k : ℝ) * ε := add_le_add (hstep k) ih
        _ = (↑(k + 1) : ℝ) * ε := by push_cast; ring
  have hna : (n : ℝ) * a = t := by dsimp [a]; field_simp
  simpa [J, hna, flow_zero] using hb n

private noncomputable def avg (c T : ℝ) (f : BoundedContinuousFunction X ℝ) (x : X) : ℝ :=
  (∫ t in (0 : ℝ)..T, f (flow c t • x)) / T

private theorem avg_cont (c T : ℝ) (f : BoundedContinuousFunction X ℝ) : Continuous (avg c T f) := by
  unfold avg
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact f.continuous.comp (((continuousFlow c).comp continuous_snd).smul continuous_fst)

private theorem avg_abs (c T : ℝ) (f : BoundedContinuousFunction X ℝ) (x : X) (hT : 0 < T) :
    |avg c T f x| ≤ ‖f‖ := by
  rw [avg, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hT] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (f := fun t => f (flow c t • x))
      (fun t _ => BoundedContinuousFunction.norm_coe_le_norm f (flow c t • x)))

private theorem avg_eq_integral (c T : ℝ) (hT : 0 < T) (f : BoundedContinuousFunction X ℝ) (x : X) :
    (∫ y, f y ∂(orbitAverage c T hT x : Measure X)) = avg c T f x := by
  unfold orbitAverage
  have hcont : Continuous (fun t : ℝ => flow c t • x) := (continuousFlow c).smul continuous_const
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map hcont.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  change (∫ t, f (flow c t • x) ∂cond volume (Ioc 0 T)) = _
  rw [ProbabilityTheory.cond, integral_smul_measure,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le]
  simp [div_eq_inv_mul, avg, intervalIntegral.integral_of_le hT.le]

private theorem orbit_cont (c T : ℝ) (hT : 0 < T) :
    Continuous (orbitAverage c T hT : X → ProbabilityMeasure X) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  simp_rw [avg_eq_integral]
  exact avg_cont c T f

private theorem avg_reverse (c T : ℝ) (f : BoundedContinuousFunction X ℝ) (x : X) :
    avg (-c) T f x = avg c T f (flow c (-T) • x) := by
  have heq (t : ℝ) : flow (-c) t = flow c (-t) := by
    apply Subtype.ext
    simp only [flow, neg_mul, mul_neg]
  unfold avg
  simp_rw [heq, ← mul_smul, ← flow_add]
  rw [intervalIntegral.integral_comp_neg (fun t => f (flow c t • x)),
    intervalIntegral.integral_comp_add_right (fun t => f (flow c t • x))]
  simp

private theorem avg_double (c T : ℝ) (hT : 0 < T) (f : BoundedContinuousFunction X ℝ) (x : X) :
    avg c (2 * T) f (flow c (-T) • x) =
      (avg c T f x + avg (-c) T f x) / 2 := by
  have hf : Continuous (fun t : ℝ => f (flow c t • x)) :=
    f.continuous.comp ((continuousFlow c).smul continuous_const)
  rw [avg_reverse]
  unfold avg
  simp_rw [← mul_smul, ← flow_add]
  rw [intervalIntegral.integral_comp_add_right (fun t => f (flow c t • x)),
    intervalIntegral.integral_comp_add_right (fun t => f (flow c t • x))]
  simp only [zero_add, add_neg_cancel]
  rw [show 2 * T + -T = T by ring, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-T) 0) (hf.intervalIntegrable 0 T)]
  ring

variable [CompactSpace X] [T2Space X]

private theorem finite_tests (d : WeakDistance X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (BoundedContinuousFunction X ℝ), ∀ μ ν : ProbabilityMeasure X, δ ≤ d.dist μ ν →
      ∃ f ∈ S, 1 < |(∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)| := by
  let A := {p : ProbabilityMeasure X × ProbabilityMeasure X | δ ≤ d.dist p.1 p.2}
  let D := fun (f : BoundedContinuousFunction X ℝ) (p : ProbabilityMeasure X × ProbabilityMeasure X) =>
    (∫ x, f x ∂(p.1 : Measure X)) - ∫ x, f x ∂(p.2 : Measure X)
  let U := fun f => {p | 1 < |D f p|}
  have hA : IsCompact A := (isClosed_le continuous_const d.continuous_dist).isCompact
  have hU (f : BoundedContinuousFunction X ℝ) : IsOpen (U f) := by
    have h := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
    exact isOpen_lt continuous_const (((h.comp continuous_fst).sub
      (h.comp continuous_snd)).abs)
  have hcover : A ⊆ ⋃ f, U f := by
    intro p hp
    have hδp : δ ≤ d.dist p.1 p.2 := hp
    have hdiff : ∃ f, D f p ≠ 0 := by
      by_contra! hh
      have hlim : Tendsto (fun _ : Unit => p.1) ⊤ (𝓝 p.2) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun f => by
          have heq := sub_eq_zero.mp (hh f)
          rw [heq]
          exact tendsto_const_nhds)
      have ht : Tendsto (fun _ : Unit => (p.1, p.1)) ⊤ (𝓝 (p.1, p.2)) :=
        tendsto_const_nhds.prodMk_nhds hlim
      have heq : d.dist p.1 p.1 = d.dist p.1 p.2 :=
        tendsto_nhds_unique tendsto_const_nhds (d.continuous_dist.continuousAt.tendsto.comp ht)
      linarith [d.self p.1]
    obtain ⟨f, hf⟩ := hdiff
    have hpos : 0 < |D f p| := abs_pos.mpr hf
    refine mem_iUnion.mpr ⟨(2 / |D f p|) • f, ?_⟩
    change 1 < |D ((2 / |D f p|) • f) p|
    have hscale : D ((2 / |D f p|) • f) p = (2 / |D f p|) * D f p := by
      simp [D, BoundedContinuousFunction.smul_apply, integral_const_mul, mul_sub]
    rw [hscale, abs_mul, abs_of_pos (div_pos (by norm_num) hpos),
      div_mul_cancel₀ _ hpos.ne']
    norm_num
  obtain ⟨S, hS⟩ := hA.elim_finite_subcover U hU hcover
  refine ⟨S, fun μ ν h => ?_⟩
  have hp : (μ, ν) ∈ A := h
  obtain ⟨f, hf⟩ := mem_iUnion.mp (hS hp)
  obtain ⟨hm, hw⟩ := mem_iUnion.mp hf
  exact ⟨f, hm, hw⟩

private noncomputable def energy (μ : ProbabilityMeasure X) (c T : ℝ) (f : BoundedContinuousFunction X ℝ) :=
  ∫ x, avg c T f x ^ 2 ∂(μ : Measure X)

private noncomputable def variance (μ : ProbabilityMeasure X) (c T : ℝ) (f : BoundedContinuousFunction X ℝ) :=
  ∫ x, (avg c T f x - avg (-c) T f x) ^ 2 ∂(μ : Measure X)

private noncomputable def bound (f : BoundedContinuousFunction X ℝ) : ℝ := (‖f‖ + 1) ^ 2

private theorem bound_pos (f : BoundedContinuousFunction X ℝ) : 0 < bound f := by
  exact sq_pos_of_pos (by positivity)

private theorem avg_sq_bound (c T : ℝ) (hT : 0 < T) (f : BoundedContinuousFunction X ℝ) (x : X) :
    |avg c T f x ^ 2| ≤ bound f := by
  have h := avg_abs c T f x hT
  rw [abs_pow]
  unfold bound
  gcongr
  linarith

private theorem energy_bounds (μ : ProbabilityMeasure X) (c T : ℝ) (hT : 0 < T)
    (f : BoundedContinuousFunction X ℝ) : 0 ≤ energy μ c T f ∧ energy μ c T f ≤ bound f := by
  refine ⟨integral_nonneg fun x => sq_nonneg _, ?_⟩
  unfold energy
  calc
    _ ≤ ∫ _ : X, bound f ∂(μ : Measure X) :=
      integral_mono (((avg_cont c T f).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const _) (fun x => le_trans (le_abs_self _) (avg_sq_bound c T hT f x))
    _ = _ := by simp

/-- Splitting an average at its midpoint expresses the disagreement between
the two half averages as a decrease in squared energy, up to the shift error. -/
private theorem variance_le (μ : ProbabilityMeasure X) (c T : ℝ) (hT : 0 < T)
    (f : BoundedContinuousFunction X ℝ) (η : ℝ)
    (hshift : ∀ f : X → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |(∫ x, f (flow c (-T) • x) ∂(μ : Measure X)) -
        ∫ x, f x ∂(μ : Measure X)| ≤ η) :
    variance μ c T f ≤ 4 * (energy μ c T f - energy μ c (2 * T) f) + 6 * bound f * η := by
  let m := (μ : Measure X)
  have hT₂ : 0 < 2 * T := by positivity
  let F := fun x => avg c T f x ^ 2
  let B := fun x => avg (-c) T f x ^ 2
  let C := fun x => avg c (2 * T) f (flow c (-T) • x) ^ 2
  have hF : Integrable F m := ((avg_cont c T f).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : Integrable B m := ((avg_cont (-c) T f).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC : Integrable C m := (((avg_cont c (2 * T) f).comp
    (continuous_const.smul continuous_id)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrev := rescale μ (flow c (-T)) η hshift ((avg_cont c T f).pow 2).measurable
    (bound_pos f) (avg_sq_bound c T hT f)
  have hdbl := rescale μ (flow c (-T)) η hshift ((avg_cont c (2 * T) f).pow 2).measurable
    (bound_pos f) (avg_sq_bound c (2 * T) hT₂ f)
  have h₁ : (∫ x, B x ∂m) ≤ energy μ c T f + bound f * η := by
    change |(∫ x, avg c T f (flow c (-T) • x) ^ 2 ∂m) -
      ∫ x, avg c T f x ^ 2 ∂m| ≤ _ at hrev
    simp only [← avg_reverse] at hrev
    have h := (abs_le.mp hrev).2
    dsimp [B, energy]
    linarith
  have h₂ : energy μ c (2 * T) f - bound f * η ≤ ∫ x, C x ∂m := by
    change |(∫ x, C x ∂m) - energy μ c (2 * T) f| ≤ _ at hdbl
    have h := (abs_le.mp hdbl).1
    linarith
  have hpoint (x : X) :
      (avg c T f x - avg (-c) T f x) ^ 2 = 2 * F x + 2 * B x - 4 * C x := by
    dsimp [F, B, C]
    rw [avg_double c T hT]
    ring
  unfold variance
  simp_rw [hpoint]
  have hsum : Integrable (fun x => 2 * F x + 2 * B x) m :=
    (hF.const_mul 2).add (hB.const_mul 2)
  rw [integral_sub hsum (hC.const_mul 4), integral_add (hF.const_mul 2) (hB.const_mul 2)]
  simp only [integral_const_mul]
  change 2 * energy μ c T f + 2 * (∫ x, B x ∂m) - 4 * (∫ x, C x ∂m) ≤ _
  linarith

/-- The bounded energy cannot decrease by a fixed amount at every dyadic scale. -/
private theorem small_variance (ell : G → ℝ) (hell : Continuous ell) (hzero : ell 1 = 0)
    (c A r : ℝ) (hA : 0 < A) (hr : 0 < r) (S : Finset (BoundedContinuousFunction X ℝ)) :
    ∃ (ε₀ : ℝ) (n : ℕ), 0 < ε₀ ∧ 0 < n ∧
      ∀ (μ : ProbabilityMeasure X) (ε : ℝ), ε ≤ ε₀ → AlmostInvariant ell μ ε →
        ∃ k < n, ∑ f ∈ S, variance μ c (A * 2 ^ k) f ≤ r := by
  let L := (∑ f ∈ S, bound f) + 1
  have hL : 0 < L := by
    dsimp [L]
    have h := Finset.sum_nonneg (s := S) (fun f _ => (bound_pos f).le)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * L / r)
  have hn' := (div_lt_iff₀ hr).mp hn
  have hnpos : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hn'
    linarith
  obtain ⟨N, hN, hshift⟩ := shift_control (X := X) hell hzero c (A * 2 ^ n)
  let ε₀ := r / (12 * L * N)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨ε₀, n, hε₀, hnpos, ?_⟩
  intro μ ε hε hμ
  let T := fun k : ℕ => A * (2 : ℝ) ^ k
  have hT (k : ℕ) : 0 < T k := by dsimp [T]; positivity
  have hmono (k : ℕ) (hk : k < n) : |-(T k)| ≤ A * 2 ^ n := by
    rw [abs_neg, abs_of_pos (hT k)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk.le) hA.le
  have hsucc (k : ℕ) : T (k + 1) = 2 * T k := by dsimp [T]; rw [pow_succ]; ring
  let E := fun k => ∑ f ∈ S, energy μ c (T k) f
  have hE₀ : E 0 ≤ L := (Finset.sum_le_sum fun f _ =>
    (energy_bounds μ c (T 0) (hT 0) f).2).trans (le_add_of_nonneg_right zero_le_one)
  have hE (k : ℕ) : 0 ≤ E k :=
    Finset.sum_nonneg fun f _ => (energy_bounds μ c (T k) (hT k) f).1
  have hη : 0 ≤ (N : ℝ) * ε := by
    have hz := hμ 1 (by simp [PBall, Matrix.SpecialLinearGroup.coe_one, hzero]) (fun _ => 0)
      measurable_const (by simp)
    simp at hz
    positivity
  have hstage (k : ℕ) (hk : k < n) :
      (∑ f ∈ S, variance μ c (T k) f) ≤
        4 * (E k - E (k + 1)) + 6 * L * ((N : ℝ) * ε) := by
    calc
      _ ≤ ∑ f ∈ S, (4 * (energy μ c (T k) f - energy μ c (T (k + 1)) f) +
          6 * bound f * ((N : ℝ) * ε)) := Finset.sum_le_sum fun f _ => by
        rw [hsucc]
        exact variance_le μ c (T k) (hT k) f _ (hshift μ ε hμ _ (hmono k hk))
      _ = 4 * (E k - E (k + 1)) + 6 * (∑ f ∈ S, bound f) * ((N : ℝ) * ε) := by
        simp only [E, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_mul]
      _ ≤ _ := by
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num : (0 : ℝ) ≤ 6)) hη) _
  have hbudget : 6 * L * ((N : ℝ) * ε) ≤ r / 2 := by
    calc
      _ ≤ 6 * L * ((N : ℝ) * ε₀) := by gcongr
      _ = r / 2 := by dsimp [ε₀]; field_simp; ring
  by_contra! ha
  have hdrop (k : ℕ) (hk : k < n) : r / 8 < E k - E (k + 1) := by
    have := hstage k hk
    have := ha k hk
    linarith
  have hsum (k : ℕ) (hk : k ≤ n) : (k : ℝ) * (r / 8) ≤ E 0 - E k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hdrop k (by omega)
      push_cast
      linarith [ih (by omega)]
  nlinarith [hsum n le_rfl, hE n]

/-- Backward flow contracts the unipotent displacement. Compactness makes the
resulting continuity estimate uniform in the starting point. -/
private theorem backward_tests (c : ℝ) (hc : 0 < c) (R : ℝ) (f : BoundedContinuousFunction X ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ x : X, ∀ v : ℝ, |v| ≤ R →
      |avg (-c) T f x - avg (-c) T f (unipotent v • x)| ≤ 1 := by
  have hcont : Continuous (fun p : ℝ × X => |f p.2 - f (unipotent p.1 • p.2)|) :=
    ((f.continuous.comp continuous_snd).sub (f.continuous.comp
      ((continuousUnipotent.comp continuous_fst).smul continuous_snd))).abs
  have hnear : ∀ᶠ u : ℝ in 𝓝 0, ∀ x : X, |f x - f (unipotent u • x)| < 1 / 2 := by
    have h := (isCompact_univ (X := X)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun u x => |f x - f (unipotent u • x)| < 1 / 2)
      (fun x _ => hcont.continuousAt.eventually (gt_mem_nhds (by simp [unipotent_zero])))
    filter_upwards [h] with u hu x using hu x (mem_univ _)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hlim : Tendsto (fun t : ℝ => Real.exp (2 * (-c) * t) * R) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => 2 * c * t) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (show 0 < 2 * c by positivity)).mpr tendsto_id
    simpa [Function.comp_def, mul_neg, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const R
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hρ))
  let A := max 1 a
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (max A (4 * ‖f‖ * A))] with T hT x v hv
  have hAT := (le_max_left _ _).trans hT
  have hTpos := hA.trans_le hAT
  let g := fun t : ℝ => f (flow (-c) t • x) - f (flow (-c) t • (unipotent v • x))
  have h₁ : Continuous (fun t : ℝ => f (flow (-c) t • x)) :=
    f.continuous.comp ((continuousFlow _).smul continuous_const)
  have h₂ : Continuous (fun t : ℝ => f (flow (-c) t • (unipotent v • x))) :=
    f.continuous.comp ((continuousFlow _).smul continuous_const)
  have hg : Continuous g := h₁.sub h₂
  have hb₁ (t : ℝ) : ‖g t‖ ≤ 2 * ‖f‖ := by
    exact (norm_sub_le _ _).trans (by
      linarith [f.norm_coe_le_norm (flow (-c) t • x),
        f.norm_coe_le_norm (flow (-c) t • (unipotent v • x))])
  have hb₂ (t : ℝ) (ht : t ∈ Ι A T) : ‖g t‖ ≤ 1 / 2 := by
    rw [uIoc_of_le hAT] at ht
    have hat := ha t ((le_max_right 1 a).trans ht.1.le)
    have hmem : Real.exp (2 * (-c) * t) * v ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans_lt hat
    have hh := hball hmem (flow (-c) t • x)
    dsimp [g]
    rw [← mul_smul, flow_unipotent, mul_smul]
    exact hh.le
  have hfirst := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := A) (f := g) (fun t _ => hb₁ t)
  have hlast := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) hb₂
  rw [sub_zero, abs_of_pos hA] at hfirst
  rw [abs_of_nonneg (sub_nonneg.mpr hAT)] at hlast
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 A) (hg.intervalIntegrable A T)
  have htot : ‖∫ t in (0 : ℝ)..T, g t‖ ≤ T := by
    rw [← hsplit]
    have hsum := norm_add_le (∫ t in (0 : ℝ)..A, g t) (∫ t in A..T, g t)
    linarith [(le_max_right A (4 * ‖f‖ * A)).trans hT, hA]
  unfold avg
  rw [← sub_div, abs_div, abs_of_pos hTpos, div_le_one hTpos,
    ← intervalIntegral.integral_sub (μ := volume)
      (h₁.intervalIntegrable 0 T) (h₂.intervalIntegrable 0 T)]
  exact htot

private theorem ball_data (ell : G → ℝ) (hell : Continuous ell) (hzero : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) :
    ∃ R : ℝ, (∀ v ∈ VBall ell, |v| ≤ R) ∧ MeasurableSet (VBall ell) ∧
      IsProbabilityMeasure (cond volume (VBall ell)) ∧
      cond volume (VBall ell) (VBall ell) = 1 := by
  have hcoord : Continuous (fun g : G => g 0 1) :=
    (continuous_apply (1 : Fin 2)).comp
      (Matrix.SpecialLinearGroup.continuous_apply id continuous_id 0)
  obtain ⟨R, hR⟩ := hball.exists_bound_of_continuousOn hcoord.continuousOn
  have hb (v : ℝ) (hv : v ∈ VBall ell) : |v| ≤ R := by
    simpa [unipotent, Real.norm_eq_abs] using hR (unipotent v) hv
  have hV : MeasurableSet (VBall ell) :=
    (isClosed_le (hell.comp continuousUnipotent) continuous_const).measurableSet
  have hfinite : volume (VBall ell) ≠ ∞ := by
    apply ne_of_lt
    exact (measure_mono (show VBall ell ⊆ Icc (-R) R from fun v hv => abs_le.mp (hb v hv))).trans_lt
      (by simp [Real.volume_Icc])
  have hnear : ∀ᶠ u : ℝ in 𝓝 0, ell (unipotent u) < 1 :=
    (hell.comp continuousUnipotent).continuousAt.eventually
      (gt_mem_nhds (by simp [unipotent_zero, hzero]))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hpos : volume (VBall ell) ≠ 0 := ne_of_gt (by
    have hsub : Metric.ball (0 : ℝ) ρ ⊆ VBall ell := by
      intro v hv
      have hh : ell (unipotent v) < 1 := hρsub hv
      exact hh.le
    exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hρ⟩).trans_le (measure_mono hsub))
  exact ⟨R, hb, hV, cond_isProbabilityMeasure_of_finite hpos hfinite, cond_apply_self hpos hfinite⟩

private theorem backward_close (ell : G → ℝ) (c : ℝ) (hc : 0 < c)
    (d : WeakDistance X) (δ R : ℝ) (hr : ∀ v ∈ VBall ell, |v| ≤ R)
    (S : Finset (BoundedContinuousFunction X ℝ))
    (hS : ∀ μ ν : ProbabilityMeasure X, δ ≤ d.dist μ ν →
      ∃ f ∈ S, 1 < |(∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)|) :
    ∃ A : ℝ, ∀ T ≥ A, ∀ (hT : 0 < T) (x : X) (v : ℝ), v ∈ VBall ell →
      d.dist (orbitAverage (-c) T hT x) (orbitAverage (-c) T hT (unipotent v • x)) < δ := by
  have he := S.eventually_all.mpr (fun f _ => backward_tests c hc R f)
  obtain ⟨A, hA⟩ := eventually_atTop.mp he
  refine ⟨A, fun T hAT hT x v hv => lt_of_not_ge (fun h => ?_)⟩
  obtain ⟨f, hf, hlt⟩ := hS _ _ h
  simp only [avg_eq_integral] at hlt
  exact (not_lt_of_ge (hA T hAT f hf x v (hr v hv))) hlt

private theorem bad_measure (d : WeakDistance X) (μ : ProbabilityMeasure X) (c T δ : ℝ)
    (hT : 0 < T) (S : Finset (BoundedContinuousFunction X ℝ))
    (hS : ∀ μ ν : ProbabilityMeasure X, δ ≤ d.dist μ ν →
      ∃ f ∈ S, 1 < |(∫ x, f x ∂(μ : Measure X)) - ∫ x, f x ∂(ν : Measure X)|) :
    (μ : Measure X).real {x | δ ≤ d.dist (orbitAverage c T hT x) (orbitAverage (-c) T hT x)}
      ≤ ∑ f ∈ S, variance μ c T f := by
  classical
  let m := (μ : Measure X)
  let B := {x | δ ≤ d.dist (orbitAverage c T hT x) (orbitAverage (-c) T hT x)}
  let F := fun (f : BoundedContinuousFunction X ℝ) x => (avg c T f x - avg (-c) T f x) ^ 2
  have hB : MeasurableSet B := (isClosed_le continuous_const (d.continuous_dist.comp
    ((orbit_cont c T hT).prodMk (orbit_cont (-c) T hT)))).measurableSet
  have hF (f) : Integrable (F f) m :=
    (((avg_cont c T f).sub (avg_cont (-c) T f)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change m.real B ≤ _
  calc
    m.real B = ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂m := by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x, ∑ f ∈ S, F f x ∂m := by
      refine integral_mono ((integrable_const _).indicator hB)
        (integrable_finsetSum S (fun f _ => hF f)) (fun x => ?_)
      by_cases hx : x ∈ B
      · obtain ⟨f, hf, hlt⟩ := hS _ _ hx
        simp only [avg_eq_integral] at hlt
        rw [indicator_of_mem hx]
        exact (show (1 : ℝ) ≤ F f x by dsimp [F]; rw [← sq_abs]; exact one_le_pow₀ hlt.le).trans
            (Finset.single_le_sum (f := fun j => F j x) (fun j _ => sq_nonneg _) hf)
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg (fun f _ => sq_nonneg _)
    _ = _ := integral_finsetSum _ (fun f _ => hF f)

private theorem almost_preimage {ell : G → ℝ} {μ : ProbabilityMeasure X} {ε : ℝ}
    (hμ : AlmostInvariant ell μ ε) {v : ℝ} (hv : v ∈ VBall ell)
    {B : Set X} (hB : MeasurableSet B) :
    (μ : Measure X).real ((fun x : X => unipotent v • x) ⁻¹' B) ≤
      (μ : Measure X).real B + ε := by
  classical
  have hg : unipotent v ∈ PBall ell := ⟨by simp [unipotent], hv⟩
  have ha : Measurable (fun x : X => unipotent v • x) :=
    (continuous_const.smul continuous_id).measurable
  let z := B.indicator (fun _ : X => (1 : ℝ))
  have hz : ∀ x, |z x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ B <;> simp [z, hx]
  have hh := hμ _ hg z (measurable_const.indicator hB) hz
  have hmap : (fun x : X => z (unipotent v • x)) =
      ((fun x : X => unipotent v • x) ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : unipotent v • x ∈ B <;> simp [z, hx]
  rw [hmap, integral_indicator (ha hB)] at hh
  simp only [z, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] at hh
  exact (sub_le_iff_le_add.mp (abs_le.mp hh).2).trans_eq (add_comm _ _)

/-- Integrate the measure of bad unipotents over the starting point and then
apply Markov's inequality to select starting points with a small bad fiber. -/
private theorem qm_from_bad_set (ell : G → ℝ) (c T δ α ε : ℝ) (hT : 0 < T)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hε : ε ≤ α ^ 2 / 4) (d : WeakDistance X)
    (μ : ProbabilityMeasure X) (hμ : AlmostInvariant ell μ ε)
    (hV : MeasurableSet (VBall ell))
    (hm : IsProbabilityMeasure (ProbabilityTheory.cond volume (VBall ell)))
    (hmV : ProbabilityTheory.cond volume (VBall ell) (VBall ell) = 1)
    (B : Set X) (hB : MeasurableSet B) (hBsmall : (μ : Measure X).real B ≤ α ^ 2 / 4)
    (hgood : ∀ x ∉ B, d.dist (orbitAverage c T hT x) (orbitAverage (-c) T hT x) ≤ δ)
    (hback : ∀ (x : X) (v : ℝ), v ∈ VBall ell →
      d.dist (orbitAverage (-c) T hT x) (orbitAverage (-c) T hT (unipotent v • x)) ≤ δ) :
    QuantitativeMautner ell c d μ (1 - α) T (3 * δ) hT := by
  let m := ProbabilityTheory.cond volume (VBall ell)
  letI : IsProbabilityMeasure m := hm
  let l := (μ : Measure X)
  let C := {p : X × ℝ | p.2 ∈ VBall ell ∧ unipotent p.2 • p.1 ∈ B}
  have hc : MeasurableSet C := (measurable_snd hV).inter
    (((continuousUnipotent.comp continuous_snd).smul continuous_fst).measurable hB)
  let b := fun x : X => m.real (Prod.mk x ⁻¹' C)
  let b' := fun v : ℝ => l.real ((fun x => (x, v)) ⁻¹' C)
  have hb : Measurable b := (measurable_measure_prodMk_left hc).ennreal_toReal
  have hb' : Measurable b' := (measurable_measure_prodMk_right hc).ennreal_toReal
  have hb'_le (v : ℝ) : b' v ≤ α ^ 2 / 2 := by
    by_cases hv : v ∈ VBall ell
    · have h := almost_preimage hμ hv hB
      have hC : (fun x : X => (x, v)) ⁻¹' C = (fun x : X => unipotent v • x) ⁻¹' B := by
        ext x
        simp [C, hv]
      dsimp [b']
      rw [hC]
      dsimp [l]
      linarith
    · have hC : (fun x : X => (x, v)) ⁻¹' C = ∅ := by
        ext x
        simp [C, hv]
      simp only [b', hC, measureReal_empty]
      positivity
  have hb_int : Integrable b l := integrable_of_le_of_le hb.aestronglyMeasurable
    (ae_of_all _ fun _ => measureReal_nonneg) (ae_of_all _ fun _ => measureReal_le_one)
    (integrable_const (0 : ℝ)) (integrable_const (1 : ℝ))
  have hb'_int : Integrable b' m := integrable_of_le_of_le hb'.aestronglyMeasurable
    (ae_of_all _ fun _ => measureReal_nonneg) (ae_of_all _ hb'_le)
    (integrable_const (0 : ℝ)) (integrable_const (α ^ 2 / 2))
  have hprod : (∫ x, b x ∂l) = ∫ v, b' v ∂m := by
    have hleft : (l.prod m).real C = ∫ x, b x ∂l := by
      rw [Measure.real, Measure.prod_apply hc]
      exact (integral_toReal (measurable_measure_prodMk_left hc).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)).symm
    have hright : (l.prod m).real C = ∫ v, b' v ∂m := by
      rw [Measure.real, Measure.prod_apply_symm hc]
      exact (integral_toReal (measurable_measure_prodMk_right hc).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)).symm
    exact hleft.symm.trans hright
  have hmean : (∫ x, b x ∂l) ≤ α ^ 2 / 2 := by
    rw [hprod]
    simpa using integral_mono hb'_int (integrable_const (α ^ 2 / 2)) hb'_le
  let D := {x | α ≤ b x}
  have hD : MeasurableSet D := measurableSet_le measurable_const hb
  have hmark : l.real D ≤ α / 2 := by
    have hh := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all l (fun x => show 0 ≤ b x from measureReal_nonneg)) hb_int α
    change α * l.real D ≤ _ at hh
    have heq : α * (α / 2) = α ^ 2 / 2 := by ring
    apply le_of_mul_le_mul_left _ hα
    linarith
  let S := (B ∪ D)ᶜ
  have hS : MeasurableSet S := (hB.union hD).compl
  refine ⟨S, hS, (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr ?_, ?_⟩
  · change 1 - α ≤ l.real S
    rw [show S = (B ∪ D)ᶜ from rfl, probReal_compl_eq_one_sub (hB.union hD)]
    have hu := measureReal_union_le (μ := l) B D
    have hs : α ^ 2 ≤ α := by nlinarith
    change l.real B ≤ _ at hBsmall
    linarith
  · intro x hx
    let W := Prod.mk x ⁻¹' C
    have hW : MeasurableSet W := measurable_prodMk_left hc
    have hWsub : W ⊆ VBall ell := fun v hv => hv.1
    have hxB : x ∉ B := fun h => hx (Or.inl h)
    have hxD : ¬α ≤ b x := fun h => hx (Or.inr h)
    refine ⟨VBall ell \ W, hV.diff hW, sdiff_subset,
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr ?_, ?_⟩
    · change 1 - α ≤ m.real (VBall ell \ W)
      rw [measureReal_sdiff hWsub hW]
      have heq : m.real (VBall ell) = 1 := by simp [Measure.real, m, hmV]
      rw [heq]
      exact sub_le_sub_left (lt_of_not_ge hxD).le 1
    · intro v hv
      have hvB : unipotent v • x ∉ B := fun hy => hv.2 ⟨hv.1, hy⟩
      have h₁ := hgood x hxB
      have h₂ := hback x v hv.1
      have h₃ := hgood _ hvB
      let A := orbitAverage c T hT x
      let A' := orbitAverage c T hT (unipotent v • x)
      let B₁ := orbitAverage (-c) T hT x
      let B₂ := orbitAverage (-c) T hT (unipotent v • x)
      change d.dist A A' ≤ _
      calc
        _ ≤ d.dist A B₁ + (d.dist B₁ B₂ + d.dist B₂ A') :=
          (d.triangle A B₁ A').trans (add_le_add_right (d.triangle B₁ B₂ A') _)
        _ = d.dist A B₁ + (d.dist B₁ B₂ + d.dist A' B₂) := by rw [d.symm B₂ A']
        _ ≤ _ := by
          change d.dist A B₁ ≤ δ at h₁
          change d.dist B₁ B₂ ≤ δ at h₂
          change d.dist A' B₂ ≤ δ at h₃
          linarith

private theorem precision_stage (ell : G → ℝ) (hell : Continuous ell) (hzero : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) (c : ℝ) (hc : 0 < c)
    (d : WeakDistance X) (M α : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ ε₀ > 0, ∀ (ε : ℝ) (μ : ProbabilityMeasure X), ε ≤ ε₀ →
      ∃ T : ℝ, ∃ hT : 0 < T, M ≤ T ∧ (AlmostInvariant ell μ ε →
        QuantitativeMautner ell c d μ (1 - α) T α hT) := by
  let δ := α / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R, hR, hV, hm, hmV⟩ := ball_data ell hell hzero hball
  obtain ⟨S, hS⟩ := finite_tests d hδ
  obtain ⟨A₀, hA₀⟩ := backward_close ell c hc d δ R hR S hS
  let A := max 1 (max A₀ M)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hα₂ : 0 < α ^ 2 / 4 := by positivity
  obtain ⟨ε₁, n, hε₁, _, hn⟩ := small_variance ell hell hzero c A _ hA hα₂ S
  refine ⟨min ε₁ (α ^ 2 / 4), lt_min hε₁ hα₂, ?_⟩
  intro ε μ hε
  classical
  by_cases hμ : AlmostInvariant ell μ ε
  · obtain ⟨k, hk, hvar⟩ := hn μ ε (hε.trans (min_le_left _ _)) hμ
    let T := A * (2 : ℝ) ^ k
    have hAT : A ≤ T := by
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (n := k)) hA.le
      simpa [T] using h
    have hT : 0 < T := hA.trans_le hAT
    refine ⟨T, hT, (le_max_right A₀ M).trans ((le_max_right 1 _).trans hAT), fun _ => ?_⟩
    let B := {x | δ ≤ d.dist (orbitAverage c T hT x) (orbitAverage (-c) T hT x)}
    have hB : MeasurableSet B := (isClosed_le continuous_const (d.continuous_dist.comp
      ((orbit_cont c T hT).prodMk (orbit_cont (-c) T hT)))).measurableSet
    have hsmall : (μ : Measure X).real B ≤ α ^ 2 / 4 :=
      (bad_measure d μ c T δ hT S hS).trans hvar
    have hgo (x : X) (hx : x ∉ B) :
        d.dist (orbitAverage c T hT x) (orbitAverage (-c) T hT x) ≤ δ :=
      (lt_of_not_ge hx).le
    have hbwd (x : X) (v : ℝ) (hv : v ∈ VBall ell) :=
      (hA₀ T ((le_max_left A₀ M).trans ((le_max_right 1 _).trans hAT)) hT x v hv).le
    convert qm_from_bad_set ell c T δ α ε hT hα hα₁
      (hε.trans (min_le_right _ _)) d μ hμ hV hm hmV B hB hsmall hgo hbwd using 1 <;>
      dsimp [δ] <;> ring
  · exact ⟨A, hA, (le_max_right A₀ M).trans (le_max_right 1 _),
      fun h => (hμ h).elim⟩

private theorem trivial_stage (ell : G → ℝ) (hell : Continuous ell) (hzero : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) (d : WeakDistance X) :
    ∃ D > 0, ∀ (c : ℝ) (μ : ProbabilityMeasure X) (p : ℝ), p ≤ 1 →
      QuantitativeMautner ell c d μ p 1 (D : ℝ) (by norm_num) := by
  obtain ⟨_, _, hV, _, hVone⟩ := ball_data ell hell hzero hball
  have hc : IsCompact (univ : Set (ProbabilityMeasure X × ProbabilityMeasure X)) := isCompact_univ
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn d.continuous_dist.continuousOn
  refine ⟨|D| + 1, by positivity, ?_⟩
  intro c μ p hp
  have hple : ENNReal.ofReal p ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hp
  refine ⟨univ, MeasurableSet.univ, by simpa using hple, fun x _ =>
    ⟨VBall ell, hV, Subset.rfl, by simpa [hVone] using hple, fun v _ => ?_⟩⟩
  have hh := hD (orbitAverage c 1 (by norm_num) x,
    orbitAverage c 1 (by norm_num) (unipotent v • x)) (mem_univ _)
  dsimp only at hh
  exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hh : _ ≤ D).trans
    (by linarith [le_abs_self D]))

private theorem exists_parameters (ell : G → ℝ) (hell : Continuous ell) (hzero : ell 1 = 0)
    (hball : IsCompact {g : G | ell g ≤ 1}) (c : ℝ) (hc : 0 < c)
    (d : WeakDistance X) (μ : Error → ProbabilityMeasure X) :
    ∃ (f₁ f₂ f₃ : Error → ℝ) (h₂ : ∀ ε, 0 < f₂ ε),
      (∀ ε, 0 < f₁ ε ∧ f₁ ε < 1 ∧ 0 < f₃ ε) ∧
      Tendsto f₁ (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) ∧
      Tendsto f₂ (comap Subtype.val (𝓝[>] (0 : ℝ))) atTop ∧
      Tendsto f₃ (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
      ∀ ε, AlmostInvariant ell (μ ε) ε.val →
        QuantitativeMautner ell c d (μ ε) (f₁ ε) (f₂ ε) (f₃ ε) (h₂ ε) := by
  classical
  let r := fun n : ℕ => 1 / ((n : ℝ) + 2)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₁ (n : ℕ) : r n < 1 := by
    dsimp [r]
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨D, hD, htrivial⟩ := trivial_stage ell hell hzero hball d
  have hstage (n : ℕ) := precision_stage ell hell hzero hball c hc d
    ((n : ℝ) + 1) (r n) (hr n) (hr₁ n).le
  choose cutoff hcutoff hstage using hstage
  let k := fun ε : Error => Nat.findGreatest
    (fun n => n = 0 ∨ ε.val ≤ cutoff n) ⌊ε.val⁻¹⌋₊
  have hvalid (ε : Error) : k ε = 0 ∨ ε.val ≤ cutoff (k ε) :=
    Nat.findGreatest_spec (P := fun n => n = 0 ∨ ε.val ≤ cutoff n)
      (Nat.zero_le ⌊ε.val⁻¹⌋₊) (Or.inl rfl)
  let f₁ := fun ε : Error => 1 - r (k ε)
  let f₃ := fun ε : Error => if k ε = 0 then D else r (k ε)
  have htime (ε : Error) : ∃ T : ℝ, ∃ hT : 0 < T, (k ε : ℝ) + 1 ≤ T ∧
      (AlmostInvariant ell (μ ε) ε.val →
        QuantitativeMautner ell c d (μ ε) (f₁ ε) T (f₃ ε) hT) := by
    by_cases h : k ε = 0
    · refine ⟨1, by norm_num, by simp [h], fun _ => ?_⟩
      simpa only [f₃, h, if_true] using htrivial c (μ ε) (f₁ ε)
        (by dsimp [f₁]; linarith [hr (k ε)])
    · obtain ⟨T, hT, hbound, hgood⟩ := hstage (k ε) ε.val (μ ε) ((hvalid ε).resolve_left h)
      exact ⟨T, hT, hbound, by simpa only [f₁, f₃, if_neg h] using hgood⟩
  choose f₂ h₂ hlower hqm using htime
  let l : Filter Error := comap Subtype.val (𝓝[>] (0 : ℝ))
  have hεlim : Tendsto (Subtype.val : Error → ℝ) l (𝓝 (0 : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hk : Tendsto k l atTop := by
    apply tendsto_atTop.mpr
    intro n
    let u := min (cutoff n) (1 / ((n : ℝ) + 1))
    have hu : 0 < u := lt_min (hcutoff n) (by positivity)
    filter_upwards [hεlim.eventually (gt_mem_nhds hu)] with ε hε
    have hcut : ε.val ≤ cutoff n := hε.le.trans (min_le_left _ _)
    have hεpos : 0 < ε.val := ε.property.1
    have hinv : (n : ℝ) ≤ ε.val⁻¹ := by
      rw [← one_div, le_div_iff₀ hεpos]
      have hh := (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp
        (hε.le.trans (min_le_right (cutoff n) _))
      linarith
    exact Nat.le_findGreatest ((Nat.le_floor_iff (by positivity)).mpr hinv) (Or.inr hcut)
  have hrlim : Tendsto (fun ε => r (k ε)) l (𝓝 (0 : ℝ)) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.div_atTop hn).comp hk
  refine ⟨f₁, f₂, f₃, h₂, ?_, ?_, ?_, ?_, hqm⟩
  · intro ε
    have h₁ := hr (k ε)
    have h₂ := hr₁ (k ε)
    refine ⟨by dsimp [f₁]; linarith, by dsimp [f₁]; linarith, ?_⟩
    dsimp [f₃]
    split <;> assumption
  · simpa [f₁] using (tendsto_const_nhds (x := (1 : ℝ))).sub hrlim
  · exact tendsto_atTop_mono (fun ε => (le_add_of_nonneg_right zero_le_one).trans (hlower ε))
      (tendsto_natCast_atTop_atTop.comp hk)
  · apply hrlim.congr'
    filter_upwards [(tendsto_atTop.mp hk) 1] with ε hε
    simp [f₃, show k ε ≠ 0 by omega]

end OMA.P_mo_507766

theorem OMA.solution : type_of% @OMA.S_mo_507766.main := OMA.P_mo_507766.exists_parameters
