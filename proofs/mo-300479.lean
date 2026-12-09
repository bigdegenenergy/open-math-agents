import OMAStatements.S_mo_300479

open OMA.S_mo_300479
open scoped ENNReal

namespace OMA.P_mo_300479

open Classical

abbrev α : Type := ((Cardinal.aleph 1).ord : Ordinal.{0}).ToType
abbrev E : Type := lp (fun _ : α => ℝ) 1

lemma card_α : Cardinal.mk α = Cardinal.aleph 1 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

lemma uncountable_α : ¬ Countable α := by
  intro h
  have h1 : Cardinal.mk α ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr h
  rw [card_α] at h1
  have h2 : Cardinal.aleph0 < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact not_lt_of_ge h1 h2

lemma nonempty_emb_α : Nonempty (α ↪ (ℕ → Bool)) := by
  rw [← Cardinal.le_def, card_α, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
    Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]
  exact Cardinal.aleph_one_le_continuum

lemma countable_Iio_α (b : α) : Countable {a : α // a < b} := by
  haveI : IsWellOrder α (· < ·) := {}
  let o : Ordinal.{0} := Ordinal.typein (· < ·) b
  have ho_lt : o < (Cardinal.aleph 1).ord := by
    have h := Ordinal.typein_lt_type (· < ·) b
    rwa [Ordinal.type_toType] at h
  have hcard_lt : o.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp ho_lt
  have hcard_le : o.card ≤ Cardinal.aleph0 := by
    have haleph1 : Cardinal.aleph (1 : Ordinal.{0}) = Order.succ Cardinal.aleph0 := by
      rw [← Ordinal.succ_zero, Cardinal.aleph_succ, Cardinal.aleph_zero]
    rw [haleph1, Order.lt_succ_iff] at hcard_lt
    exact hcard_lt
  have hIio : Countable (Set.Iio o) := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal]
    simpa using Cardinal.lift_le.{1, 0}.mpr hcard_le
  let f : {a : α // a < b} → Set.Iio o := fun a =>
    ⟨Ordinal.typein (· < ·) a.1, Ordinal.typein_lt_typein (· < ·) |>.mpr a.2⟩
  have hf : Function.Injective f := by
    intro a₁ a₂ h
    apply Subtype.ext
    have h' : Ordinal.typein (· < ·) a₁.1 = Ordinal.typein (· < ·) a₂.1 := congrArg Subtype.val h
    exact (Ordinal.typein_inj (· < ·)).mp h'
  exact hf.countable

lemma norm_eq_tsum_abs (x : E) : ‖x‖ = ∑' i : α, |x i| := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [lp.norm_eq_tsum_rpow hp]
  simp [Real.norm_eq_abs]

lemma summable_abs (x : E) : Summable (fun i : α => |x i|) := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have h := (lp.memℓp x).summable hp
  simpa [Real.norm_eq_abs] using h

lemma hasSum_abs (x : E) : HasSum (fun i : α => |x i|) ‖x‖ := by
  rw [norm_eq_tsum_abs]
  exact (summable_abs x).hasSum

lemma not_separable_E : ¬ TopologicalSpace.SeparableSpace E := by
  intro hsep
  obtain ⟨D, hD_count, hD_dense⟩ := hsep.exists_countable_dense
  haveI : Countable D := hD_count.to_subtype
  let e (i : α) : E := lp.single 1 i (1 : ℝ)
  have hex : ∀ i : α, ∃ d : D, dist (d : E) (e i) < 1 := by
    intro i
    obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.mp (hD_dense (e i)) 1 zero_lt_one
    exact ⟨⟨d, hdD⟩, by rwa [dist_comm]⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hdist : (2 : ℝ) ≤ dist (e i) (e j) := by
      rw [dist_eq_norm, norm_eq_tsum_abs]
      have hsub := (summable_abs (e i - e j)).sum_le_tsum
        ({i, j} : Finset α) (fun k _ => abs_nonneg _)
      rw [Finset.sum_pair hne] at hsub
      have h1 : |(e i - e j) i| = 1 := by
        simp [e, lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne]
      have h2 : |(e i - e j) j| = 1 := by
        simp [e, lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)]
      linarith
    have htri : dist (e i) (e j) ≤
        dist (e i) (f i : E) + dist (f i : E) (e j) :=
      dist_triangle _ _ _
    have hfi := hf i
    have hfj := hf j
    rw [← hij] at hfj
    rw [dist_comm] at hfi
    linarith
  exact uncountable_α hf_inj.countable

lemma weakBasicSigma_le_borel : weakBasicSigma ℝ E ≤ borel E := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro s ⟨x, F, ε, _, rfl⟩
  have hopen : IsOpen {y : E | ∀ f ∈ F, dist (f y) (f x) < ε} := by
    have hset : {y : E | ∀ f ∈ F, dist (f y) (f x) < ε} =
        ⋂ f ∈ F, {y : E | dist (f y) (f x) < ε} := by
      ext y
      simp
    rw [hset]
    exact isOpen_biInter_finset fun f _ => isOpen_lt (f.continuous.dist continuous_const) continuous_const
  exact MeasurableSpace.measurableSet_generateFrom hopen

lemma measurable_clm (f : E →L[ℝ] ℝ) :
    @Measurable E ℝ (weakBasicSigma ℝ E) (borel ℝ) f := by
  refine @measurable_generateFrom E ℝ (weakBasicSigma ℝ E) _ _ ?_
  intro U hU
  change IsOpen U at hU
  have hUeq : U = ⋃ (q : ℚ) (n : ℕ) (_ : Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1)) ⊆ U),
      Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨q, hq⟩ := exists_rat_near y (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
      refine ⟨q, n, ?_, ?_⟩
      · intro z hz
        apply hball
        rw [Metric.mem_ball] at hz ⊢
        have hqy : dist (q : ℝ) y < 1 / ((n : ℝ) + 1) := by
          rw [Real.dist_eq, abs_sub_comm]
          exact hq
        calc dist z y ≤ dist z (q : ℝ) + dist (q : ℝ) y := dist_triangle _ _ _
          _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hz hqy
          _ < ε / 2 + ε / 2 := add_lt_add hn hn
          _ = ε := add_halves ε
      · rw [Metric.mem_ball, Real.dist_eq]
        exact hq
    · rintro ⟨q, n, hsub, hy⟩
      exact hsub hy
  rw [hUeq, Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun q => ?_
  rw [Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun n => ?_
  rw [Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun _ => ?_
  by_cases hf0 : f = 0
  · subst hf0
    by_cases h0 : (0 : ℝ) ∈ Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1))
    · have : (0 : E →L[ℝ] ℝ) ⁻¹' Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1)) = Set.univ := by
        ext x; simpa using h0
      rw [this]
      exact @MeasurableSet.univ E (weakBasicSigma ℝ E)
    · have : (0 : E →L[ℝ] ℝ) ⁻¹' Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1)) = ∅ := by
        ext x; simpa using h0
      rw [this]
      exact @MeasurableSet.empty E (weakBasicSigma ℝ E)
  · have hne : ∃ x₀ : E, f x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf0 (ContinuousLinearMap.ext hall)
    obtain ⟨x₀, hx₀⟩ := hne
    let x : E := ((q : ℝ) / f x₀) • x₀
    have hfx : f x = (q : ℝ) := by
      simp [x, map_smul, div_mul_cancel₀ _ hx₀]
    have hpre : f ⁻¹' Metric.ball (q : ℝ) (1 / ((n : ℝ) + 1)) =
        {y : E | ∀ g ∈ ({f} : Finset (E →L[ℝ] ℝ)), dist (g y) (g x) < 1 / ((n : ℝ) + 1)} := by
      ext y
      simp [Metric.mem_ball, hfx]
    rw [hpre]
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨x, {f}, 1 / ((n : ℝ) + 1), by positivity, rfl⟩

noncomputable def bddFunctional (g : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ i, |g i| ≤ C) :
    E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i : α, g i * x i
      map_add' := fun x y => by
        have hx : Summable (fun i => g i * x i) :=
          Summable.of_norm_bounded (g := fun i => C * |x i|)
            ((summable_abs x).mul_left C) fun i => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
        have hy : Summable (fun i => g i * y i) :=
          Summable.of_norm_bounded (g := fun i => C * |y i|)
            ((summable_abs y).mul_left C) fun i => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
        simpa [mul_add] using hx.tsum_add hy
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have : (fun i => g i * (r • x) i) = (fun i => r * (g i * x i)) := by
          ext i
          simp [lp.coeFn_smul, mul_left_comm]
        rw [this, tsum_mul_left] }
    C
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hx : Summable (fun i => |g i * x i|) :=
        Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _))
          ((summable_abs x).mul_left C)
      calc |∑' i : α, g i * x i|
          ≤ ∑' i : α, |g i * x i| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun i => g i * x i)
                (by simpa only [Real.norm_eq_abs] using hx)
        _ ≤ ∑' i : α, C * |x i| :=
            hx.tsum_le_tsum (fun i => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _))
              ((summable_abs x).mul_left C)
        _ = C * ‖x‖ := by rw [tsum_mul_left, norm_eq_tsum_abs])

lemma bddFunctional_apply (g : α → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ i, |g i| ≤ C) (x : E) :
    bddFunctional g C hC hg x = ∑' i : α, g i * x i := rfl

noncomputable def setFunctional (A : Set α) : E →L[ℝ] ℝ :=
  bddFunctional (fun i => if i ∈ A then 1 else 0) 1 zero_le_one (fun i => by
    split_ifs <;> simp)

lemma setFunctional_apply (A : Set α) (x : E) :
    setFunctional A x = ∑' i : α, (if i ∈ A then 1 else 0) * x i := rfl

lemma exists_prefix_inj (ι : α ↪ (ℕ → Bool)) (F : Finset α) :
    ∃ N : ℕ, Set.InjOn (fun i (k : Fin N) => ι i k) (F : Set α) := by
  have hpair : ∀ p : {p : α × α // p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2},
      ∃ n : ℕ, ι p.1.1 n ≠ ι p.1.2 n := by
    rintro ⟨⟨a, b⟩, _, _, hne⟩
    have hne' : ι a ≠ ι b := fun h => hne (ι.injective h)
    by_contra hall
    push Not at hall
    exact hne' (funext hall)
  choose idx hidx using hpair
  let S : Finset (α × α) := (F ×ˢ F).filter (fun p => p.1 ≠ p.2)
  let idx' (p : α × α) : ℕ :=
    if h : p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2 then idx ⟨p, h⟩ else 0
  refine ⟨S.sup idx' + 1, ?_⟩
  intro a ha b hb heq
  by_contra hne
  have hpS : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩
  have hlt : idx' (a, b) < S.sup idx' + 1 := Nat.lt_succ_of_le (Finset.le_sup hpS)
  have hidx_eq : idx' (a, b) = idx ⟨(a, b), ha, hb, hne⟩ := dif_pos ⟨ha, hb, hne⟩
  have h1 := congrFun heq ⟨idx ⟨(a, b), ha, hb, hne⟩, hidx_eq ▸ hlt⟩
  exact hidx ⟨(a, b), ha, hb, hne⟩ h1

lemma exists_finset_tail_lt (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset α, ∑' i : α, (if i ∉ F then |x i| else 0) < ε := by
  have hhas : Filter.Tendsto (fun s : Finset α => ∑ b ∈ s, |x b|) Filter.atTop (nhds ‖x‖) :=
    hasSum_abs x
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas ε hε
  refine ⟨F, ?_⟩
  have hF0 := hF F le_rfl
  rw [Real.dist_eq, abs_lt] at hF0
  have hsplit : ∑ i ∈ F, |x i| + ∑' i : α, (if i ∉ F then |x i| else 0) = ‖x‖ := by
    have hsum1 : Summable (fun i : α => if i ∈ F then |x i| else 0) :=
      summable_of_ne_finset_zero (s := F) fun i hi => by simp [hi]
    have hsum2 : Summable (fun i : α => if i ∉ F then |x i| else 0) :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
        (fun i => by split_ifs <;> simp) (summable_abs x)
    have hadd := hsum1.tsum_add hsum2
    have h1 : ∑' i : α, (if i ∈ F then |x i| else 0) = ∑ i ∈ F, |x i| := by
      rw [tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [h1] at hadd
    rw [← hadd, norm_eq_tsum_abs]
    congr 1
    ext i
    by_cases hi : i ∈ F <;> simp [hi]
  linarith

lemma measurableSet_norm_lt (ι : α ↪ (ℕ → Bool)) (R : ℝ) :
    @MeasurableSet E (weakBasicSigma ℝ E) {x : E | ‖x‖ < R} := by
  let signFn (N : ℕ) (σ : (Fin N → Bool) → Bool) : α → ℝ :=
    fun i => if σ (fun k => ι i k) then 1 else -1
  let f (N : ℕ) (σ : (Fin N → Bool) → Bool) : E →L[ℝ] ℝ :=
    bddFunctional (signFn N σ) 1 zero_le_one (fun i => by
      dsimp [signFn]; split_ifs <;> simp)
  have heq : {x : E | ‖x‖ < R} =
      ⋃ (q : ℚ) (_ : (q : ℝ) < R),
        ⋂ (N : ℕ) (σ : (Fin N → Bool) → Bool), {x : E | f N σ x ≤ (q : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hx
      refine ⟨q, hq2, fun N σ => ?_⟩
      have hnorm : ‖f N σ‖ ≤ 1 := by
        exact LinearMap.mkContinuous_norm_le _ zero_le_one _
      have hle2 : f N σ x ≤ ‖x‖ := by
        calc f N σ x ≤ |f N σ x| := le_abs_self _
          _ ≤ ‖f N σ‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using (f N σ).le_opNorm x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      linarith
    · rintro ⟨q, hqR, hall⟩
      suffices hle : ‖x‖ ≤ (q : ℝ) by linarith
      by_contra hlt
      push Not at hlt
      have hε : 0 < (‖x‖ - (q : ℝ)) / 2 := by linarith
      obtain ⟨F, hF⟩ := exists_finset_tail_lt x hε
      obtain ⟨N, hN⟩ := exists_prefix_inj ι F
      let σ : (Fin N → Bool) → Bool := fun p =>
        if ∃ i ∈ F, (fun k : Fin N => ι i k) = p ∧ 0 ≤ x i then true else false
      have hle_q := hall N σ
      have hsum_f : Summable (fun i : α => signFn N σ i * x i) :=
        Summable.of_norm_bounded (g := fun i => |x i|) (summable_abs x) fun i => by
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |signFn N σ i| = 1 := by dsimp [signFn]; split_ifs <;> simp
          rw [h1, one_mul]
      have hsplit_f : f N σ x = ∑ i ∈ F, signFn N σ i * x i +
          ∑' i : α, (if i ∉ F then signFn N σ i * x i else 0) := by
        rw [bddFunctional_apply]
        have h1 : Summable (fun i : α => if i ∈ F then signFn N σ i * x i else 0) :=
          summable_of_ne_finset_zero (s := F) fun i hi => by simp [hi]
        have h2 : Summable (fun i : α => if i ∉ F then signFn N σ i * x i else 0) :=
          Summable.of_norm_bounded (g := fun i => |x i|) (summable_abs x) fun i => by
            by_cases hi : i ∈ F
            · simp [hi]
            · simp only [hi, not_false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_mul]
              have hs : |signFn N σ i| = 1 := by dsimp [signFn]; split_ifs <;> simp
              rw [hs, one_mul]
        have hadd := h1.tsum_add h2
        have h1eq : ∑' i : α, (if i ∈ F then signFn N σ i * x i else 0) =
            ∑ i ∈ F, signFn N σ i * x i := by
          rw [tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
          exact Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [h1eq] at hadd
        rw [← hadd]
        congr 1
        ext i
        by_cases hi : i ∈ F <;> simp [hi]
      have hF_eq : ∑ i ∈ F, signFn N σ i * x i = ∑ i ∈ F, |x i| := by
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases hxi : 0 ≤ x i
        · have hex : ∃ j ∈ F, (fun k : Fin N => ι j k) = (fun k : Fin N => ι i k) ∧ 0 ≤ x j :=
            ⟨i, hi, rfl, hxi⟩
          have hσ : σ (fun k : Fin N => ι i k) = true := if_pos hex
          have hs : signFn N σ i = 1 := by simp [signFn, hσ]
          rw [hs, one_mul, abs_of_nonneg hxi]
        · have hno : ¬ ∃ j ∈ F, (fun k : Fin N => ι j k) = (fun k : Fin N => ι i k) ∧ 0 ≤ x j := by
            rintro ⟨j, hjF, hjeq, hj0⟩
            have : j = i := hN hjF hi hjeq
            subst this
            exact hxi hj0
          have hσ : σ (fun k : Fin N => ι i k) = false := if_neg hno
          have hs : signFn N σ i = -1 := by simp [signFn, hσ]
          rw [hs, neg_one_mul, abs_of_neg (lt_of_not_ge hxi)]
      have htail_ge : -(∑' i : α, (if i ∉ F then |x i| else 0)) ≤
          ∑' i : α, (if i ∉ F then signFn N σ i * x i else 0) := by
        rw [← tsum_neg]
        have hsum_neg : Summable (fun i : α => -(if i ∉ F then |x i| else 0)) :=
          (Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
            (fun i => by split_ifs <;> simp) (summable_abs x)).neg
        have hsum_pos : Summable (fun i : α => if i ∉ F then signFn N σ i * x i else 0) :=
          Summable.of_norm_bounded (g := fun i => |x i|) (summable_abs x) fun i => by
            by_cases hi : i ∈ F
            · simp [hi]
            · simp only [hi, not_false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_mul]
              have hs : |signFn N σ i| = 1 := by dsimp [signFn]; split_ifs <;> simp
              rw [hs, one_mul]
        refine hsum_neg.tsum_le_tsum (fun i => ?_) hsum_pos
        by_cases hi : i ∈ F
        · simp [hi]
        · simp only [hi, not_false_eq_true, ↓reduceIte]
          dsimp [signFn]; split_ifs
          · linarith [neg_abs_le (x i)]
          · linarith [le_abs_self (x i)]
      have hnorm_split : ∑ i ∈ F, |x i| + ∑' i : α, (if i ∉ F then |x i| else 0) = ‖x‖ := by
        have h1 : Summable (fun i : α => if i ∈ F then |x i| else 0) :=
          summable_of_ne_finset_zero (s := F) fun i hi => by simp [hi]
        have h2 : Summable (fun i : α => if i ∉ F then |x i| else 0) :=
          Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
            (fun i => by split_ifs <;> simp) (summable_abs x)
        have hadd := h1.tsum_add h2
        have h1eq : ∑' i : α, (if i ∈ F then |x i| else 0) = ∑ i ∈ F, |x i| := by
          rw [tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
          exact Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [h1eq] at hadd
        rw [← hadd, norm_eq_tsum_abs]
        congr 1
        ext i
        by_cases hi : i ∈ F <;> simp [hi]
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun N => MeasurableSet.iInter fun σ => ?_
  exact measurable_clm (f N σ) measurableSet_Iic

lemma abs_setFunctional_le_tail (A : Set α) (F : Finset α) (x : E) (hdisj : ∀ a ∈ A, a ∉ F) :
    |setFunctional A x| ≤ ∑' i : α, (if i ∉ F then |x i| else 0) := by
  rw [setFunctional_apply]
  have hsum1 : Summable (fun i : α => |(if i ∈ A then (1 : ℝ) else 0) * x i|) :=
    Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => by
      split_ifs <;> simp) (summable_abs x)
  have hsum2 : Summable (fun i : α => if i ∉ F then |x i| else 0) :=
    Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> simp) (summable_abs x)
  calc |∑' i : α, (if i ∈ A then 1 else 0) * x i|
      ≤ ∑' i : α, |(if i ∈ A then 1 else 0) * x i| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun i => (if i ∈ A then (1 : ℝ) else 0) * x i)
            (by simpa only [Real.norm_eq_abs] using hsum1)
    _ ≤ ∑' i : α, (if i ∉ F then |x i| else 0) := by
        refine hsum1.tsum_le_tsum (fun i => ?_) hsum2
        by_cases hiA : i ∈ A
        · have hiF : i ∉ F := hdisj i hiA
          simp [hiA, hiF]
        · split_ifs <;> simp [hiA]

lemma setFunctional_sub_single_le_tail (A : Set α) (F : Finset α) (x : E) (a₀ : α) (ha₀ : a₀ ∈ A)
    (hother : ∀ a ∈ A, a ≠ a₀ → a ∉ F) :
    |setFunctional A x - x a₀| ≤ ∑' i : α, (if i ∉ F then |x i| else 0) := by
  have hEq : setFunctional A x - x a₀ = setFunctional (A \ {a₀}) x := by
    rw [setFunctional_apply, setFunctional_apply]
    have hsum1 : Summable (fun i : α => (if i ∈ A \ {a₀} then (1 : ℝ) else 0) * x i) :=
      Summable.of_norm_bounded (g := fun i => |x i|) (summable_abs x) fun i => by
        split_ifs <;> simp [Real.norm_eq_abs]
    have hsum2 : Summable (fun i : α => (if i = a₀ then (1 : ℝ) else 0) * x i) :=
      summable_of_ne_finset_zero (s := {a₀}) fun i hi => by
        have hne : i ≠ a₀ := fun h => hi (Finset.mem_singleton.mpr h)
        simp [hne]
    have hadd := hsum1.tsum_add hsum2
    have h2eq : ∑' i : α, (if i = a₀ then (1 : ℝ) else 0) * x i = x a₀ := by
      rw [tsum_eq_single a₀ (fun i hi => by simp [hi])]
      simp
    rw [h2eq] at hadd
    have hAeq : ∑' i : α, (if i ∈ A then (1 : ℝ) else 0) * x i =
        ∑' i : α, ((if i ∈ A \ {a₀} then (1 : ℝ) else 0) * x i +
          (if i = a₀ then (1 : ℝ) else 0) * x i) := by
      congr 1
      ext i
      by_cases hia : i = a₀
      · subst hia; simp [ha₀]
      · by_cases hiA : i ∈ A <;> simp [hiA, hia]
    rw [hAeq, hadd, add_sub_cancel_right]
    congr 1
    ext i
    by_cases h : i ∈ A \ {a₀} <;> simp [h]
  rw [hEq]
  exact abs_setFunctional_le_tail (A \ {a₀}) F x (fun a ha => hother a ha.1 ha.2)

lemma measurableSet_exists_strictMono (ι : α ↪ (ℕ → Bool)) :
    ∀ (k : ℕ) (S : Set (Fin k → α)), (∀ t ∈ S, StrictMono t) →
      ∀ (s : Fin k → ℝ), (∀ j, s j = 1 ∨ s j = -1) →
      ∀ (d : Fin k → ℝ), (∀ j, 0 < d j) →
      @MeasurableSet E (weakBasicSigma ℝ E)
        {x : E | ∃ t ∈ S, ∀ j : Fin k, d j < s j * x (t j)}
  | 0, S, _, s, _, d, _ => by
      by_cases hS : S.Nonempty
      · obtain ⟨t, ht⟩ := hS
        have : {x : E | ∃ t ∈ S, ∀ j : Fin 0, d j < s j * x (t j)} = Set.univ := by
          ext x
          exact ⟨fun _ => trivial, fun _ => ⟨t, ht, fun j => Fin.elim0 j⟩⟩
        rw [this]
        exact @MeasurableSet.univ E (weakBasicSigma ℝ E)
      · have : {x : E | ∃ t ∈ S, ∀ j : Fin 0, d j < s j * x (t j)} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro t ht
          exact False.elim (hS ⟨t, ht⟩)
        rw [this]
        exact @MeasurableSet.empty E (weakBasicSigma ℝ E)
  | m + 1, S, hS_mono, s, hs, d, hd => by
      have hφ_ex : ∀ b : α, ∃ φ : {a : α // a < b} → ℕ, Function.Injective φ := fun b =>
        @exists_injective_nat _ (countable_Iio_α b)
      choose φ hφ using hφ_ex
      let Sn (n : Fin m → ℕ) : Set (Fin (m + 1) → α) :=
        {t | ∃ ht : t ∈ S, ∀ j : Fin m,
          φ (t (Fin.last m)) ⟨t j.castSucc, hS_mono t ht (Fin.castSucc_lt_last j)⟩ = n j}
      have hSplit : {x : E | ∃ t ∈ S, ∀ j : Fin (m + 1), d j < s j * x (t j)} =
          ⋃ n : Fin m → ℕ, {x : E | ∃ t ∈ Sn n, ∀ j : Fin (m + 1), d j < s j * x (t j)} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Sn]
        constructor
        · rintro ⟨t, ht, hxt⟩
          refine ⟨fun j => φ (t (Fin.last m))
            ⟨t j.castSucc, hS_mono t ht (Fin.castSucc_lt_last j)⟩, t, ⟨ht, fun _ => rfl⟩, hxt⟩
        · rintro ⟨n, t, ⟨ht, _⟩, hxt⟩
          exact ⟨t, ht, hxt⟩
      rw [hSplit]
      refine MeasurableSet.iUnion fun n => ?_
      classical
      let B : Set α := {b : α | ∃ t ∈ Sn n, t (Fin.last m) = b}
      let H (j : Fin (m + 1)) (b : α) : α :=
        if h : ∃ t ∈ Sn n, t (Fin.last m) = b then Classical.choose h j else b
      have hH_last : ∀ b : α, H (Fin.last m) b = b := by
        intro b
        dsimp [H]
        split_ifs with h
        · exact (Classical.choose_spec h).2
        · rfl
      have hSn_unique : ∀ t₁ ∈ Sn n, ∀ t₂ ∈ Sn n, t₁ (Fin.last m) = t₂ (Fin.last m) → t₁ = t₂ := by
        intro t₁ ⟨ht₁, hn₁⟩ t₂ ⟨ht₂, hn₂⟩ hlast
        ext j
        refine Fin.lastCases hlast (fun j₀ => ?_) j
        have htr : ∀ (b₁ b₂ : α) (_ : b₁ = b₂) (a : α) (ha₁ : a < b₁) (ha₂ : a < b₂),
            φ b₁ ⟨a, ha₁⟩ = φ b₂ ⟨a, ha₂⟩ := by
          rintro b _ rfl a ha₁ ha₂
          rfl
        have h1 : φ (t₂ (Fin.last m))
            ⟨t₁ j₀.castSucc, hlast ▸ hS_mono t₁ ht₁ (Fin.castSucc_lt_last j₀)⟩ = n j₀ :=
          (htr _ _ hlast (t₁ j₀.castSucc) (hS_mono t₁ ht₁ (Fin.castSucc_lt_last j₀))
            (hlast ▸ hS_mono t₁ ht₁ (Fin.castSucc_lt_last j₀))).symm.trans (hn₁ j₀)
        have hsub := hφ (t₂ (Fin.last m)) (h1.trans (hn₂ j₀).symm)
        exact congrArg Subtype.val hsub
      have hSn_eq_B : {x : E | ∃ t ∈ Sn n, ∀ j : Fin (m + 1), d j < s j * x (t j)} =
          {x : E | ∃ b ∈ B, ∀ j : Fin (m + 1), d j < s j * x (H j b)} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨t, ht, hxt⟩
          refine ⟨t (Fin.last m), ⟨t, ht, rfl⟩, fun j => ?_⟩
          have hH : H j (t (Fin.last m)) = t j := by
            dsimp [H]
            have hex : ∃ t' ∈ Sn n, t' (Fin.last m) = t (Fin.last m) := ⟨t, ht, rfl⟩
            rw [dif_pos hex]
            have hspec := Classical.choose_spec hex
            exact congrFun (hSn_unique _ hspec.1 t ht hspec.2) j
          rw [hH]
          exact hxt j
        · rintro ⟨b, ⟨t, ht, htb⟩, hxb⟩
          refine ⟨t, ht, fun j => ?_⟩
          have hH : H j b = t j := by
            dsimp [H]
            have hex : ∃ t' ∈ Sn n, t' (Fin.last m) = b := ⟨t, ht, htb⟩
            rw [dif_pos hex]
            have hspec := Classical.choose_spec hex
            exact congrFun (hSn_unique _ hspec.1 t ht (hspec.2.trans htb.symm)) j
          rw [← hH]
          exact hxb j
      rw [hSn_eq_B]
      let BMP (M : ℕ) (P : Fin (m + 1) → (Fin M → Bool)) : Set α :=
        {b ∈ B | ∀ j : Fin (m + 1), (fun r : Fin M => ι (H j b) r) = P j}
      let AMP (M : ℕ) (P : Fin (m + 1) → (Fin M → Bool)) (j : Fin (m + 1)) : Set α :=
        H j '' BMP M P
      have hChar : {x : E | ∃ b ∈ B, ∀ j : Fin (m + 1), d j < s j * x (H j b)} =
          ⋃ (q : Fin (m + 1) → ℚ) (_ : ∀ j, d j < (q j : ℝ)),
            ⋃ (N₀ : ℕ), ⋂ (M : ℕ) (_ : N₀ ≤ M),
              ⋃ (P : Fin (m + 1) → (Fin M → Bool)),
                ⋂ (j : Fin (m + 1)),
                  {x : E | (q j : ℝ) < s j * setFunctional (AMP M P j) x} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
        constructor
        · rintro ⟨b, hbB, hxb⟩
          have hq_ex : ∀ j : Fin (m + 1), ∃ q : ℚ, d j < (q : ℝ) ∧ (q : ℝ) < s j * x (H j b) :=
            fun j => exists_rat_btwn (hxb j)
          choose q hq1 hq2 using hq_ex
          let ε : ℝ := (Finset.univ.image (fun j => s j * x (H j b) - (q j : ℝ))).min'
            (Finset.univ_nonempty.image _)
          have hε : 0 < ε := by
            have hmem := Finset.min'_mem (Finset.univ.image (fun j => s j * x (H j b) - (q j : ℝ)))
              (Finset.univ_nonempty.image _)
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            linarith [hq2 j]
          have hε_le : ∀ j : Fin (m + 1), ε ≤ s j * x (H j b) - (q j : ℝ) := fun j =>
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          obtain ⟨F₀, hF₀⟩ := exists_finset_tail_lt x hε
          let F : Finset α := F₀ ∪ Finset.univ.image (fun j => H j b)
          have hF_tail : ∑' i : α, (if i ∉ F then |x i| else 0) < ε := by
            have hle : ∑' i : α, (if i ∉ F then |x i| else 0) ≤
                ∑' i : α, (if i ∉ F₀ then |x i| else 0) := by
              have h1 : Summable (fun i : α => if i ∉ F then |x i| else 0) :=
                Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
                  (fun i => by split_ifs <;> simp) (summable_abs x)
              have h2 : Summable (fun i : α => if i ∉ F₀ then |x i| else 0) :=
                Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
                  (fun i => by split_ifs <;> simp) (summable_abs x)
              refine h1.tsum_le_tsum (fun i => ?_) h2
              by_cases hi : i ∈ F₀
              · have : i ∈ F := Finset.mem_union_left _ hi
                simp [hi, this]
              · split_ifs <;> simp [hi]
            linarith
          obtain ⟨N₀, hN₀⟩ := exists_prefix_inj ι F
          refine ⟨q, hq1, N₀, fun M hM => ?_⟩
          let P : Fin (m + 1) → (Fin M → Bool) := fun j r => ι (H j b) r
          refine ⟨P, fun j => ?_⟩
          have hbBMP : b ∈ BMP M P := ⟨hbB, fun _ => rfl⟩
          have ha_mem : H j b ∈ AMP M P j := ⟨b, hbBMP, rfl⟩
          have hother : ∀ a ∈ AMP M P j, a ≠ H j b → a ∉ F := by
            rintro a ⟨b', hb', rfl⟩ hne haF
            have hHbF : H j b ∈ F :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have heqN : (fun r : Fin N₀ => ι (H j b') r) = (fun r : Fin N₀ => ι (H j b) r) := by
              ext r
              have h1 := congrFun (hb'.2 j) ⟨r.1, lt_of_lt_of_le r.2 hM⟩
              exact h1
            exact hne (hN₀ haF hHbF heqN)
          have hdiff := setFunctional_sub_single_le_tail (AMP M P j) F x (H j b) ha_mem hother
          have hs_abs : |s j| = 1 := by rcases hs j with h1 | h1 <;> simp [h1]
          have hmul_diff : |s j * setFunctional (AMP M P j) x - s j * x (H j b)| < ε := by
            rw [← mul_sub, abs_mul, hs_abs, one_mul]
            exact lt_of_le_of_lt hdiff hF_tail
          have hlow := (abs_lt.mp hmul_diff).1
          linarith [hε_le j]
        · rintro ⟨q, hq, N₀, hM_all⟩
          let δ : ℝ := (Finset.univ.image (fun j => (q j : ℝ) - d j)).min'
            (Finset.univ_nonempty.image _)
          have hδ : 0 < δ := by
            have hmem := Finset.min'_mem (Finset.univ.image (fun j => (q j : ℝ) - d j))
              (Finset.univ_nonempty.image _)
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            linarith [hq j]
          have hδ_le : ∀ j : Fin (m + 1), δ ≤ (q j : ℝ) - d j := fun j =>
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          obtain ⟨F, hF_tail⟩ := exists_finset_tail_lt x hδ
          let F' : Finset α := F ∪ Finset.univ.biUnion (fun j => F.image (H j))
          obtain ⟨N₁, hN₁⟩ := exists_prefix_inj ι F'
          let M : ℕ := max N₀ N₁
          have hMN₀ : N₀ ≤ M := le_max_left _ _
          have hMN₁ : N₁ ≤ M := le_max_right _ _
          obtain ⟨P, hP⟩ := hM_all M hMN₀
          have hInjM : Set.InjOn (fun i (r : Fin M) => ι i r) (F' : Set α) := by
            intro a ha b hb heq
            apply hN₁ ha hb
            ext r
            exact congrFun heq ⟨r.1, lt_of_lt_of_le r.2 hMN₁⟩
          have ha_ex : ∀ j : Fin (m + 1), ∃ a ∈ AMP M P j, a ∈ F := by
            intro j
            by_contra hnone
            push Not at hnone
            have hle := abs_setFunctional_le_tail (AMP M P j) F x hnone
            have hs_abs : |s j| = 1 := by rcases hs j with h1 | h1 <;> simp [h1]
            have h1 : s j * setFunctional (AMP M P j) x ≤ |setFunctional (AMP M P j) x| := by
              calc s j * setFunctional (AMP M P j) x
                  ≤ |s j * setFunctional (AMP M P j) x| := le_abs_self _
                _ = |setFunctional (AMP M P j) x| := by rw [abs_mul, hs_abs, one_mul]
            have hqj := hP j
            have hdj := hd j
            have hδj := hδ_le j
            linarith
          choose a haAMP haF using ha_ex
          let b : α := a (Fin.last m)
          have hbBMP : b ∈ BMP M P := by
            obtain ⟨b', hb', hEq⟩ := haAMP (Fin.last m)
            rw [hH_last] at hEq
            dsimp only [b]
            rwa [← hEq]
          refine ⟨b, hbBMP.1, fun j => ?_⟩
          have hbF : b ∈ F := haF (Fin.last m)
          have hHjb_eq : H j b = a j := by
            have hHjbF' : H j b ∈ F' :=
              Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hbF⟩)
            have hajF' : a j ∈ F' := Finset.mem_union_left _ (haF j)
            obtain ⟨b', hb', hEq'⟩ := haAMP j
            have hpref1 : (fun r : Fin M => ι (H j b) r) = P j := hbBMP.2 j
            have hpref2 : (fun r : Fin M => ι (a j) r) = P j := by
              rw [← hEq']
              exact hb'.2 j
            exact hInjM hHjbF' hajF' (hpref1.trans hpref2.symm)
          rw [hHjb_eq]
          have hother : ∀ a' ∈ AMP M P j, a' ≠ a j → a' ∉ F := by
            rintro a' ⟨b', hb', rfl⟩ hne ha'F
            have ha'F' : H j b' ∈ F' := Finset.mem_union_left _ ha'F
            have hajF' : a j ∈ F' := Finset.mem_union_left _ (haF j)
            obtain ⟨b₂, hb₂, hEq₂⟩ := haAMP j
            have hpref1 : (fun r : Fin M => ι (H j b') r) = P j := hb'.2 j
            have hpref2 : (fun r : Fin M => ι (a j) r) = P j := by
              rw [← hEq₂]
              exact hb₂.2 j
            exact hne (hInjM ha'F' hajF' (hpref1.trans hpref2.symm))
          have hdiff := setFunctional_sub_single_le_tail (AMP M P j) F x (a j) (haAMP j) hother
          have hs_abs : |s j| = 1 := by rcases hs j with h1 | h1 <;> simp [h1]
          have hmul_diff : |s j * setFunctional (AMP M P j) x - s j * x (a j)| < δ := by
            rw [← mul_sub, abs_mul, hs_abs, one_mul]
            exact lt_of_le_of_lt hdiff hF_tail
          have hup := (abs_lt.mp hmul_diff).2
          linarith [hP j, hδ_le j]
      rw [hChar]
      refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun N₀ => MeasurableSet.iInter fun M =>
          MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun P =>
            MeasurableSet.iInter fun j => ?_
      have hset : {x : E | (q j : ℝ) < s j * setFunctional (AMP M P j) x} =
          ⇑(s j • setFunctional (AMP M P j)) ⁻¹' Set.Ioi (q j : ℝ) := by
        ext x
        simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [hset]
      exact measurable_clm (s j • setFunctional (AMP M P j)) measurableSet_Ioi

lemma abs_sub_sub_abs_lt_iff (u w c : ℝ) (hw : w ≠ 0) :
    |u - w| - |u| < c ↔
      |w| < c ∨ (-|w| < c ∧ (|w| - c) / 2 < (if 0 < w then (1 : ℝ) else -1) * u) := by
  by_cases hwpos : 0 < w
  · rw [if_pos hwpos, one_mul, abs_of_pos hwpos]
    by_cases hu0 : 0 ≤ u
    · rw [abs_of_nonneg hu0]
      by_cases huw : w ≤ u
      · rw [abs_of_nonneg (sub_nonneg.mpr huw)]
        constructor
        · intro h; right; exact ⟨by linarith, by linarith⟩
        · rintro (h | ⟨h1, _⟩) <;> linarith
      · push Not at huw
        rw [abs_of_neg (sub_neg.mpr huw)]
        constructor
        · intro h; right; exact ⟨by linarith, by linarith⟩
        · rintro (h | ⟨_, h2⟩) <;> linarith
    · push Not at hu0
      rw [abs_of_neg hu0, abs_of_neg (by linarith)]
      constructor
      · intro h; left; linarith
      · rintro (h | ⟨_, h2⟩) <;> linarith
  · have hwneg : w < 0 := lt_of_le_of_ne (le_of_not_gt hwpos) hw
    rw [if_neg hwpos, abs_of_neg hwneg]
    by_cases hu0 : u ≤ 0
    · rw [abs_of_nonpos hu0]
      by_cases huw : u ≤ w
      · rw [abs_of_nonpos (sub_nonpos.mpr huw)]
        constructor
        · intro h; right; exact ⟨by linarith, by linarith⟩
        · rintro (h | ⟨h1, _⟩) <;> linarith
      · push Not at huw
        rw [abs_of_pos (sub_pos.mpr huw)]
        constructor
        · intro h; right; exact ⟨by linarith, by linarith⟩
        · rintro (h | ⟨_, h2⟩) <;> linarith
    · push Not at hu0
      rw [abs_of_pos hu0, abs_of_pos (by linarith)]
      constructor
      · intro h; left; linarith
      · rintro (h | ⟨_, h2⟩) <;> linarith

noncomputable def finVec {k : ℕ} (t : Fin k → α) (v : Fin k → ℚ) : E :=
  ∑ j : Fin k, (v j : ℝ) • lp.single 1 (t j) (1 : ℝ)

lemma finVec_apply {k : ℕ} {t : Fin k → α} (ht : Function.Injective t) (v : Fin k → ℚ) (i : α) :
    finVec t v i = if h : ∃ j : Fin k, t j = i then (v (Classical.choose h) : ℝ) else 0 := by
  dsimp [finVec]
  rw [lp.coeFn_sum, Finset.sum_apply]
  split_ifs with h
  · obtain ⟨j₀, hj₀⟩ := h
    have hch : t (Classical.choose (⟨j₀, hj₀⟩ : ∃ j, t j = i)) = i :=
      Classical.choose_spec (⟨j₀, hj₀⟩ : ∃ j, t j = i)
    have heq : Classical.choose (⟨j₀, hj₀⟩ : ∃ j, t j = i) = j₀ := ht (hch.trans hj₀.symm)
    rw [Finset.sum_eq_single j₀]
    · simp [lp.coeFn_smul, lp.single_apply, hj₀, heq]
    · intro j _ hne
      have hne' : i ≠ t j := fun h => hne (ht (hj₀.trans h)).symm
      simp [lp.coeFn_smul, lp.single_apply, Pi.single_eq_of_ne hne']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : i ≠ t j := fun hEq => h ⟨j, hEq.symm⟩
    simp [lp.coeFn_smul, lp.single_apply, Pi.single_eq_of_ne hne]

lemma norm_sub_finVec {k : ℕ} {t : Fin k → α} (ht : Function.Injective t) (v : Fin k → ℚ)
    (x : E) :
    ‖x - finVec t v‖ = ‖x‖ + ∑ j : Fin k, (|x (t j) - (v j : ℝ)| - |x (t j)|) := by
  let F : Finset α := Finset.univ.image t
  have h1 : ‖x - finVec t v‖ = ∑ i ∈ F, |(x - finVec t v) i| +
      ∑' i : α, (if i ∉ F then |(x - finVec t v) i| else 0) := by
    rw [norm_eq_tsum_abs]
    have ha : Summable (fun i : α => if i ∈ F then |(x - finVec t v) i| else 0) :=
      summable_of_ne_finset_zero (s := F) fun i hi => by simp [hi]
    have hb : Summable (fun i : α => if i ∉ F then |(x - finVec t v) i| else 0) :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
        (fun i => by split_ifs <;> simp) (summable_abs (x - finVec t v))
    have hadd := ha.tsum_add hb
    have haeq : ∑' i : α, (if i ∈ F then |(x - finVec t v) i| else 0) =
        ∑ i ∈ F, |(x - finVec t v) i| := by
      rw [tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [haeq] at hadd
    rw [← hadd]
    congr 1; ext i; by_cases hi : i ∈ F <;> simp [hi]
  have h2 : ‖x‖ = ∑ i ∈ F, |x i| + ∑' i : α, (if i ∉ F then |x i| else 0) := by
    rw [norm_eq_tsum_abs]
    have ha : Summable (fun i : α => if i ∈ F then |x i| else 0) :=
      summable_of_ne_finset_zero (s := F) fun i hi => by simp [hi]
    have hb : Summable (fun i : α => if i ∉ F then |x i| else 0) :=
      Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
        (fun i => by split_ifs <;> simp) (summable_abs x)
    have hadd := ha.tsum_add hb
    have haeq : ∑' i : α, (if i ∈ F then |x i| else 0) = ∑ i ∈ F, |x i| := by
      rw [tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [hi]
    rw [haeq] at hadd
    rw [← hadd]
    congr 1; ext i; by_cases hi : i ∈ F <;> simp [hi]
  have htail : ∑' i : α, (if i ∉ F then |(x - finVec t v) i| else 0) =
      ∑' i : α, (if i ∉ F then |x i| else 0) := by
    congr 1; ext i
    by_cases hi : i ∈ F
    · simp [hi]
    · have hno : ¬ ∃ j : Fin k, t j = i := by
        rintro ⟨j, rfl⟩
        exact hi (Finset.mem_image_of_mem t (Finset.mem_univ j))
      simp [hi, lp.coeFn_sub, finVec_apply ht, hno]
  have hsumF1 : ∑ i ∈ F, |(x - finVec t v) i| = ∑ j : Fin k, |x (t j) - (v j : ℝ)| := by
    rw [Finset.sum_image (fun a _ b _ h => ht h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hex : ∃ j' : Fin k, t j' = t j := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := ht (Classical.choose_spec hex)
    simp [lp.coeFn_sub, finVec_apply ht, hex, hch]
  have hsumF2 : ∑ i ∈ F, |x i| = ∑ j : Fin k, |x (t j)| :=
    Finset.sum_image (fun a _ b _ h => ht h)
  rw [h1, h2, htail, hsumF1, hsumF2, Finset.sum_sub_distrib]
  ring

lemma measurableSet_ball_union (ι : α ↪ (ℕ → Bool)) (k : ℕ) (v : Fin k → ℚ)
    (hv : ∀ j, v j ≠ 0) (r : ℚ) (S : Set (Fin k → α)) (hS : ∀ t ∈ S, StrictMono t) :
    @MeasurableSet E (weakBasicSigma ℝ E)
      {x : E | ∃ t ∈ S, x ∈ Metric.ball (finVec t v) (r : ℝ)} := by
  have hSplit : {x : E | ∃ t ∈ S, x ∈ Metric.ball (finVec t v) (r : ℝ)} =
      ⋃ (R : ℚ) (c : Fin k → ℚ) (_ : (R : ℝ) + ∑ j : Fin k, (c j : ℝ) < (r : ℝ)),
        ({x : E | ‖x‖ < (R : ℝ)} ∩
          {x : E | ∃ t ∈ S, ∀ j : Fin k, |x (t j) - (v j : ℝ)| - |x (t j)| < (c j : ℝ)}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨t, ht, hlt⟩
      rw [norm_sub_finVec (hS t ht).injective v x] at hlt
      let ε : ℝ := ((r : ℝ) - (‖x‖ + ∑ j : Fin k, (|x (t j) - (v j : ℝ)| - |x (t j)|))) /
        ((k : ℝ) + 2)
      have hε : 0 < ε := by positivity
      obtain ⟨R, hR1, hR2⟩ := exists_rat_btwn (lt_add_of_pos_right ‖x‖ hε)
      have hc_ex : ∀ j : Fin k, ∃ c : ℚ,
          |x (t j) - (v j : ℝ)| - |x (t j)| < (c : ℝ) ∧
          (c : ℝ) < |x (t j) - (v j : ℝ)| - |x (t j)| + ε :=
        fun j => exists_rat_btwn (lt_add_of_pos_right _ hε)
      choose c hc1 hc2 using hc_ex
      refine ⟨R, c, ?_, hR1, t, ht, hc1⟩
      have hsum_lt : ∑ j : Fin k, (c j : ℝ) ≤
          ∑ j : Fin k, (|x (t j) - (v j : ℝ)| - |x (t j)| + ε) :=
        Finset.sum_le_sum fun j _ => le_of_lt (hc2 j)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_lt
      have hε_eq : ((k : ℝ) + 2) * ε =
          (r : ℝ) - (‖x‖ + ∑ j : Fin k, (|x (t j) - (v j : ℝ)| - |x (t j)|)) := by
        dsimp [ε]
        have hpos : (k : ℝ) + 2 ≠ 0 := by positivity
        exact mul_div_cancel₀ _ hpos
      linarith
    · rintro ⟨R, c, hrc, hR, t, ht, hct⟩
      refine ⟨t, ht, ?_⟩
      rw [norm_sub_finVec (hS t ht).injective v x]
      have hsum : ∑ j : Fin k, (|x (t j) - (v j : ℝ)| - |x (t j)|) ≤ ∑ j : Fin k, (c j : ℝ) :=
        Finset.sum_le_sum fun j _ => le_of_lt (hct j)
      linarith
  rw [hSplit]
  refine MeasurableSet.iUnion fun R => MeasurableSet.iUnion fun c =>
    MeasurableSet.iUnion fun _ => MeasurableSet.inter (measurableSet_norm_lt ι (R : ℝ)) ?_
  by_cases hneg : ∀ j : Fin k, -|(v j : ℝ)| < (c j : ℝ)
  · let J : Finset (Fin k) := Finset.univ.filter (fun j => ¬ (|(v j : ℝ)| < (c j : ℝ)))
    let e : Fin J.card ↪o Fin k := J.orderEmbOfFin rfl
    let S' : Set (Fin J.card → α) := (fun t => t ∘ e) '' S
    have hS' : ∀ t' ∈ S', StrictMono t' := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hS t ht).comp e.strictMono
    let s : Fin k → ℝ := fun j => if 0 < (v j : ℝ) then 1 else -1
    have hEqJ : {x : E | ∃ t ∈ S, ∀ j : Fin k, |x (t j) - (v j : ℝ)| - |x (t j)| < (c j : ℝ)} =
        ⋃ (n : Fin J.card → ℕ),
          {x : E | ∃ t' ∈ S', ∀ i : Fin J.card,
            max ((|(v (e i) : ℝ)| - (c (e i) : ℝ)) / 2) (1 / ((n i : ℝ) + 1)) <
              s (e i) * x (t' i)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht, hct⟩
        have hpos_ex : ∀ i : Fin J.card, ∃ n : ℕ,
            max ((|(v (e i) : ℝ)| - (c (e i) : ℝ)) / 2) (1 / ((n : ℝ) + 1)) <
              s (e i) * x (t (e i)) := by
          intro i
          have hiJ : e i ∈ J := by
            have := Finset.orderEmbOfFin_mem J rfl i
            exact this
          have hnotlt : ¬ (|(v (e i) : ℝ)| < (c (e i) : ℝ)) := (Finset.mem_filter.mp hiJ).2
          have hiff := (abs_sub_sub_abs_lt_iff (x (t (e i))) (v (e i) : ℝ) (c (e i) : ℝ)
            (Rat.cast_ne_zero.mpr (hv (e i)))).mp (hct (e i))
          have hgt : (|(v (e i) : ℝ)| - (c (e i) : ℝ)) / 2 < s (e i) * x (t (e i)) := by
            rcases hiff with h1 | ⟨_, h2⟩
            · exact False.elim (hnotlt h1)
            · exact h2
          have hnonneg : 0 ≤ (|(v (e i) : ℝ)| - (c (e i) : ℝ)) / 2 := by linarith
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_lt hnonneg hgt)
          exact ⟨n, max_lt hgt hn⟩
        choose n hn using hpos_ex
        exact ⟨n, t ∘ e, ⟨t, ht, rfl⟩, hn⟩
      · rintro ⟨n, _, ⟨t, ht, rfl⟩, hnt⟩
        refine ⟨t, ht, fun j => ?_⟩
        rw [abs_sub_sub_abs_lt_iff (x (t j)) (v j : ℝ) (c j : ℝ) (Rat.cast_ne_zero.mpr (hv j))]
        by_cases hj : |(v j : ℝ)| < (c j : ℝ)
        · left; exact hj
        · right
          refine ⟨hneg j, ?_⟩
          have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hmem_range : j ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact hjJ
          obtain ⟨i, rfl⟩ := hmem_range
          exact lt_of_le_of_lt (le_max_left _ _) (hnt i)
    rw [hEqJ]
    refine MeasurableSet.iUnion fun n =>
      measurableSet_exists_strictMono ι J.card S' hS' (fun i => s (e i))
        (fun i => by dsimp [s]; split_ifs <;> simp)
        (fun i => max ((|(v (e i) : ℝ)| - (c (e i) : ℝ)) / 2) (1 / ((n i : ℝ) + 1)))
        (fun i => lt_of_lt_of_le (by positivity) (le_max_right _ _))
  · push Not at hneg
    obtain ⟨j₀, hj₀⟩ := hneg
    have hempty : {x : E | ∃ t ∈ S, ∀ j : Fin k,
        |x (t j) - (v j : ℝ)| - |x (t j)| < (c j : ℝ)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t _ hct
      have h1 := hct j₀
      have h2 : -|(v j₀ : ℝ)| ≤ |x (t j₀) - (v j₀ : ℝ)| - |x (t j₀)| := by
        have htri := abs_sub_abs_le_abs_sub (x (t j₀)) (v j₀ : ℝ)
        linarith [abs_sub_comm (x (t j₀)) (v j₀ : ℝ)]
      linarith
    rw [hempty]
    exact @MeasurableSet.empty E (weakBasicSigma ℝ E)

lemma borel_le_weakBasicSigma : borel E ≤ weakBasicSigma ℝ E := by
  obtain ⟨ι⟩ := nonempty_emb_α
  refine MeasurableSpace.generateFrom_le ?_
  intro U hU
  change IsOpen U at hU
  have hUeq : U =
      ⋃ (k : ℕ) (v : Fin k → ℚ) (_ : ∀ j, v j ≠ 0) (r : ℚ) (_ : (0 : ℚ) < r),
        {x : E | ∃ t ∈ {t : Fin k → α | StrictMono t ∧ Metric.ball (finVec t v) (r : ℝ) ⊆ U},
          x ∈ Metric.ball (finVec t v) (r : ℝ)} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn (half_pos hδ)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      obtain ⟨F, hF⟩ := exists_finset_tail_lt x (half_pos hr_pos)
      have hw_ex : ∀ i : α, ∃ w : ℚ, |x i - (w : ℝ)| < (r : ℝ) / (2 * ((F.card : ℝ) + 1)) :=
        fun i => exists_rat_near (x i) (by positivity)
      choose w hw using hw_ex
      let F' : Finset α := F.filter (fun i => w i ≠ 0)
      let k : ℕ := F'.card
      let e : Fin k ↪o α := F'.orderEmbOfFin rfl
      let v : Fin k → ℚ := fun j => w (e j)
      have hv : ∀ j : Fin k, v j ≠ 0 := fun j =>
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F' rfl j)).2
      have hdist : ‖x - finVec e v‖ < (r : ℝ) := by
        rw [norm_eq_tsum_abs]
        have hsplit : ∑' i : α, |(x - finVec e v) i| =
            ∑ i ∈ F, |(x - finVec e v) i| +
              ∑' i : α, (if i ∉ F then |(x - finVec e v) i| else 0) := by
          have ha : Summable (fun i : α => if i ∈ F then |(x - finVec e v) i| else 0) :=
            summable_of_ne_finset_zero (s := F) fun i hi => by simp [hi]
          have hb : Summable (fun i : α => if i ∉ F then |(x - finVec e v) i| else 0) :=
            Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
              (fun i => by split_ifs <;> simp) (summable_abs (x - finVec e v))
          have hadd := ha.tsum_add hb
          have haeq : ∑' i : α, (if i ∈ F then |(x - finVec e v) i| else 0) =
              ∑ i ∈ F, |(x - finVec e v) i| := by
            rw [tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
            exact Finset.sum_congr rfl fun i hi => by simp [hi]
          rw [haeq] at hadd
          rw [← hadd]
          congr 1; ext i; by_cases hi : i ∈ F <;> simp [hi]
        rw [hsplit]
        have htail : ∑' i : α, (if i ∉ F then |(x - finVec e v) i| else 0) =
            ∑' i : α, (if i ∉ F then |x i| else 0) := by
          congr 1; ext i
          by_cases hi : i ∈ F
          · simp [hi]
          · have hno : ¬ ∃ j : Fin k, e j = i := by
              rintro ⟨j, rfl⟩
              exact hi (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F' rfl j)).1
            simp [hi, lp.coeFn_sub, finVec_apply e.injective, hno]
        have hFsum : ∑ i ∈ F, |(x - finVec e v) i| < (r : ℝ) / 2 := by
          have hterm : ∀ i ∈ F, |(x - finVec e v) i| < (r : ℝ) / (2 * ((F.card : ℝ) + 1)) := by
            intro i hiF
            by_cases hwi : w i = 0
            · have hno : ¬ ∃ j : Fin k, e j = i := by
                rintro ⟨j, rfl⟩
                exact hv j hwi
              have heq : (x - finVec e v) i = x i := by
                simp [lp.coeFn_sub, finVec_apply e.injective, hno]
              rw [heq]
              have hwi' := hw i
              rw [hwi, Rat.cast_zero, sub_zero] at hwi'
              exact hwi'
            · have hiF' : i ∈ F' := Finset.mem_filter.mpr ⟨hiF, hwi⟩
              have hmem_range : i ∈ Set.range e := by
                rw [Finset.range_orderEmbOfFin]
                exact hiF'
              obtain ⟨j, rfl⟩ := hmem_range
              have hex : ∃ j' : Fin k, e j' = e j := ⟨j, rfl⟩
              have hch : Classical.choose hex = j := e.injective (Classical.choose_spec hex)
              have heq : (x - finVec e v) (e j) = x (e j) - (w (e j) : ℝ) := by
                simp [lp.coeFn_sub, finVec_apply e.injective, hex, hch, v]
              rw [heq]
              exact hw (e j)
          calc ∑ i ∈ F, |(x - finVec e v) i|
              ≤ ∑ _i ∈ F, ((r : ℝ) / (2 * ((F.card : ℝ) + 1))) :=
                Finset.sum_le_sum fun i hi => le_of_lt (hterm i hi)
            _ = (F.card : ℝ) * ((r : ℝ) / (2 * ((F.card : ℝ) + 1))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ < (r : ℝ) / 2 := by
                have hpos : (0 : ℝ) < 2 * ((F.card : ℝ) + 1) := by positivity
                rw [mul_div_assoc', div_lt_div_iff₀ hpos two_pos]
                nlinarith
        rw [htail]
        linarith
      refine ⟨k, v, hv, r, Rat.cast_pos.mp hr0, e, ⟨e.strictMono, ?_⟩, ?_⟩
      · intro y hy
        apply hball
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        calc ‖y - x‖ = ‖(y - finVec e v) + (finVec e v - x)‖ := by abel_nf
          _ ≤ ‖y - finVec e v‖ + ‖finVec e v - x‖ := norm_add_le _ _
          _ = ‖y - finVec e v‖ + ‖x - finVec e v‖ := by rw [norm_sub_rev (finVec e v) x]
          _ < (r : ℝ) + (r : ℝ) := add_lt_add hy hdist
          _ < δ := by linarith
      · rw [Metric.mem_ball, dist_eq_norm]
        exact hdist
    · rintro ⟨k, v, _, r, _, t, ⟨_, hsub⟩, hmem⟩
      exact hsub hmem
  rw [hUeq]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun hv => MeasurableSet.iUnion fun r =>
      MeasurableSet.iUnion fun _ =>
        measurableSet_ball_union ι k v hv r
          {t : Fin k → α | StrictMono t ∧ Metric.ball (finVec t v) (r : ℝ) ⊆ U}
          (fun _ ht => ht.1)

lemma borel_eq_weakBasicSigma : borel E = weakBasicSigma ℝ E :=
  le_antisymm borel_le_weakBasicSigma weakBasicSigma_le_borel

section UniverseLift

universe u v

noncomputable instance uliftRealDenselyNormedField : DenselyNormedField (ULift.{u} ℝ) where
  dist_eq x y := by cases x; cases y; exact dist_eq_norm_neg_add _ _
  norm_mul x y := norm_mul x.down y.down
  lt_norm_lt r₁ r₂ h₀ hlt := by
    obtain ⟨x, hx1, hx2⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) r₁ r₂ h₀ hlt
    exact ⟨ULift.up x, hx1, hx2⟩

noncomputable instance uliftRealRCLike : RCLike (ULift.{u} ℝ) where
  star := id
  star_involutive := fun _ => rfl
  star_mul := fun x y => mul_comm x y
  star_add := fun _ _ => rfl
  re :=
    { toFun := ULift.down
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax := fun z => by
    cases z
    change ULift.up _ + _ = _
    simp [Algebra.algebraMap_eq_smul_one]
  ofReal_re_ax := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    change (r • (1 : ULift.{u} ℝ)).down = r
    simp
  ofReal_im_ax := fun _ => rfl
  mul_re_ax := fun _ _ => by simp
  mul_im_ax := fun _ _ => by simp
  conj_re_ax := fun _ => rfl
  conj_im_ax := fun _ => by simp
  conj_I_ax := by simp
  norm_sq_eq_def_ax := fun z => by
    cases z with | up r =>
    change ‖r‖ ^ 2 = r * r + 0 * 0
    simp [sq, Real.norm_eq_abs]
  mul_im_I_ax := fun _ => by simp
  toPartialOrder := inferInstance
  le_iff_re_im := by
    intro z w
    cases z; cases w
    change (_ ≤ _) ↔ (_ ≤ _) ∧ (0 : ℝ) = 0
    simp
  toDecidableEq := Classical.decEq _

noncomputable instance uliftSMul : SMul (ULift.{u} ℝ) (ULift.{v} E) where
  smul r x := ULift.up (r.down • x.down)

noncomputable instance uliftModule : Module (ULift.{u} ℝ) (ULift.{v} E) where
  one_smul x := by cases x; exact congrArg ULift.up (one_smul ℝ _)
  mul_smul r s x := by cases r; cases s; cases x; exact congrArg ULift.up (mul_smul _ _ _)
  smul_zero r := by cases r; exact congrArg ULift.up (smul_zero _)
  smul_add r x y := by cases r; cases x; cases y; exact congrArg ULift.up (smul_add _ _ _)
  add_smul r s x := by cases r; cases s; cases x; exact congrArg ULift.up (add_smul _ _ _)
  zero_smul x := by cases x; exact congrArg ULift.up (zero_smul ℝ _)

noncomputable instance uliftNormedSpace : NormedSpace (ULift.{u} ℝ) (ULift.{v} E) where
  norm_smul_le r x := by
    cases r with | up r =>
    cases x with | up x =>
    exact norm_smul_le r x

lemma not_separable_uliftE : ¬ TopologicalSpace.SeparableSpace (ULift.{v} E) := by
  intro h
  obtain ⟨D, hD_count, hD_dense⟩ := h.exists_countable_dense
  have hdense : Dense (ULift.down '' D) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.mp (hD_dense (ULift.up x)) ε hε
    exact ⟨y.down, ⟨y, hyD, rfl⟩, hy⟩
  exact not_separable_E ⟨⟨ULift.down '' D, hD_count.image _, hdense⟩⟩

lemma borel_uliftE_eq : borel (ULift.{v} E) = weakBasicSigma (ULift.{u} ℝ) (ULift.{v} E) := by
  classical
  have hborel : borel (ULift.{v} E) = MeasurableSpace.comap ULift.down (borel E) := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      intro U hU
      change IsOpen U at hU
      refine ⟨ULift.up ⁻¹' U, MeasurableSpace.measurableSet_generateFrom (hU.preimage continuous_uliftUp), ?_⟩
      ext ⟨x⟩
      simp
    · refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
      refine MeasurableSpace.generateFrom_le ?_
      intro U hU
      change IsOpen U at hU
      exact MeasurableSpace.measurableSet_generateFrom (hU.preimage continuous_uliftDown)
  have hweak : weakBasicSigma (ULift.{u} ℝ) (ULift.{v} E) =
      MeasurableSpace.comap ULift.down (weakBasicSigma ℝ E) := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨x, F, ε, hε, rfl⟩
      let downCLM (f : ULift.{v} E →L[ULift.{u} ℝ] ULift.{u} ℝ) : E →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun y => (f (ULift.up y)).down
            map_add' := fun y₁ y₂ => by
              have h := f.map_add (ULift.up y₁) (ULift.up y₂)
              exact congrArg ULift.down h
            map_smul' := fun r y => by
              have h := f.map_smul (ULift.up r) (ULift.up y)
              exact congrArg ULift.down h }
          ‖f‖
          (fun y => by
            simpa using f.le_opNorm (ULift.up y))
      let F' : Finset (E →L[ℝ] ℝ) := F.image downCLM
      refine ⟨{y : E | ∀ g ∈ F', dist (g y) (g x.down) < ε},
        MeasurableSpace.measurableSet_generateFrom ⟨x.down, F', ε, hε, rfl⟩, ?_⟩
      ext ⟨y⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, F', Finset.mem_image, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]
      rfl
    · refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨x, F, ε, hε, rfl⟩
      let upCLM (f : E →L[ℝ] ℝ) : ULift.{v} E →L[ULift.{u} ℝ] ULift.{u} ℝ :=
        LinearMap.mkContinuous
          { toFun := fun y => ULift.up (f y.down)
            map_add' := fun y₁ y₂ => congrArg ULift.up (f.map_add y₁.down y₂.down)
            map_smul' := fun r y => congrArg ULift.up (f.map_smul r.down y.down) }
          ‖f‖
          (fun y => by
            simpa using f.le_opNorm y.down)
      let F' : Finset (ULift.{v} E →L[ULift.{u} ℝ] ULift.{u} ℝ) := F.image upCLM
      have hpre : ULift.down ⁻¹' {y : E | ∀ f ∈ F, dist (f y) (f x) < ε} =
          {y : ULift.{v} E | ∀ g ∈ F', dist (g y) (g (ULift.up x)) < ε} := by
        ext ⟨y⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, F', Finset.mem_image, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        rfl
      change @MeasurableSet (ULift.{v} E) (weakBasicSigma (ULift.{u} ℝ) (ULift.{v} E))
        (ULift.down ⁻¹' {y : E | ∀ f ∈ F, dist (f y) (f x) < ε})
      rw [hpre]
      exact MeasurableSpace.measurableSet_generateFrom ⟨ULift.up x, F', ε, hε, rfl⟩
  rw [hborel, hweak, borel_eq_weakBasicSigma]

end UniverseLift

end OMA.P_mo_300479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300479.main) := by
  intro h
  have hE := h (ULift ℝ) (ULift OMA.P_mo_300479.E)
  exact OMA.P_mo_300479.not_separable_uliftE (hE.mpr OMA.P_mo_300479.borel_uliftE_eq)
