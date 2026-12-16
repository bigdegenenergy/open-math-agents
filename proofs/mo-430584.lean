import OMAStatements.S_mo_430584

open Filter Set MeasureTheory Matrix Topology
open scoped Pointwise ENNReal
open OMA.S_mo_430584

namespace OMA.P_mo_430584

open Matrix.SpecialLinearGroup

private lemma flow_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    flow hm hn 0 = 1 := by
  apply Subtype.ext
  simp [flow]

private lemma flow_add {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a b : ℝ) :
    flow hm hn (a + b) = flow hm hn a * flow hm hn b := by
  apply Subtype.ext
  change Matrix.diagonal (fun i => Real.exp ((a + b) * rate m n i)) =
    Matrix.diagonal (fun i => Real.exp (a * rate m n i)) *
      Matrix.diagonal (fun i => Real.exp (b * rate m n i))
  simp [diagonal_mul_diagonal, add_mul, Real.exp_add]

private lemma flow_neg {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : ℝ) :
    flow hm hn (-a) = (flow hm hn a)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← flow_add, neg_add_cancel, flow_zero]

private lemma flow_nat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : ℝ) (k : ℕ) :
    flow hm hn (k * a) = flow hm hn a ^ k := by
  induction k with
  | zero => simp [flow_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, flow_add, ih, pow_succ]

private lemma flow_mul_transvection {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {i j : Fin m ⊕ Fin n} (hij : i ≠ j) (a c : ℝ) :
    flow hm hn a * transvection hij c =
      transvection hij (Real.exp (a * (rate m n i - rate m n j)) * c) * flow hm hn a := by
  apply Subtype.ext
  change Matrix.diagonal (fun k => Real.exp (a * rate m n k)) * (1 + Matrix.single i j c) =
    (1 + Matrix.single i j (Real.exp (a * (rate m n i - rate m n j)) * c)) *
      Matrix.diagonal (fun k => Real.exp (a * rate m n k))
  ext p q
  simp only [diagonal_mul, mul_diagonal, Matrix.add_apply]
  by_cases hp : i = p
  · subst p
    by_cases hq : j = q
    · subst q
      simp [hij, Matrix.one_apply, mul_sub, Real.exp_sub]
      field_simp <;> ring
    · simp only [single_apply_of_col_ne i i hq, add_zero, Matrix.one_apply]
      split_ifs with h
      · rw [h]
        simp
      · simp
  · simp only [single_apply_of_row_ne hp j q, add_zero, Matrix.one_apply]
    split_ifs with h
    · rw [h]
      simp
    · simp

private lemma continuous_transvection {m n : ℕ} {i j : Fin m ⊕ Fin n} (hij : i ≠ j) :
    Continuous (fun c : ℝ => (transvection hij c : RealSL m n)) := by
  refine Continuous.subtype_mk ?_ _
  apply continuous_pi
  intro p
  apply continuous_pi
  intro q
  change Continuous (fun c : ℝ => ((1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) +
    Matrix.single i j c) p q)
  simp only [Matrix.add_apply, Matrix.single, of_apply]
  split_ifs <;> fun_prop

private lemma transvection_of_contracting {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {E : Type*} [MetricSpace E] [MulAction (RealSL m n) E]
    [ContinuousSMul (RealSL m n) E] [IsIsometricSMul (RealSL m n) E]
    {i j : Fin m ⊕ Fin n} (hij : i ≠ j) (a c : ℝ) (v : E)
    (ha : flow hm hn a • v = v) (h : a * (rate m n i - rate m n j) < 0) :
    transvection hij c • v = v := by
  let r := Real.exp (a * (rate m n i - rate m n j))
  have hr : r < 1 := (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_zero)
  have ht : Tendsto (fun k : ℕ => r ^ k * c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) hr).mul_const c
  have hlim : Tendsto (fun k : ℕ => (transvection hij (r ^ k * c) : RealSL m n) • v)
      atTop (𝓝 v) := by
    have hc : Continuous (fun z : ℝ => (transvection hij z : RealSL m n) • v) :=
      (continuous_transvection hij).smul continuous_const
    simpa [Function.comp_def] using (hc.tendsto 0).comp ht
  have shifted (k : ℕ) :
      (flow hm hn a ^ k) * transvection hij c =
        transvection hij (r ^ k * c) * (flow hm hn a ^ k) := by
    rw [← flow_nat_mul]
    have he : r ^ k = Real.exp ((k * a) * (rate m n i - rate m n j)) := by
      rw [show r = Real.exp (a * (rate m n i - rate m n j)) from rfl, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [he, flow_mul_transvection hm hn hij]
  have hfix (k : ℕ) : flow hm hn a ^ k • v = v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, ha, ih]
  have hd (k : ℕ) : dist ((transvection hij (r ^ k * c) : RealSL m n) • v) v =
      dist ((transvection hij c : RealSL m n) • v) v := by
    calc
      _ = dist ((transvection hij (r ^ k * c) : RealSL m n) • (flow hm hn a ^ k • v))
          (flow hm hn a ^ k • v) := by rw [hfix]
      _ = dist (flow hm hn a ^ k • ((transvection hij c : RealSL m n) • v))
          (flow hm hn a ^ k • v) := by rw [← mul_smul, ← shifted, mul_smul]
      _ = _ := (isometry_smul E _).dist_eq _ _
  have hdist := hlim.dist (tendsto_const_nhds (x := v) (f := (atTop : Filter ℕ)))
  simp only [hd, dist_self] at hdist
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdist)

private lemma cross_transvection {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {E : Type*} [MetricSpace E] [MulAction (RealSL m n) E]
    [ContinuousSMul (RealSL m n) E] [IsIsometricSMul (RealSL m n) E]
    {i j : Fin m ⊕ Fin n} (hij : i ≠ j) (c t : ℝ) (ht : t ≠ 0) (v : E)
    (hv : flow hm hn t • v = v) (hr : rate m n i ≠ rate m n j) :
    transvection hij c • v = v := by
  rcases lt_or_gt_of_ne (mul_ne_zero ht (sub_ne_zero.mpr hr)) with h | h
  · exact transvection_of_contracting hm hn hij t c v hv h
  · have hneg : flow hm hn (-t) • v = v := by
      rw [flow_neg]
      exact inv_smul_eq_iff.mpr hv.symm
    exact transvection_of_contracting hm hn hij (-t) c v hneg (by rwa [neg_mul, neg_lt_zero])

private lemma transvection_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (c : ℝ) :
    (transvection hik c : Matrix.SpecialLinearGroup ι ℝ) * transvection hkj 1 =
      transvection hij c * (transvection hkj 1 * transvection hik c) := by
  apply Subtype.ext
  simp only [coe_mul, transvection_coe, Matrix.mul_add, Matrix.add_mul, mul_one, one_mul,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hkj.symm, single_mul_single_of_ne _ _ _ _ hik,
    one_mul, mul_one, add_zero, zero_add]
  abel

private lemma diag2n_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (c : ℝ) (hc : c ≠ 0) :
    (diag2n hij c hc : Matrix.SpecialLinearGroup ι ℝ) =
      transvection hij (c - 1) * transvection hij.symm 1 *
      transvection hij (c⁻¹ - 1) * transvection hij.symm (-c) := by
  apply Subtype.ext
  simp only [coe_mul, diag2n_coe, transvection_coe, Matrix.mul_add, Matrix.add_mul,
    mul_one, one_mul, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
    single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, zero_add]
  ext p q
  by_cases hpi : i = p
  · subst p
    by_cases hqj : j = q
    · subst q
      simp [Matrix.single, diagonal_apply, Matrix.one_apply, hij, hij.symm]
      field_simp
      ring
    · by_cases hqi : i = q
      · subst q
        simp [Matrix.single, diagonal_apply, Matrix.one_apply, hij, hij.symm]
        field_simp
        ring
      · simp [Matrix.single, diagonal_apply, Matrix.one_apply, hqj, hqi]
  · by_cases hpj : j = p
    · subst p
      by_cases hqi : i = q
      · subst q
        simp [Matrix.single, diagonal_apply, Matrix.one_apply, hij, hij.symm]
        field_simp
        ring
      · by_cases hqj : j = q
        · subst q
          simp [Matrix.single, diagonal_apply, Matrix.one_apply, hij, hij.symm]
        · simp [Matrix.single, diagonal_apply, Matrix.one_apply, hqi, hqj]
    · simp [Matrix.single, diagonal_apply, Matrix.one_apply, Ne.symm hpi, Ne.symm hpj, hpi, hpj]

private lemma all_fix_of_flow_fix {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {E : Type*} [MetricSpace E] [MulAction (RealSL m n) E]
    [ContinuousSMul (RealSL m n) E] [IsIsometricSMul (RealSL m n) E]
    (t : ℝ) (ht : t ≠ 0) (v : E) (hv : flow hm hn t • v = v) (g : RealSL m n) :
    g • v = v := by
  let i₀ : Fin m ⊕ Fin n := Sum.inl ⟨0, hm⟩
  let j₀ : Fin m ⊕ Fin n := Sum.inr ⟨0, hn⟩
  letI : Nontrivial (Fin m ⊕ Fin n) := ⟨i₀, j₀, by simp [i₀, j₀]⟩
  let H := MulAction.stabilizer (RealSL m n) v
  have hleft (i : Fin m) (j : Fin n) : rate m n (.inl i) ≠ rate m n (.inr j) := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hmR
    have hneg : -(n : ℝ)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hnR)
    exact ne_of_gt (lt_trans hneg hpos)
  have hcross {i j : Fin m ⊕ Fin n} (hij : i ≠ j)
      (hr : rate m n i ≠ rate m n j) (c : ℝ) :
      transvection hij c ∈ H := cross_transvection hm hn hij c t ht v hv hr
  have hbridge {i j k : Fin m ⊕ Fin n} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
      (hri : rate m n i ≠ rate m n k) (hrj : rate m n k ≠ rate m n j) (c : ℝ) :
      transvection hij c ∈ H := by
    have hA := hcross hik hri c
    have hB := hcross hkj hrj 1
    have h := H.mul_mem (H.mul_mem hA hB) (H.inv_mem (H.mul_mem hB hA))
    rwa [transvection_comp hij hik hkj c, mul_inv_cancel_right] at h
  have hgen (i j : Fin m ⊕ Fin n) (hij : i ≠ j) (c : ℝ) :
      transvection hij c ∈ H := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact hbridge (k := j₀) hij (by simp [j₀]) (by simp [j₀])
          (hleft i ⟨0, hn⟩) (hleft j ⟨0, hn⟩).symm c
      | inr j => exact hcross hij (hleft i j) c
    | inr i =>
      cases j with
      | inl j => exact hcross hij (hleft j i).symm c
      | inr j =>
        exact hbridge (k := i₀) hij (by simp [i₀]) (by simp [i₀])
          (hleft ⟨0, hm⟩ i).symm (hleft ⟨0, hm⟩ j) c
  change g ∈ H
  refine diagonal_transvection_induction' (· ∈ H) g ?_ hgen (fun _ _ => H.mul_mem)
  intro i j hij c hc
  rw [diag2n_factor hij c hc]
  exact H.mul_mem (H.mul_mem (H.mul_mem (hgen i j hij _) (hgen j i hij.symm _))
    (hgen i j hij _)) (hgen j i hij.symm _)

private lemma aeconst_of_transitive {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G X] [MulAction.IsPretransitive G X]
    [MeasurableSpace X] [MeasurableSMul₂ G X]
    (μ : Measure X) [IsProbabilityMeasure μ] {s : Set X} (hs : MeasurableSet s)
    (hinv : ∀ g : G, (fun x : X => g • x) ⁻¹' s =ᵐ[μ] s) : EventuallyConst s (ae μ) := by
  let ν : Measure G := Measure.haar
  have hmeas : MeasurableSet {p : G × X | p.1 • p.2 ∈ s ↔ p.2 ∈ s} := by
    exact (hs.preimage measurable_smul).iff (hs.preimage measurable_snd)
  have hx : ∀ᵐ x ∂μ, ∀ᵐ g ∂ν, g • x ∈ s ↔ x ∈ s :=
    (Measure.ae_ae_comm hmeas).mp (Eventually.of_forall fun g => (hinv g).mem_iff)
  obtain ⟨x₀, hx₀⟩ := hx.exists
  have hsame : ∀ᵐ x ∂μ, x ∈ s ↔ x₀ ∈ s := by
    filter_upwards [hx] with x hx
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G x₀ x
    have hkq := quasiMeasurePreserving_mul_right (μ := ν) k
    have hk₀ : ∀ᵐ g ∂ν, g • x ∈ s ↔ x₀ ∈ s := by
      simpa only [mul_smul, hk] using hkq.ae hx₀
    obtain ⟨g, hg, hg₀⟩ := (hx.and hk₀).exists
    exact hg.symm.trans hg₀
  rw [eventuallyConst_set]
  by_cases h₀ : x₀ ∈ s
  · exact Or.inl (hsame.mono fun _ h => h.mpr h₀)
  · exact Or.inr (hsame.mono fun _ h => fun h' => h₀ (h.mp h'))

private lemma closed_integerSubgroup (m n : ℕ) :
    IsClosed (integerSubgroup m n : Set (RealSL m n)) :=
  Int.isClosedEmbedding_coe_real.specialLinearGroup_map.isClosed_range

private lemma ergodic_flow {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) (ht : t ≠ 0)
    (μ : Measure (LatticeSpace m n)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (RealSL m n) (LatticeSpace m n) μ] :
    Ergodic (fun x : LatticeSpace m n => flow hm hn t • x) μ := by
  classical
  letI : IsClosed (integerSubgroup m n : Set (RealSL m n)) := closed_integerSubgroup m n
  haveI : LocallyCompactSpace (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace ((Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ))
  haveI : LocallyCompactSpace (RealSL m n) := isClosedEmbedding_val.locallyCompactSpace
  let hSL := (isClosedEmbedding_val (n := Fin m ⊕ Fin n) (R := ℝ))
  haveI : SecondCountableTopology (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology ((Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ))
  haveI : SecondCountableTopology (RealSL m n) := hSL.isInducing.secondCountableTopology
  haveI : T2Space (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    inferInstanceAs (T2Space ((Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ))
  haveI : T2Space (RealSL m n) := hSL.isEmbedding.t2Space
  haveI : T2Space (LatticeSpace m n) := QuotientGroup.instT2Space
  haveI : SecondCountableTopology (LatticeSpace m n) := inferInstance
  haveI : LocallyCompactSpace (LatticeSpace m n) := inferInstance
  haveI : μ.InnerRegularCompactLTTop := inferInstance
  borelize (RealSL m n)
  refine ⟨measurePreserving_smul _ _, ⟨fun s hs hfixed => ?_⟩⟩
  let v : Lp ℝ 1 μ := indicatorConstLp 1 hs (measure_ne_top μ s) 1
  let ρ : RealSL m n →* DomMulAct (RealSL m n) :=
    { toFun := fun g => DomMulAct.mk g⁻¹
      map_one' := by simp [DomMulAct.mk_one]
      map_mul' := fun g h => by rw [_root_.mul_inv_rev, DomMulAct.mk_mul] }
  letI : MulAction (RealSL m n) (Lp ℝ 1 μ) := MulAction.compHom _ ρ
  letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : ContinuousSMul (RealSL m n) (Lp ℝ 1 μ) := ⟨by
    have hρ : Continuous ρ := DomMulAct.continuous_mk.comp continuous_inv
    exact (hρ.comp continuous_fst).smul continuous_snd⟩
  letI : IsIsometricSMul (RealSL m n) (Lp ℝ 1 μ) := ⟨fun g =>
    isometry_smul (Lp ℝ 1 μ) (ρ g)⟩
  have hpre (g : RealSL m n) :
      DomMulAct.mk g • v = v ↔ (fun x : LatticeSpace m n => g • x) ⁻¹' s =ᵐ[μ] s := by
    have hcoe : ⇑v =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have hcoeg := (measurePreserving_smul g μ).quasiMeasurePreserving.ae hcoe
    have hfun : ⇑(DomMulAct.mk g • v) =ᵐ[μ]
        (fun x : LatticeSpace m n => s.indicator (fun _ => (1 : ℝ)) (g • x)) :=
      (DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g) v).trans hcoeg
    constructor
    · intro h
      rw [h] at hfun
      have hval := hfun.symm.trans hcoe
      filter_upwards [hval] with x hx
      change (g • x ∈ s) = (x ∈ s)
      by_cases ha : g • x ∈ s <;> by_cases hb : x ∈ s <;>
        simp_all [Set.indicator_of_mem, Set.indicator_of_notMem]
    · intro h
      apply Lp.ext
      refine hfun.trans (EventuallyEq.trans ?_ hcoe.symm)
      filter_upwards [h] with x hx
      change (g • x ∈ s) = (x ∈ s) at hx
      by_cases ha : g • x ∈ s <;> by_cases hb : x ∈ s <;>
        simp_all [Set.indicator_of_mem, Set.indicator_of_notMem]
  have hv : flow hm hn (-t) • v = v := by
    change DomMulAct.mk (flow hm hn (-t))⁻¹ • v = v
    rw [flow_neg, inv_inv]
    exact (hpre _).mpr (EventuallyEq.of_eq hfixed)
  refine aeconst_of_transitive μ hs fun g => (hpre g).mp ?_
  have h := all_fix_of_flow_fix hm hn (-t) (neg_ne_zero.mpr ht) v hv g⁻¹
  change DomMulAct.mk (g⁻¹)⁻¹ • v = v at h
  simpa only [inv_inv] using h

end OMA.P_mo_430584

theorem OMA.solution : type_of% @OMA.S_mo_430584.main := by
  intro m n hm hn t ht μ hμ hinv
  exact OMA.P_mo_430584.ergodic_flow hm hn t ht μ
