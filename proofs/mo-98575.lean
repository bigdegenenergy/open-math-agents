import OMAStatements.S_mo_98575

open OMA.S_mo_98575 Set MeasureTheory Topology
open scoped ENNReal

namespace OMA.P_mo_98575

noncomputable section

def planeEquivFin2 : Plane ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' _ _ := by
    ext i
    fin_cases i <;> rfl
  map_smul' _ _ := by
    ext i
    fin_cases i <;> rfl

def chordLinear (u v : Plane) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

lemma chordLinear_apply (u v h : Plane) :
    chordLinear u v h = (h.1 * u.1 - h.2 * v.1, h.1 * u.2 - h.2 * v.2) := by
  ext <;> simp [chordLinear, smul_eq_mul]

lemma planeEquivFin2_apply (p : Plane) : planeEquivFin2 p = ![p.1, p.2] := rfl

lemma planeEquivFin2_symm_apply (v : Fin 2 → ℝ) : planeEquivFin2.symm v = (v 0, v 1) := rfl

lemma chordLinear_det (u v : Plane) :
    (chordLinear u v).det = -cross u v := by
  change LinearMap.det (chordLinear u v).toLinearMap = -cross u v
  rw [← LinearMap.det_conj (chordLinear u v).toLinearMap planeEquivFin2, ← LinearMap.det_toMatrix',
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, LinearEquiv.conj_apply, planeEquivFin2_apply,
    planeEquivFin2_symm_apply, chordLinear_apply, cross, Pi.single_apply]
  ring

def chordEquiv (u v : Plane) (h : cross u v ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (chordLinear u v).toLinearMap
      invFun := fun w =>
        ((w.1 * v.2 - w.2 * v.1) / cross u v, (w.1 * u.2 - w.2 * u.1) / cross u v)
      left_inv := fun p => by
        change (((chordLinear u v p).1 * v.2 - (chordLinear u v p).2 * v.1) / cross u v,
          ((chordLinear u v p).1 * u.2 - (chordLinear u v p).2 * u.1) / cross u v) = p
        rw [chordLinear_apply]
        ext <;> dsimp only <;> rw [div_eq_iff h] <;> simp only [cross] <;> ring
      right_inv := fun w => by
        change chordLinear u v
          ((w.1 * v.2 - w.2 * v.1) / cross u v, (w.1 * u.2 - w.2 * u.1) / cross u v) = w
        rw [chordLinear_apply]
        ext <;> dsimp only <;>
          (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff h];
            simp only [cross]; ring) }

lemma chordEquiv_coe (u v : Plane) (h : cross u v ≠ 0) :
    (chordEquiv u v h : Plane →L[ℝ] Plane) = chordLinear u v := by
  ext p <;> rfl

lemma hasStrictDerivAt_lift {γ : ParameterCircle → Plane} (hC1 : ContDiff ℝ 1 (lift γ)) (t : ℝ) :
    HasStrictDerivAt (lift γ) (deriv (lift γ) t) t := by
  have h1 := (hC1.hasStrictFDerivAt one_ne_zero (x := t)).hasStrictDerivAt
  have h2 : deriv (lift γ) t = fderiv ℝ (lift γ) t 1 := by
    rw [h1.hasDerivAt.deriv]
  rw [h2]
  exact h1

lemma hasStrictFDerivAt_chord {γ : ParameterCircle → Plane} (hC1 : ContDiff ℝ 1 (lift γ))
    (p : Plane) :
    HasStrictFDerivAt (chord γ) (chordLinear (deriv (lift γ) p.1) (deriv (lift γ) p.2)) p := by
  have h1 := (hasStrictDerivAt_lift hC1 p.1).hasStrictFDerivAt.comp p
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h2 := (hasStrictDerivAt_lift hC1 p.2).hasStrictFDerivAt.comp p
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have hsub := h1.sub h2
  have heq :
      ContinuousLinearMap.toSpanSingleton ℝ (deriv (lift γ) p.1) ∘L ContinuousLinearMap.fst ℝ ℝ ℝ -
        ContinuousLinearMap.toSpanSingleton ℝ (deriv (lift γ) p.2) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ =
      chordLinear (deriv (lift γ) p.1) (deriv (lift γ) p.2) := by
    ext h <;> simp [chordLinear]
  rwa [heq] at hsub

lemma continuous_gamma {γ : ParameterCircle → Plane} (hC1 : ContDiff ℝ 1 (lift γ)) :
    Continuous γ := by
  have hq : Topology.IsQuotientMap ((↑) : ℝ → ParameterCircle) :=
    QuotientAddGroup.isQuotientMap_mk _
  rw [hq.continuous_iff]
  exact hC1.continuous

lemma exists_local_inj_lift {γ : ParameterCircle → Plane} (hC1 : ContDiff ℝ 1 (lift γ))
    (hreg : ∀ t, deriv (lift γ) t ≠ 0) (t : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ InjOn (lift γ) (Ioo (t - δ) (t + δ)) := by
  have hcont : Continuous (deriv (lift γ)) := hC1.continuous_deriv_one
  have hdiff : ∀ s, HasDerivAt (lift γ) (deriv (lift γ) s) s :=
    fun s => (hasStrictDerivAt_lift hC1 s).hasDerivAt
  have hne := hreg t
  by_cases h1 : (deriv (lift γ) t).1 ≠ 0
  · have hf1_deriv : ∀ s, HasDerivAt (fun x => (lift γ x).1) (deriv (lift γ) s).1 s :=
      fun s => (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := lift γ s)).comp_hasDerivAt s (hdiff s)
    have hf1_eq : ∀ s, deriv (fun x => (lift γ x).1) s = (deriv (lift γ) s).1 :=
      fun s => (hf1_deriv s).deriv
    have hcont1 : Continuous (fun s => (deriv (lift γ) s).1) := continuous_fst.comp hcont
    rcases lt_or_gt_of_ne h1 with hneg | hpos
    · have hopen : IsOpen {s | (deriv (lift γ) s).1 < 0} := isOpen_lt hcont1 continuous_const
      obtain ⟨δ0, hδ0, hsub⟩ := Metric.isOpen_iff.mp hopen t hneg
      refine ⟨min (δ0 / 2) (1 / 4), by positivity, by linarith [min_le_right (δ0 / 2) (1 / 4)], ?_⟩
      set δ := min (δ0 / 2) (1 / 4)
      have hanti : StrictAntiOn (fun x => (lift γ x).1) (Ioo (t - δ) (t + δ)) := by
        apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
        · exact (continuous_fst.comp hC1.continuous).continuousOn
        · intro s hs
          rw [interior_Ioo] at hs
          rw [hf1_eq]
          apply hsub
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hδle : δ ≤ δ0 / 2 := min_le_left _ _
          constructor <;> linarith [hs.1, hs.2]
      intro x hx y hy hxy
      exact hanti.injOn hx hy (congrArg Prod.fst hxy)
    · have hopen : IsOpen {s | 0 < (deriv (lift γ) s).1} := isOpen_lt continuous_const hcont1
      obtain ⟨δ0, hδ0, hsub⟩ := Metric.isOpen_iff.mp hopen t hpos
      refine ⟨min (δ0 / 2) (1 / 4), by positivity, by linarith [min_le_right (δ0 / 2) (1 / 4)], ?_⟩
      set δ := min (δ0 / 2) (1 / 4)
      have hmono : StrictMonoOn (fun x => (lift γ x).1) (Ioo (t - δ) (t + δ)) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        · exact (continuous_fst.comp hC1.continuous).continuousOn
        · intro s hs
          rw [interior_Ioo] at hs
          rw [hf1_eq]
          apply hsub
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hδle : δ ≤ δ0 / 2 := min_le_left _ _
          constructor <;> linarith [hs.1, hs.2]
      intro x hx y hy hxy
      exact hmono.injOn hx hy (congrArg Prod.fst hxy)
  · have h2 : (deriv (lift γ) t).2 ≠ 0 := by
      intro h2'
      apply hne
      ext
      · exact not_not.mp h1
      · exact h2'
    have hf2_deriv : ∀ s, HasDerivAt (fun x => (lift γ x).2) (deriv (lift γ) s).2 s :=
      fun s => (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := lift γ s)).comp_hasDerivAt s (hdiff s)
    have hf2_eq : ∀ s, deriv (fun x => (lift γ x).2) s = (deriv (lift γ) s).2 :=
      fun s => (hf2_deriv s).deriv
    have hcont2 : Continuous (fun s => (deriv (lift γ) s).2) := continuous_snd.comp hcont
    rcases lt_or_gt_of_ne h2 with hneg | hpos
    · have hopen : IsOpen {s | (deriv (lift γ) s).2 < 0} := isOpen_lt hcont2 continuous_const
      obtain ⟨δ0, hδ0, hsub⟩ := Metric.isOpen_iff.mp hopen t hneg
      refine ⟨min (δ0 / 2) (1 / 4), by positivity, by linarith [min_le_right (δ0 / 2) (1 / 4)], ?_⟩
      set δ := min (δ0 / 2) (1 / 4)
      have hanti : StrictAntiOn (fun x => (lift γ x).2) (Ioo (t - δ) (t + δ)) := by
        apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
        · exact (continuous_snd.comp hC1.continuous).continuousOn
        · intro s hs
          rw [interior_Ioo] at hs
          rw [hf2_eq]
          apply hsub
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hδle : δ ≤ δ0 / 2 := min_le_left _ _
          constructor <;> linarith [hs.1, hs.2]
      intro x hx y hy hxy
      exact hanti.injOn hx hy (congrArg Prod.snd hxy)
    · have hopen : IsOpen {s | 0 < (deriv (lift γ) s).2} := isOpen_lt continuous_const hcont2
      obtain ⟨δ0, hδ0, hsub⟩ := Metric.isOpen_iff.mp hopen t hpos
      refine ⟨min (δ0 / 2) (1 / 4), by positivity, by linarith [min_le_right (δ0 / 2) (1 / 4)], ?_⟩
      set δ := min (δ0 / 2) (1 / 4)
      have hmono : StrictMonoOn (fun x => (lift γ x).2) (Ioo (t - δ) (t + δ)) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        · exact (continuous_snd.comp hC1.continuous).continuousOn
        · intro s hs
          rw [interior_Ioo] at hs
          rw [hf2_eq]
          apply hsub
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hδle : δ ≤ δ0 / 2 := min_le_left _ _
          constructor <;> linarith [hs.1, hs.2]
      intro x hx y hy hxy
      exact hmono.injOn hx hy (congrArg Prod.snd hxy)

lemma crossingPairs_finite {γ : ParameterCircle → Plane} (hC1 : ContDiff ℝ 1 (lift γ))
    (hreg : ∀ t, deriv (lift γ) t ≠ 0) (htrans : Transverse γ) :
    {q : ParameterCircle × ParameterCircle | q.1 ≠ q.2 ∧ γ q.1 = γ q.2}.Finite := by
  set X : Set (ParameterCircle × ParameterCircle) := {q | q.1 ≠ q.2 ∧ γ q.1 = γ q.2}
  have hγ_cont : Continuous γ := continuous_gamma hC1
  have hX_closed : IsClosed X := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_forall_mem_open]
    intro q hq
    by_cases heq : γ q.1 = γ q.2
    · have hq12 : q.1 = q.2 := by
        by_contra hne
        exact hq ⟨hne, heq⟩
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective q.1
      obtain ⟨δ, hδpos, hδhalf, hinj⟩ := exists_local_inj_lift hC1 hreg t
      set U : Set ParameterCircle := ((↑) : ℝ → ParameterCircle) '' Ioo (t - δ) (t + δ)
      have hU_open : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
      have hq1U : q.1 ∈ U := ⟨t, ⟨by linarith, by linarith⟩, ht⟩
      refine ⟨U ×ˢ U, ?_, hU_open.prod hU_open, ⟨hq1U, hq12 ▸ hq1U⟩⟩
      rintro ⟨s1, s2⟩ ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, rfl⟩⟩ ⟨hne, hγeq⟩
      have hx12 : x1 = x2 := hinj hx1 hx2 hγeq
      exact hne (congrArg _ hx12)
    · refine ⟨{p | γ p.1 ≠ γ p.2}, fun p hp hX => hp hX.2, ?_, heq⟩
      exact (isClosed_eq (hγ_cont.comp continuous_fst) (hγ_cont.comp continuous_snd)).isOpen_compl
  have hX_compact : IsCompact X := hX_closed.isCompact
  have hisol : ∀ q ∈ X, ∃ N : Set (ParameterCircle × ParameterCircle),
      IsOpen N ∧ q ∈ N ∧ N ∩ X ⊆ {q} := by
    intro q hq
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective q.1
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective q.2
    have hst_ne : (s : ParameterCircle) ≠ (t : ParameterCircle) := by
      rw [hs, ht]
      exact hq.1
    have hst_eq : lift γ s = lift γ t := by
      simp only [lift, hs, ht]
      exact hq.2
    have hcross : cross (deriv (lift γ) s) (deriv (lift γ) t) ≠ 0 :=
      htrans s t hst_ne hst_eq
    have hfderiv : HasStrictFDerivAt (chord γ)
        (chordEquiv (deriv (lift γ) s) (deriv (lift γ) t) hcross : Plane →L[ℝ] Plane) (s, t) := by
      rw [chordEquiv_coe]
      exact hasStrictFDerivAt_chord hC1 (s, t)
    set e := hfderiv.toOpenPartialHomeomorph (chord γ)
    have hmem : (s, t) ∈ e.source := hfderiv.mem_toOpenPartialHomeomorph_source
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp e.open_source (s, t) hmem
    set U1 : Set ParameterCircle := ((↑) : ℝ → ParameterCircle) '' Ioo (s - δ) (s + δ)
    set U2 : Set ParameterCircle := ((↑) : ℝ → ParameterCircle) '' Ioo (t - δ) (t + δ)
    have hU1_open : IsOpen U1 := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hU2_open : IsOpen U2 := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    refine ⟨U1 ×ˢ U2, hU1_open.prod hU2_open,
      ⟨⟨s, ⟨by linarith, by linarith⟩, hs⟩, ⟨t, ⟨by linarith, by linarith⟩, ht⟩⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, huv⟩
    have hxy_ball : (x, y) ∈ Metric.ball (s, t) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hxy_src : (x, y) ∈ e.source := hball hxy_ball
    have hchord_eq : e (x, y) = e (s, t) := by
      simp only [e, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, chord, lift]
      have hxy_eq : γ (x : ParameterCircle) = γ (y : ParameterCircle) := huv.2
      rw [hxy_eq, sub_self, hs, ht, hq.2, sub_self]
    have hpair_eq : (x, y) = (s, t) := e.injOn hxy_src hmem hchord_eq
    rcases Prod.mk.inj hpair_eq with ⟨rfl, rfl⟩
    ext
    · exact hs
    · exact ht
  choose N hN_open hN_mem hN_sub using hisol
  have hcover : X ⊆ ⋃ q : X, N q.1 q.2 := fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hN_mem q hq⟩
  obtain ⟨F, hF⟩ := hX_compact.elim_finite_subcover (fun q : X => N q.1 q.2)
    (fun q => hN_open q.1 q.2) hcover
  have hX_sub : X ⊆ (Subtype.val : X → ParameterCircle × ParameterCircle) '' (F : Set X) := by
    intro q hq
    have hmem := hF hq
    rw [mem_iUnion₂] at hmem
    rcases hmem with ⟨p, hpF, hqNp⟩
    have hqp : q = p.1 := hN_sub p.1 p.2 ⟨hqNp, hq⟩
    exact ⟨p, hpF, hqp.symm⟩
  exact (F.finite_toSet.image _).subset hX_sub

lemma disk_isOpen (r : ℝ) : IsOpen (disk r) := by
  have hcont : Continuous (fun p : Plane => p.1 ^ 2 + p.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  exact isOpen_lt hcont continuous_const

lemma disk_subset_ball {r : ℝ} (hr : 0 ≤ r) : disk r ⊆ Metric.ball (0 : Plane) r := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 < r ^ 2 at hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
  have h1 : p.1 ^ 2 < r ^ 2 := by nlinarith [sq_nonneg p.2, hp]
  have h2 : p.2 ^ 2 < r ^ 2 := by nlinarith [sq_nonneg p.1, hp]
  exact ⟨by nlinarith [sq_abs p.1, abs_nonneg p.1], by nlinarith [sq_abs p.2, abs_nonneg p.2]⟩

lemma disk_volume_ne_zero {r : ℝ} (hr : 0 < r) : volume (disk r) ≠ 0 := by
  refine ne_of_gt ((disk_isOpen r).measure_pos volume ⟨(0, 0), ?_⟩)
  change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < r ^ 2
  nlinarith

lemma disk_volume_ne_top {r : ℝ} (hr : 0 < r) : volume (disk r) ≠ ⊤ := by
  exact ne_of_lt (lt_of_le_of_lt (measure_mono (disk_subset_ball hr.le)) measure_ball_lt_top)

lemma window_isCompact_pos {a ε : ℝ} (hε : 0 < ε) : IsCompact (window a ε) := by
  have hclosed : IsClosed (window a ε) := by
    have h1 : IsClosed {p : Plane | a + ε ≤ p.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {p : Plane | p.2 ≤ a + 1 - ε} := isClosed_le continuous_snd continuous_const
    have h3 : IsClosed {p : Plane | p.1 + ε ≤ p.2} :=
      isClosed_le (continuous_fst.add continuous_const) continuous_snd
    exact h1.inter (h2.inter h3)
  have hsub : window a ε ⊆ Icc (a + ε) (a + 1 - ε) ×ˢ Icc (a + ε) (a + 1 - ε) := by
    intro p hp
    rcases hp with ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h2⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

end

end OMA.P_mo_98575

theorem OMA.solution : type_of% @OMA.S_mo_98575.main := by
  intro γ hC1 hreg htrans hnotriple
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  set X : Set (ParameterCircle × ParameterCircle) := {q | q.1 ≠ q.2 ∧ γ q.1 = γ q.2}
  have hX_fin : X.Finite := OMA.P_mo_98575.crossingPairs_finite hC1 hreg htrans
  have hdp_eq : doublePoints γ = (fun q : ParameterCircle × ParameterCircle => γ q.1) '' X := by
    ext x
    constructor
    · rintro ⟨s, t, hne, hs, ht⟩
      exact ⟨(s, t), ⟨hne, hs.trans ht.symm⟩, hs⟩
    · rintro ⟨⟨s, t⟩, ⟨hne, hst⟩, rfl⟩
      exact ⟨s, t, hne, rfl, hst.symm⟩
  have hdp_fin : (doublePoints γ).Finite := hdp_eq ▸ hX_fin.image _
  refine ⟨hdp_fin, ?_⟩
  -- Choose a : ℝ such that (a : ParameterCircle) is not a crossing parameter
  set S_cross : Set ParameterCircle := Prod.fst '' X
  have hScross_fin : S_cross.Finite := hX_fin.image _
  have hScross_ne_univ : S_cross ≠ univ := by
    intro huniv
    have hinf : Infinite ParameterCircle := by
      refine Infinite.of_injective (fun x : Ico (0 : ℝ) 1 => (x.1 : ParameterCircle)) ?_
      intro x y hxy
      exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := 1)
        (by simpa using x.2) (by simpa using y.2)).mp hxy)
    exact Set.infinite_univ (huniv ▸ hScross_fin)
  obtain ⟨a0, ha0⟩ := Set.nonempty_compl.mpr hScross_ne_univ
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective a0
  have ha_not : (a : ParameterCircle) ∉ S_cross := ha.symm ▸ ha0
  -- Ordered crossing pairs in the open triangle a < p.1 < p.2 < a + 1
  set P : Set Plane := {p | a < p.1 ∧ p.1 < p.2 ∧ p.2 < a + 1 ∧ lift γ p.1 = lift γ p.2}
  have hbij : BijOn (fun p : Plane => lift γ p.1) P (doublePoints γ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hne : (p.1 : ParameterCircle) ≠ (p.2 : ParameterCircle) := by
        intro heq
        have h12 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) (p := 1)
          ⟨hp.1.le, by linarith [hp.2.1, hp.2.2.1]⟩
          ⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩).mp heq
        linarith [hp.2.1]
      exact ⟨(p.1 : ParameterCircle), (p.2 : ParameterCircle), hne, rfl, hp.2.2.2.symm⟩
    · intro p hp q hq hpq
      have hp_ne : (p.1 : ParameterCircle) ≠ (p.2 : ParameterCircle) := by
        intro heq
        have h12 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) (p := 1)
          ⟨hp.1.le, by linarith [hp.2.1, hp.2.2.1]⟩
          ⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩).mp heq
        linarith [hp.2.1]
      have hq_ne : (q.1 : ParameterCircle) ≠ (q.2 : ParameterCircle) := by
        intro heq
        have h12 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) (p := 1)
          ⟨hq.1.le, by linarith [hq.2.1, hq.2.2.1]⟩
          ⟨by linarith [hq.1, hq.2.1], hq.2.2.1⟩).mp heq
        linarith [hq.2.1]
      have hq1_mem : (q.1 : ParameterCircle) = (p.1 : ParameterCircle) ∨
          (q.1 : ParameterCircle) = (p.2 : ParameterCircle) :=
        hnotriple _ _ _ hp_ne hp.2.2.2 hpq
      have hq2_mem : (q.2 : ParameterCircle) = (p.1 : ParameterCircle) ∨
          (q.2 : ParameterCircle) = (p.2 : ParameterCircle) :=
        hnotriple _ _ _ hp_ne hp.2.2.2 (hpq.trans hq.2.2.2)
      have hp1Ico : p.1 ∈ Ico a (a + 1) := ⟨hp.1.le, by linarith [hp.2.1, hp.2.2.1]⟩
      have hp2Ico : p.2 ∈ Ico a (a + 1) := ⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩
      have hq1Ico : q.1 ∈ Ico a (a + 1) := ⟨hq.1.le, by linarith [hq.2.1, hq.2.2.1]⟩
      have hq2Ico : q.2 ∈ Ico a (a + 1) := ⟨by linarith [hq.1, hq.2.1], hq.2.2.1⟩
      rcases hq1_mem with hq1 | hq1 <;> rcases hq2_mem with hq2 | hq2
      · exfalso; exact hq_ne (hq1.trans hq2.symm)
      · have h1 : q.1 = p.1 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hq1Ico hp1Ico).mp hq1
        have h2 : q.2 = p.2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hq2Ico hp2Ico).mp hq2
        exact Prod.ext h1.symm h2.symm
      · have h1 : q.1 = p.2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hq1Ico hp2Ico).mp hq1
        have h2 : q.2 = p.1 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hq2Ico hp1Ico).mp hq2
        linarith [hp.2.1, hq.2.1]
      · exfalso; exact hq_ne (hq1.trans hq2.symm)
    · intro x hx
      rcases hx with ⟨s, t, hne, hs, ht⟩
      have hs_ne_a : s ≠ (a : ParameterCircle) := by
        rintro rfl
        exact ha_not ⟨(a, t), ⟨hne, hs.trans ht.symm⟩, rfl⟩
      have ht_ne_a : t ≠ (a : ParameterCircle) := by
        rintro rfl
        exact ha_not ⟨(a, s), ⟨hne.symm, ht.trans hs.symm⟩, rfl⟩
      set s' : ℝ := (AddCircle.equivIco 1 a s : ℝ)
      set t' : ℝ := (AddCircle.equivIco 1 a t : ℝ)
      have hs'_coe : (s' : ParameterCircle) = s := AddCircle.coe_equivIco
      have ht'_coe : (t' : ParameterCircle) = t := AddCircle.coe_equivIco
      have hs'_mem : s' ∈ Ico a (a + 1) := (AddCircle.equivIco 1 a s).2
      have ht'_mem : t' ∈ Ico a (a + 1) := (AddCircle.equivIco 1 a t).2
      have hs'_gt : a < s' :=
        lt_of_le_of_ne hs'_mem.1 (fun heq => hs_ne_a (hs'_coe.symm.trans (congrArg _ heq.symm)))
      have ht'_gt : a < t' :=
        lt_of_le_of_ne ht'_mem.1 (fun heq => ht_ne_a (ht'_coe.symm.trans (congrArg _ heq.symm)))
      have hst'_ne : s' ≠ t' := by
        intro heq
        exact hne (hs'_coe.symm.trans ((congrArg _ heq).trans ht'_coe))
      rcases lt_or_gt_of_ne hst'_ne with hlt | hgt
      · refine ⟨(s', t'), ⟨hs'_gt, hlt, ht'_mem.2, ?_⟩, ?_⟩
        · simp only [lift, hs'_coe, ht'_coe, hs, ht]
        · simp only [lift, hs'_coe, hs]
      · refine ⟨(t', s'), ⟨ht'_gt, hgt, hs'_mem.2, ?_⟩, ?_⟩
        · simp only [lift, hs'_coe, ht'_coe, hs, ht]
        · simp only [lift, ht'_coe, ht]
  have hP_fin : P.Finite := Set.Finite.of_finite_image (hbij.image_eq ▸ hdp_fin) hbij.injOn
  have hP_ncard : P.ncard = (doublePoints γ).ncard := by
    rw [← hbij.image_eq, Set.ncard_image_of_injOn hbij.injOn]
  -- Choose ε > 0 such that every p ∈ P lies in the interior of window a ε
  set Pfin : Finset Plane := hP_fin.toFinset
  have hPfin_mem : ∀ p, p ∈ Pfin ↔ p ∈ P := fun p => hP_fin.mem_toFinset
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ P, a + ε < p.1 ∧ p.2 < a + 1 - ε ∧ p.1 + ε < p.2 := by
    by_cases hne : Pfin.Nonempty
    · set m : Plane → ℝ := fun p => min (p.1 - a) (min (a + 1 - p.2) (p.2 - p.1))
      set M : ℝ := Pfin.inf' hne m
      have hM_pos : 0 < M := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hp' := (hPfin_mem p).mp hp
        simp only [m, lt_min_iff]
        exact ⟨by linarith [hp'.1], by linarith [hp'.2.2.1], by linarith [hp'.2.1]⟩
      refine ⟨M / 2, half_pos hM_pos, fun p hp => ?_⟩
      have hle : M ≤ m p := Finset.inf'_le m ((hPfin_mem p).mpr hp)
      have h1 : M ≤ p.1 - a := le_trans hle (min_le_left _ _)
      have h2 : M ≤ a + 1 - p.2 := le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : M ≤ p.2 - p.1 := le_trans hle (le_trans (min_le_right _ _) (min_le_right _ _))
      exact ⟨by linarith, by linarith, by linarith⟩
    · refine ⟨1 / 4, by norm_num, fun p hp => ?_⟩
      exfalso
      exact hne ⟨p, (hPfin_mem p).mpr hp⟩
  obtain ⟨ε, hε_pos, hP_int⟩ := hε_exists
  -- Around each p ∈ P, construct an open ball U p inside window a ε on which chord γ is a local diffeomorphism
  set wint : Set Plane := {q | a + ε < q.1 ∧ q.2 < a + 1 - ε ∧ q.1 + ε < q.2}
  have hwint_open : IsOpen wint := by
    have h1 : IsOpen {q : Plane | a + ε < q.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {q : Plane | q.2 < a + 1 - ε} := isOpen_lt continuous_snd continuous_const
    have h3 : IsOpen {q : Plane | q.1 + ε < q.2} :=
      isOpen_lt (continuous_fst.add continuous_const) continuous_snd
    exact h1.inter (h2.inter h3)
  have hwint_sub : wint ⊆ window a ε := fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  have hloc : ∀ p ∈ P, ∃ (δ : ℝ) (rp : ℝ),
      0 < δ ∧ 0 < rp ∧
      Metric.ball p δ ⊆ wint ∧
      (∀ q ∈ P, q ≠ p → δ < dist p q / 2) ∧
      InjOn (chord γ) (Metric.ball p δ) ∧
      disk rp ⊆ chord γ '' Metric.ball p δ := by
    intro p hp
    have hne : (p.1 : ParameterCircle) ≠ (p.2 : ParameterCircle) := by
      intro heq
      have h12 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) (p := 1)
        ⟨hp.1.le, by linarith [hp.2.1, hp.2.2.1]⟩
        ⟨by linarith [hp.1, hp.2.1], hp.2.2.1⟩).mp heq
      linarith [hp.2.1]
    have hcross : cross (deriv (lift γ) p.1) (deriv (lift γ) p.2) ≠ 0 :=
      htrans p.1 p.2 hne hp.2.2.2
    have hfderiv : HasStrictFDerivAt (chord γ)
        (OMA.P_mo_98575.chordEquiv (deriv (lift γ) p.1) (deriv (lift γ) p.2) hcross : Plane →L[ℝ] Plane) p := by
      rw [OMA.P_mo_98575.chordEquiv_coe]
      exact OMA.P_mo_98575.hasStrictFDerivAt_chord hC1 p
    set e := hfderiv.toOpenPartialHomeomorph (chord γ)
    have hp_src : p ∈ e.source := hfderiv.mem_toOpenPartialHomeomorph_source
    obtain ⟨δ1, hδ1_pos, hδ1_sub⟩ := Metric.isOpen_iff.mp (e.open_source.inter hwint_open) p
      ⟨hp_src, hP_int p hp⟩
    -- Separate from other points of P
    set Pother : Finset Plane := Pfin.erase p
    have hδ_sep : ∃ δ2 : ℝ, 0 < δ2 ∧ ∀ q ∈ P, q ≠ p → δ2 < dist p q / 2 := by
      by_cases ho : Pother.Nonempty
      · set D := Pother.inf' ho (fun q => dist p q)
        have hD_pos : 0 < D := by
          rw [Finset.lt_inf'_iff]
          intro q hq
          exact dist_pos.mpr (Ne.symm (Finset.ne_of_mem_erase hq))
        refine ⟨D / 4, by linarith, fun q hq hqp => ?_⟩
        have hle : D ≤ dist p q :=
          Finset.inf'_le (fun q => dist p q) (Finset.mem_erase.mpr ⟨hqp, (hPfin_mem q).mpr hq⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun q hq hqp => ?_⟩
        exfalso
        exact ho ⟨q, Finset.mem_erase.mpr ⟨hqp, (hPfin_mem q).mpr hq⟩⟩
    obtain ⟨δ2, hδ2_pos, hδ2_sep⟩ := hδ_sep
    set δ := min δ1 δ2
    have hδ_pos : 0 < δ := lt_min hδ1_pos hδ2_pos
    have hball_sub_src : Metric.ball p δ ⊆ e.source :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans (hδ1_sub.trans inter_subset_left)
    have hball_sub_wint : Metric.ball p δ ⊆ wint :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans (hδ1_sub.trans inter_subset_right)
    have hV_open : IsOpen (chord γ '' Metric.ball p δ) := by
      simpa [e] using e.isOpen_image_of_subset_source Metric.isOpen_ball hball_sub_src
    have h0_mem : (0 : Plane) ∈ chord γ '' Metric.ball p δ := by
      refine ⟨p, Metric.mem_ball_self hδ_pos, ?_⟩
      simp [chord, hp.2.2.2]
    obtain ⟨rp, hrp_pos, hrp_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0_mem
    refine ⟨δ, rp, hδ_pos, hrp_pos, hball_sub_wint, ?_, ?_, ?_⟩
    · intro q hq hqp
      exact lt_of_le_of_lt (min_le_right _ _) (hδ2_sep q hq hqp)
    · exact e.injOn.mono hball_sub_src
    · exact (OMA.P_mo_98575.disk_subset_ball hrp_pos.le).trans hrp_sub
  choose δ rp hδ_pos hrp_pos hball_wint hδ_sep hball_inj hdisk_sub using hloc
  -- Compact complement K = window a ε \ ⋃ p ∈ P, ball p (δ p)
  set U : Plane → Set Plane := fun p => if hp : p ∈ P then Metric.ball p (δ p hp) else ∅
  have hU_open : ∀ p, IsOpen (U p) := by
    intro p
    by_cases hp : p ∈ P
    · simp only [U, dif_pos hp]; exact Metric.isOpen_ball
    · simp only [U, dif_neg hp]; exact isOpen_empty
  set K : Set Plane := window a ε \ ⋃ p ∈ Pfin, U p
  have hK_compact : IsCompact K := by
    refine (OMA.P_mo_98575.window_isCompact_pos hε_pos).diff ?_
    exact isOpen_biUnion fun p _ => hU_open p
  have hK_nonzero : ∀ q ∈ K, 0 < (chord γ q).1 ^ 2 + (chord γ q).2 ^ 2 := by
    intro q hq
    have hq_win : q ∈ window a ε := hq.1
    have hq_notU : q ∉ ⋃ p ∈ Pfin, U p := hq.2
    have hchord_ne : chord γ q ≠ 0 := by
      intro h0
      have hqP : q ∈ P := by
        refine ⟨by linarith [hq_win.1], by linarith [hq_win.2.2], by linarith [hq_win.2.1], ?_⟩
        exact sub_eq_zero.mp h0
      apply hq_notU
      refine mem_iUnion₂.mpr ⟨q, (hPfin_mem q).mpr hqP, ?_⟩
      simp only [U, dif_pos hqP]
      exact Metric.mem_ball_self (hδ_pos q hqP)
    by_contra hle
    push_neg at hle
    have h1 : (chord γ q).1 = 0 := by nlinarith [sq_nonneg (chord γ q).1, sq_nonneg (chord γ q).2]
    have h2 : (chord γ q).2 = 0 := by nlinarith [sq_nonneg (chord γ q).1, sq_nonneg (chord γ q).2]
    exact hchord_ne (Prod.ext h1 h2)
  have hRK_exists : ∃ RK : ℝ, 0 < RK ∧ ∀ q ∈ K, RK ^ 2 < (chord γ q).1 ^ 2 + (chord γ q).2 ^ 2 := by
    by_cases hKne : K.Nonempty
    · have hcont : Continuous (fun q : Plane => (chord γ q).1 ^ 2 + (chord γ q).2 ^ 2) := by
        have hch : Continuous (chord γ) :=
          (hC1.continuous.comp continuous_fst).sub (hC1.continuous.comp continuous_snd)
        exact ((continuous_fst.comp hch).pow 2).add ((continuous_snd.comp hch).pow 2)
      obtain ⟨q0, hq0K, hmin⟩ := hK_compact.exists_isMinOn hKne hcont.continuousOn
      have hm_pos : 0 < (chord γ q0).1 ^ 2 + (chord γ q0).2 ^ 2 := hK_nonzero q0 hq0K
      refine ⟨Real.sqrt ((chord γ q0).1 ^ 2 + (chord γ q0).2 ^ 2) / 2,
        half_pos (Real.sqrt_pos.mpr hm_pos), fun q hq => ?_⟩
      have hsq : (Real.sqrt ((chord γ q0).1 ^ 2 + (chord γ q0).2 ^ 2) / 2) ^ 2 =
          ((chord γ q0).1 ^ 2 + (chord γ q0).2 ^ 2) / 4 := by
        rw [div_pow, Real.sq_sqrt hm_pos.le]
        norm_num
      have hle : (chord γ q0).1 ^ 2 + (chord γ q0).2 ^ 2 ≤ (chord γ q).1 ^ 2 + (chord γ q).2 ^ 2 :=
        hmin hq
      linarith
    · refine ⟨1, zero_lt_one, fun q hq => ?_⟩
      exfalso
      exact hKne ⟨q, hq⟩
  obtain ⟨RK, hRK_pos, hRK_lt⟩ := hRK_exists
  -- Combine RK with min of rp over p ∈ P
  have hR_exists : ∃ R : ℝ, 0 < R ∧ R ≤ RK ∧ ∀ (p : Plane) (hp : p ∈ P), R ≤ rp p hp := by
    by_cases hne : Pfin.Nonempty
    · set R1 : ℝ := Pfin.inf' hne (fun p => if hp : p ∈ P then rp p hp else 1)
      have hR1_pos : 0 < R1 := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hp' := (hPfin_mem p).mp hp
        simp only [dif_pos hp']
        exact hrp_pos p hp'
      refine ⟨min RK R1, lt_min hRK_pos hR1_pos, min_le_left _ _, fun p hp => ?_⟩
      have hle : R1 ≤ (if hp' : p ∈ P then rp p hp' else 1) :=
        Finset.inf'_le (fun p => if hp' : p ∈ P then rp p hp' else 1) ((hPfin_mem p).mpr hp)
      simp only [dif_pos hp] at hle
      exact le_trans (min_le_right _ _) hle
    · refine ⟨RK, hRK_pos, le_rfl, fun p hp => ?_⟩
      exfalso
      exact hne ⟨p, (hPfin_mem p).mpr hp⟩
  obtain ⟨R, hR_pos, hR_le_RK, hR_le_rp⟩ := hR_exists
  refine ⟨a, ε, R, hε_pos, hR_pos, ?_⟩
  intro r hr_pos hr_le_R
  -- Decompose window a ε ∩ chord γ ⁻¹' disk r as disjoint union over p ∈ Pfin
  set W : Plane → Set Plane := fun p => U p ∩ chord γ ⁻¹' disk r
  have hdecomp : window a ε ∩ chord γ ⁻¹' disk r = ⋃ p ∈ Pfin, W p := by
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop, W]
    constructor
    · rintro ⟨hq_win, hq_disk⟩
      by_contra hnot
      have hqK : q ∈ K := by
        refine ⟨hq_win, ?_⟩
        simp only [mem_iUnion, exists_prop, not_exists, not_and]
        intro p hp hqU
        exact hnot ⟨p, hp, hqU, hq_disk⟩
      have hgt := hRK_lt q hqK
      have hr2 : r ^ 2 ≤ RK ^ 2 := by nlinarith [hR_le_RK, hr_le_R]
      change (chord γ q).1 ^ 2 + (chord γ q).2 ^ 2 < r ^ 2 at hq_disk
      linarith
    · rintro ⟨p, hp, hqU, hq_disk⟩
      have hp' := (hPfin_mem p).mp hp
      simp only [U, dif_pos hp'] at hqU
      exact ⟨hwint_sub (hball_wint p hp' hqU), hq_disk⟩
  have hW_disj : Set.PairwiseDisjoint (Pfin : Set Plane) W := by
    intro p1 hp1 p2 hp2 hne
    have hp1' := (hPfin_mem p1).mp hp1
    have hp2' := (hPfin_mem p2).mp hp2
    rw [Function.onFun, Set.disjoint_left]
    intro q hq1 hq2
    have hq1' : q ∈ Metric.ball p1 (δ p1 hp1') := by simpa [W, U, dif_pos hp1'] using hq1.1
    have hq2' : q ∈ Metric.ball p2 (δ p2 hp2') := by simpa [W, U, dif_pos hp2'] using hq2.1
    have hd1 : dist q p1 < dist p1 p2 / 2 :=
      lt_trans (Metric.mem_ball.mp hq1') (hδ_sep p1 hp1' p2 hp2' hne.symm)
    have hd2 : dist q p2 < dist p2 p1 / 2 :=
      lt_trans (Metric.mem_ball.mp hq2') (hδ_sep p2 hp2' p1 hp1' hne)
    have htri := dist_triangle p1 q p2
    rw [dist_comm p1 q] at htri
    rw [dist_comm p2 p1] at hd2
    linarith
  have hW_meas : ∀ p ∈ Pfin, MeasurableSet (W p) := by
    intro p _
    have hch : Continuous (chord γ) :=
      (hC1.continuous.comp continuous_fst).sub (hC1.continuous.comp continuous_snd)
    exact ((hU_open p).inter ((OMA.P_mo_98575.disk_isOpen r).preimage hch)).measurableSet
  -- Evaluate the integral on each piece W p using change of variables
  have hpiece : ∀ p ∈ Pfin,
      (∫⁻ q in W p, ENNReal.ofReal |cross (deriv (lift γ) q.1) (deriv (lift γ) q.2)|) =
        volume (disk r) := by
    intro p hp
    have hp' := (hPfin_mem p).mp hp
    have himg : chord γ '' W p = disk r := by
      ext y
      constructor
      · rintro ⟨q, ⟨_, hq_disk⟩, rfl⟩
        exact hq_disk
      · intro hy
        have hy_rp : y ∈ disk (rp p hp') := by
          have hr_le : r ≤ rp p hp' := le_trans hr_le_R (hR_le_rp p hp')
          change y.1 ^ 2 + y.2 ^ 2 < rp p hp' ^ 2
          change y.1 ^ 2 + y.2 ^ 2 < r ^ 2 at hy
          nlinarith
        obtain ⟨q, hq_ball, hqy⟩ := hdisk_sub p hp' hy_rp
        refine ⟨q, ⟨?_, ?_⟩, hqy⟩
        · simp only [U, dif_pos hp']; exact hq_ball
        · simp only [mem_preimage, hqy]; exact hy
    have hinj : InjOn (chord γ) (W p) := by
      refine (hball_inj p hp').mono ?_
      intro q hq
      simpa [W, U, dif_pos hp'] using hq.1
    have hfderiv : ∀ q ∈ W p,
        HasFDerivWithinAt (chord γ)
          (OMA.P_mo_98575.chordLinear (deriv (lift γ) q.1) (deriv (lift γ) q.2)) (W p) q :=
      fun q _ => (OMA.P_mo_98575.hasStrictFDerivAt_chord hC1 q).hasFDerivAt.hasFDerivWithinAt
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure Plane)) (hW_meas p hp) hfderiv hinj (fun _ => (1 : ℝ≥0∞))
    rw [himg, setLIntegral_one] at hcov
    rw [hcov]
    refine setLIntegral_congr_fun (hW_meas p hp) (fun q _ => ?_)
    rw [mul_one, OMA.P_mo_98575.chordLinear_det, abs_neg]
  rw [hdecomp, lintegral_biUnion_finset hW_disj hW_meas]
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Pfin.card : ℝ≥0∞) = ((doublePoints γ).ncard : ℝ≥0∞) := by
    rw [← hP_ncard, Set.ncard_eq_toFinset_card P hP_fin]
  rw [hcard]
  exact ENNReal.mul_div_cancel_right (OMA.P_mo_98575.disk_volume_ne_zero hr_pos)
    (OMA.P_mo_98575.disk_volume_ne_top hr_pos)
