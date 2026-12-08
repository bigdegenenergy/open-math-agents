import OMAStatements.S_mo_105046

open OMA.S_mo_105046

namespace OMA.P_mo_105046

open Topology Filter Set Complex Polynomial

/-! ### Section 1: Möbius transformations on `OnePoint ℂ` -/

noncomputable def invOnePointFun : OnePoint ℂ → OnePoint ℂ
  | OnePoint.infty => (0 : ℂ)
  | (z : ℂ) => if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)

lemma invOnePointFun_involutive : Function.Involutive invOnePointFun := by
  intro x
  cases x with
  | infty => simp [invOnePointFun]
  | coe z =>
    by_cases hz : z = 0
    · simp [invOnePointFun, hz]
    · simp [invOnePointFun, hz, inv_ne_zero hz]

lemma coclosedCompact_eq_cocompact_C : coclosedCompact ℂ = cocompact ℂ := by
  refine le_antisymm ?_ Filter.cocompact_le_coclosedCompact
  rw [Filter.hasBasis_coclosedCompact.le_basis_iff Filter.hasBasis_cocompact]
  intro K hK
  exact ⟨K, ⟨hK.isClosed, hK⟩, Subset.rfl⟩

lemma tendsto_inv_cocompact_atZero :
    Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] (0 : ℂ)) (cocompact ℂ) := by
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set r : ℝ := max R 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hmem : Metric.ball (0 : ℂ) r⁻¹ \ {0} ∈ 𝓝[≠] (0 : ℂ) := by
    rw [nhdsWithin]
    exact Filter.inter_mem_inf (Metric.ball_mem_nhds 0 (inv_pos.mpr hr)) (Filter.mem_principal_self _)
  filter_upwards [hmem] with z hz hmemK
  have h1 : ‖z⁻¹‖ ≤ R := by
    have := hR hmemK
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have h2 : ‖z‖ < r⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  rw [norm_inv] at h1
  have hmul1 : r * ‖z‖ < 1 := by
    have := mul_lt_mul_of_pos_left h2 hr
    rwa [mul_inv_cancel₀ hr.ne'] at this
  have hmul2 : ‖z‖ * ‖z‖⁻¹ = 1 := mul_inv_cancel₀ hz0.ne'
  nlinarith [le_max_left R 1]

lemma continuous_invOnePointFun : Continuous invOnePointFun := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | infty =>
    change Tendsto invOnePointFun (𝓝 OnePoint.infty) (𝓝 ((0 : ℂ) : OnePoint ℂ))
    rw [OnePoint.tendsto_nhds_infty']
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (coclosedCompact ℂ) (𝓝 (0 : ℂ)) := by
      rw [coclosedCompact_eq_cocompact_C, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have hcomp : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (coclosedCompact ℂ)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.tendsto 0).comp hinv
    refine hcomp.congr' ?_
    have h0 : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ coclosedCompact ℂ :=
      isCompact_singleton.compl_mem_coclosedCompact_of_isClosed isClosed_singleton
    filter_upwards [h0] with z hz
    simp [invOnePointFun, Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    simp [hz]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, show invOnePointFun ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty by
        simp [invOnePointFun]]
      rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq, Filter.tendsto_map'_iff]
      have h1 : Tendsto (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] (0 : ℂ))
          (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
        rw [OnePoint.nhds_infty_eq]
        refine Tendsto.mono_right ?_ le_sup_left
        rw [coclosedCompact_eq_cocompact_C]
        exact Filter.tendsto_map.comp tendsto_inv_cocompact_atZero
      have h2 : Tendsto (invOnePointFun ∘ ((↑) : ℂ → OnePoint ℂ)) (𝓝[≠] (0 : ℂ))
          (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w ≠ 0 := hw
        simp [invOnePointFun, hw']
      rw [tendsto_nhds] at h2 ⊢
      intro s hs hinf
      have hmem := h2 s hs hinf
      rw [mem_nhdsWithin] at hmem
      obtain ⟨u, huo, h0u, husub⟩ := hmem
      refine Filter.mem_of_superset (huo.mem_nhds h0u) fun w hw => ?_
      by_cases hw0 : w = 0
      · subst hw0; simpa [invOnePointFun] using hinf
      · exact husub ⟨hw, hw0⟩
    · have hopen : IsOpen ({w : ℂ | w ≠ 0}) := isClosed_singleton.isOpen_compl
      have hcont : ContinuousOn (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) {w : ℂ | w ≠ 0} :=
        OnePoint.continuous_coe.comp_continuousOn continuousOn_inv₀
      have hcontAt : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
        hcont.continuousAt (hopen.mem_nhds hz)
      rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq, Filter.tendsto_map'_iff]
      have heq : (invOnePointFun ∘ ((↑) : ℂ → OnePoint ℂ)) =ᶠ[𝓝 z]
          (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        simp [invOnePointFun, hw]
      simpa [invOnePointFun, hz] using hcontAt.tendsto.congr' heq.symm

noncomputable def invOnePoint : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := invOnePointFun
  invFun := invOnePointFun
  left_inv := invOnePointFun_involutive
  right_inv := invOnePointFun_involutive
  continuous_toFun := continuous_invOnePointFun
  continuous_invFun := continuous_invOnePointFun

noncomputable def shiftOnePointFun (a : ℂ) : OnePoint ℂ → OnePoint ℂ
  | OnePoint.infty => OnePoint.infty
  | (z : ℂ) => ((z - a : ℂ) : OnePoint ℂ)

lemma continuous_shiftOnePointFun (a : ℂ) : Continuous (shiftOnePointFun a) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | infty =>
    change Tendsto (shiftOnePointFun a) (𝓝 OnePoint.infty) (𝓝 OnePoint.infty)
    rw [OnePoint.tendsto_nhds_infty']
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    rw [OnePoint.nhds_infty_eq]
    refine Tendsto.mono_right ?_ le_sup_left
    change Tendsto (((↑) : ℂ → OnePoint ℂ) ∘ fun z : ℂ => z - a) (coclosedCompact ℂ)
      (Filter.map ((↑) : ℂ → OnePoint ℂ) (coclosedCompact ℂ))
    refine Filter.tendsto_map.comp ?_
    rw [Filter.hasBasis_coclosedCompact.tendsto_right_iff]
    intro K ⟨_, hK⟩
    have hK' : IsCompact ((fun z => z + a) '' K) := hK.image (continuous_id.add continuous_const)
    have hcl : IsClosed ((fun z => z + a) '' K) := hK'.isClosed
    have hmem : (((fun z => z + a) '' K)ᶜ : Set ℂ) ∈ coclosedCompact ℂ :=
      hK'.compl_mem_coclosedCompact_of_isClosed hcl
    filter_upwards [hmem] with z hz hza
    exact hz ⟨z - a, hza, sub_add_cancel z a⟩
  | coe z =>
    rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq, Filter.tendsto_map'_iff]
    exact (OnePoint.continuous_coe.comp (continuous_id.sub continuous_const)).continuousAt

noncomputable def shiftOnePoint (a : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := shiftOnePointFun a
  invFun := shiftOnePointFun (-a)
  left_inv x := by cases x <;> simp [shiftOnePointFun]
  right_inv x := by cases x <;> simp [shiftOnePointFun]
  continuous_toFun := continuous_shiftOnePointFun a
  continuous_invFun := continuous_shiftOnePointFun (-a)

noncomputable def mobiusPole (a : ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (shiftOnePoint a).trans invOnePoint

/-! ### Section 2: Rational maps on `OnePoint ℂ` -/

lemma ratFunc_eval_eq (r : RatFunc ℂ) (z : ℂ) :
    r.eval (RingHom.id ℂ) z = r.num.eval z / r.denom.eval z := by
  simp [RatFunc.eval, Polynomial.eval₂_id]

lemma isRationalMap_of_cofinite {g : OnePoint ℂ → OnePoint ℂ} (hg : Continuous g)
    (r : RatFunc ℂ)
    (h : ∀ᶠ z : ℂ in Filter.cofinite,
      g (z : OnePoint ℂ) = ((r.eval (RingHom.id ℂ) z : ℂ) : OnePoint ℂ)) :
    IsRationalMap g := by
  refine ⟨hg, r, fun z hz => ?_⟩
  have hcont1 : ContinuousAt (fun w : ℂ => g (w : OnePoint ℂ)) z :=
    (hg.comp OnePoint.continuous_coe).continuousAt
  have hcont2 : ContinuousAt (fun w : ℂ => ((r.eval (RingHom.id ℂ) w : ℂ) : OnePoint ℂ)) z := by
    have hrat : ContinuousAt (fun w : ℂ => r.num.eval w / r.denom.eval w) z :=
      r.num.continuous.continuousAt.div r.denom.continuous.continuousAt hz
    simpa only [ratFunc_eval_eq, Function.comp_def] using
      (OnePoint.continuous_coe.continuousAt.comp hrat)
  have hnhds : ∀ᶠ w : ℂ in 𝓝[≠] z,
      g (w : OnePoint ℂ) = ((r.eval (RingHom.id ℂ) w : ℂ) : OnePoint ℂ) := by
    rw [Filter.eventually_cofinite] at h
    have hopen : IsOpen ({w : ℂ | g (w : OnePoint ℂ) ≠
        ((r.eval (RingHom.id ℂ) w : ℂ) : OnePoint ℂ)} \ {z})ᶜ :=
      h.diff.isClosed.isOpen_compl
    have hzmem : z ∈ ({w : ℂ | g (w : OnePoint ℂ) ≠
        ((r.eval (RingHom.id ℂ) w : ℂ) : OnePoint ℂ)} \ {z})ᶜ := by
      simp
    have hmem : ({w : ℂ | g (w : OnePoint ℂ) ≠
        ((r.eval (RingHom.id ℂ) w : ℂ) : OnePoint ℂ)} \ {z})ᶜ ∩ {z}ᶜ ∈ 𝓝[≠] z :=
      Filter.inter_mem_inf (hopen.mem_nhds hzmem) (Filter.mem_principal_self _)
    filter_upwards [hmem] with w hw
    by_contra hne
    exact hw.1 ⟨hne, hw.2⟩
  have h1 : Tendsto (fun w : ℂ => g (w : OnePoint ℂ)) (𝓝[≠] z) (𝓝 (g (z : OnePoint ℂ))) :=
    hcont1.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ => g (w : OnePoint ℂ)) (𝓝[≠] z)
      (𝓝 ((r.eval (RingHom.id ℂ) z : ℂ) : OnePoint ℂ)) :=
    (hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' (hnhds.mono fun _ hw => hw.symm)
  exact tendsto_nhds_unique h1 h2

lemma rationalMap_pole_iff {f : OnePoint ℂ → OnePoint ℂ} (hc : Continuous f)
    {r : RatFunc ℂ}
    (hr : ∀ z : ℂ, r.denom.eval z ≠ 0 →
      f (z : OnePoint ℂ) = ((r.eval (RingHom.id ℂ) z : ℂ) : OnePoint ℂ))
    (z : ℂ) :
    f (z : OnePoint ℂ) = OnePoint.infty ↔ r.denom.eval z = 0 := by
  constructor
  · intro hinf
    by_contra hne
    rw [hr z hne] at hinf
    exact OnePoint.coe_ne_infty _ hinf
  · intro hzero
    have hcop : IsCoprime r.num r.denom := RatFunc.isCoprime_num_denom r
    have hnum_ne : r.num.eval z ≠ 0 := by
      intro hnum0
      obtain ⟨a, b, hab⟩ := hcop
      have h1 := congr_arg (Polynomial.eval z) hab
      simp [hnum0, hzero] at h1
    have hdenom_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    have hfin : {w : ℂ | r.denom.eval w = 0}.Finite := by
      have : {w : ℂ | r.denom.eval w = 0} ⊆ (r.denom.roots.toFinset : Set ℂ) := by
        intro w hw
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdenom_ne).mpr hw)
      exact (Finset.finite_toSet _).subset this
    have hev : ∀ᶠ w : ℂ in 𝓝[≠] z, r.denom.eval w ≠ 0 := by
      have hopen : IsOpen ({w : ℂ | r.denom.eval w = 0} \ {z})ᶜ :=
        hfin.diff.isClosed.isOpen_compl
      have hmem : ({w : ℂ | r.denom.eval w = 0} \ {z})ᶜ ∩ {z}ᶜ ∈ 𝓝[≠] z :=
        Filter.inter_mem_inf (hopen.mem_nhds (by simp)) (Filter.mem_principal_self _)
      filter_upwards [hmem] with w hw h0
      exact hw.1 ⟨h0, hw.2⟩
    have htend0 : Tendsto (fun w : ℂ => r.denom.eval w / r.num.eval w) (𝓝[≠] z) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h := (r.denom.continuous.continuousAt.div r.num.continuous.continuousAt hnum_ne).tendsto
        simp only [Pi.div_apply, hzero, zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · have hnum_ev : ∀ᶠ w : ℂ in 𝓝[≠] z, r.num.eval w ≠ 0 :=
          (r.num.continuous.continuousAt.eventually_ne hnum_ne).filter_mono nhdsWithin_le_nhds
        filter_upwards [hev, hnum_ev] with w hw1 hw2
        exact div_ne_zero hw1 hw2
    have hinv_inf : Tendsto (fun w : ℂ => ((r.num.eval w / r.denom.eval w : ℂ) : OnePoint ℂ))
        (𝓝[≠] z) (𝓝 OnePoint.infty) := by
      have h1 := tendsto_inv_cocompact_atZero.comp htend0
      have h2 : Tendsto (fun w : ℂ => ((w : ℂ) : OnePoint ℂ)) (cocompact ℂ) (𝓝 OnePoint.infty) := by
        rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact_C]
        exact Tendsto.mono_right Filter.tendsto_map le_sup_left
      refine (h2.comp h1).congr' ?_
      filter_upwards [hev] with w _
      simp [inv_div]
    have hf_inf : Tendsto (fun w : ℂ => f (w : OnePoint ℂ)) (𝓝[≠] z) (𝓝 OnePoint.infty) := by
      refine hinv_inf.congr' ?_
      filter_upwards [hev] with w hw
      rw [hr w hw, ratFunc_eval_eq]
    have hf_z : Tendsto (fun w : ℂ => f (w : OnePoint ℂ)) (𝓝[≠] z) (𝓝 (f (z : OnePoint ℂ))) :=
      (hc.comp OnePoint.continuous_coe).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hf_z hf_inf

lemma rationalMap_poles_finite {f : OnePoint ℂ → OnePoint ℂ} (hf : IsRationalMap f) :
    {x : OnePoint ℂ | f x = OnePoint.infty}.Finite := by
  obtain ⟨hc, r, hr⟩ := hf
  have hdenom_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hsub : {x : OnePoint ℂ | f x = OnePoint.infty} ⊆
      insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' (r.denom.roots.toFinset : Set ℂ)) := by
    intro x hx
    cases x with
    | infty => exact Set.mem_insert _ _
    | coe z =>
      right
      refine ⟨z, ?_, rfl⟩
      have h0 := (rationalMap_pole_iff hc hr z).mp hx
      simp [Polynomial.mem_roots hdenom_ne, h0]
  exact ((Finset.finite_toSet _).image _).insert OnePoint.infty |>.subset hsub

lemma rationalMap_not_const_of_ne {f : OnePoint ℂ → OnePoint ℂ} (hc : Continuous f)
    {r : RatFunc ℂ}
    (hr : ∀ z : ℂ, r.denom.eval z ≠ 0 →
      f (z : OnePoint ℂ) = ((r.eval (RingHom.id ℂ) z : ℂ) : OnePoint ℂ))
    (hnc : ∀ c : OnePoint ℂ, ∃ x, f x ≠ c) (c : ℂ) :
    r.num ≠ Polynomial.C c * r.denom := by
  intro heq
  obtain ⟨x, hx⟩ := hnc (c : OnePoint ℂ)
  have hdenom_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hfin : {z : ℂ | r.denom.eval z = 0}.Finite := by
    refine (Finset.finite_toSet r.denom.roots.toFinset).subset fun z hz => ?_
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdenom_ne).mpr hz)
  have hdense : Dense ({x : OnePoint ℂ | ∃ z : ℂ, x = (z : OnePoint ℂ) ∧ r.denom.eval z ≠ 0}) := by
    rw [dense_iff_closure_eq]
    have hsub : ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | r.denom.eval z ≠ 0} ⊆
        {x : OnePoint ℂ | ∃ z : ℂ, x = (z : OnePoint ℂ) ∧ r.denom.eval z ≠ 0} := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨z, rfl, hz⟩
    have hdense_C : Dense {z : ℂ | r.denom.eval z ≠ 0} := by
      rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨z₀, hz₀⟩ := hUne
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hUsub : U ⊆ {z : ℂ | r.denom.eval z = 0} := by
        intro z hz
        by_contra hne
        exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hz, hne⟩
      have hUinf : U.Infinite := by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
        exact ((Set.Ioo_infinite (show (0 : ℝ) < ε from hε)).image (f := fun t : ℝ => z₀ + (t : ℂ))
          (fun a _ b _ h => by simpa using congr_arg Complex.re h)).mono
          (by
            rintro _ ⟨t, ht, rfl⟩
            exact hball (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
                Real.norm_of_nonneg ht.1.le]
              exact ht.2))
      exact hUinf (hfin.subset hUsub)
    have h1 : closure (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | r.denom.eval z ≠ 0}) = Set.univ := by
      have hcl : ((↑) : ℂ → OnePoint ℂ) '' closure {z : ℂ | r.denom.eval z ≠ 0} ⊆
          closure (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | r.denom.eval z ≠ 0}) :=
        image_closure_subset_closure_image OnePoint.continuous_coe
      rw [hdense_C.closure_eq, Set.image_univ] at hcl
      have hcl2 := closure_mono hcl
      rw [closure_closure, OnePoint.denseRange_coe.closure_eq] at hcl2
      exact Set.eq_univ_of_univ_subset hcl2
    exact Set.eq_univ_of_univ_subset (h1 ▸ closure_mono hsub)
  have hEq : f = fun _ => (c : OnePoint ℂ) := by
    refine Continuous.ext_on hdense hc continuous_const ?_
    rintro _ ⟨z, rfl, hz⟩
    rw [hr z hz, ratFunc_eval_eq, heq]
    simp [mul_div_cancel_right₀ _ hz]
  exact hx (congr_fun hEq x)

lemma rationalMap_exists_pole {f : OnePoint ℂ → OnePoint ℂ} (hf : IsRationalMap f)
    (hnc : ∀ c : OnePoint ℂ, ∃ x, f x ≠ c) :
    ∃ p : OnePoint ℂ, f p = OnePoint.infty := by
  obtain ⟨hc, r, hr⟩ := hf
  by_cases hdegQ : 0 < r.denom.natDegree
  · have hdeg : r.denom.degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root r.denom hdeg
    exact ⟨(z : OnePoint ℂ), (rationalMap_pole_iff hc hr z).mpr hz⟩
  · have hdegQ0 : r.denom.natDegree = 0 := Nat.eq_zero_of_not_pos hdegQ
    have hQeq : r.denom = Polynomial.C (r.denom.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdegQ0
    have hq0 : r.denom.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hQeq
      exact RatFunc.denom_ne_zero r hQeq
    have hdegP : 0 < r.num.natDegree := by
      by_contra hle
      have hP0 : r.num.natDegree = 0 := Nat.eq_zero_of_not_pos hle
      have hPeq : r.num = Polynomial.C (r.num.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hP0
      apply rationalMap_not_const_of_ne hc hr hnc (r.num.coeff 0 / r.denom.coeff 0)
      conv_lhs => rw [hPeq]
      conv_rhs => rw [hQeq]
      rw [← map_mul]
      simp [Polynomial.coeff_C, div_mul_cancel₀ _ hq0]
    refine ⟨OnePoint.infty, ?_⟩
    have hPinf : Tendsto (fun z : ℂ => ‖r.num.eval z‖) (cocompact ℂ) atTop := by
      rw [← Metric.cobounded_eq_cocompact]
      have hPne : r.num ≠ 0 := by intro h0; rw [h0] at hdegP; simp at hdegP
      have hdegP' : 0 < r.num.degree := by
        rw [Polynomial.degree_eq_natDegree hPne]
        exact_mod_cast hdegP
      exact Polynomial.tendsto_norm_atTop r.num hdegP' tendsto_norm_cobounded_atTop
    have hdiv_inf : Tendsto (fun z : ℂ => r.num.eval z / r.denom.coeff 0) (cocompact ℂ)
        (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have hqnorm : 0 < ‖r.denom.coeff 0‖ := norm_pos_iff.mpr hq0
      have hPinf' : Tendsto (fun z : ℂ => ‖r.num.eval z‖) (Bornology.cobounded ℂ) atTop := by
        rw [Metric.cobounded_eq_cocompact]; exact hPinf
      simpa only [norm_div] using hPinf'.atTop_div_const hqnorm
    have hf_inf : Tendsto (fun z : ℂ => f (z : OnePoint ℂ)) (coclosedCompact ℂ)
        (𝓝 OnePoint.infty) := by
      have h1 : Tendsto (fun z : ℂ => ((r.num.eval z / r.denom.coeff 0 : ℂ) : OnePoint ℂ))
          (coclosedCompact ℂ) (𝓝 OnePoint.infty) := by
        rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact_C]
        exact Tendsto.mono_right (Filter.tendsto_map.comp hdiv_inf) le_sup_left
      refine h1.congr fun z => ?_
      rw [hr z (by rw [hQeq]; simpa using hq0), ratFunc_eval_eq, hQeq]
      simp
    have hf_cont : Tendsto (fun z : ℂ => f (z : OnePoint ℂ)) (coclosedCompact ℂ)
        (𝓝 (f OnePoint.infty)) :=
      (OnePoint.tendsto_nhds_infty'.mp (hc.continuousAt (x := OnePoint.infty)).tendsto).2
    exact tendsto_nhds_unique hf_cont hf_inf

lemma IsRationalMap.invOnePoint_comp {f : OnePoint ℂ → OnePoint ℂ} (hf : IsRationalMap f)
    (hnc : ∀ c : OnePoint ℂ, ∃ x, f x ≠ c) :
    IsRationalMap (invOnePoint ∘ f) := by
  obtain ⟨hc, r, hr⟩ := hf
  have hr_ne : r ≠ 0 := by
    intro h0
    apply rationalMap_not_const_of_ne hc hr hnc 0
    simp [h0]
  refine isRationalMap_of_cofinite (invOnePoint.continuous.comp hc) r⁻¹ ?_
  have hfin1 : {z : ℂ | r.denom.eval z = 0}.Finite :=
    (Finset.finite_toSet r.denom.roots.toFinset).subset fun z hz =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr hz)
  have hnum_ne : r.num ≠ 0 := by
    intro h0
    apply rationalMap_not_const_of_ne hc hr hnc 0
    simp [h0]
  have hfin2 : {z : ℂ | r.num.eval z = 0}.Finite :=
    (Finset.finite_toSet r.num.roots.toFinset).subset fun z hz =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnum_ne).mpr hz)
  have hfin3 : {z : ℂ | (r⁻¹).denom.eval z = 0}.Finite :=
    (Finset.finite_toSet (r⁻¹).denom.roots.toFinset).subset fun z hz =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r⁻¹)).mpr hz)
  rw [Filter.eventually_cofinite]
  refine (hfin1.union (hfin2.union hfin3)).subset ?_
  intro z hz
  by_contra hnot
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hnot
  obtain ⟨hQ, hP, hQ'⟩ := hnot
  have hfz : f (z : OnePoint ℂ) = ((r.eval (RingHom.id ℂ) z : ℂ) : OnePoint ℂ) := hr z hQ
  have hval_ne : r.eval (RingHom.id ℂ) z ≠ 0 := by
    rw [ratFunc_eval_eq]
    exact div_ne_zero hP hQ
  have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_ne
  have heval_mul : r.eval (RingHom.id ℂ) z * (r⁻¹).eval (RingHom.id ℂ) z = 1 := by
    rw [← RatFunc.eval_mul (f := RingHom.id ℂ) (a := z)
      (by simpa [Polynomial.eval₂_id] using hQ) (by simpa [Polynomial.eval₂_id] using hQ'),
      hmul, RatFunc.eval_one]
  have heval_inv : (r⁻¹).eval (RingHom.id ℂ) z = (r.eval (RingHom.id ℂ) z)⁻¹ :=
    eq_inv_of_mul_eq_one_right heval_mul
  apply hz
  change invOnePointFun (f (z : OnePoint ℂ)) = ((r⁻¹.eval (RingHom.id ℂ) z : ℂ) : OnePoint ℂ)
  rw [hfz]
  simp only [invOnePointFun, hval_ne, ↓reduceIte, heval_inv]

noncomputable def revPoly (d : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)

lemma revPoly_eval {d : ℕ} {p : Polynomial ℂ} (hd : p.natDegree ≤ d) {w : ℂ} (hw : w ≠ 0) :
    (revPoly d p).eval w = w ^ d * p.eval w⁻¹ := by
  rw [revPoly, Polynomial.eval_finset_sum]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [inv_pow, ← mul_assoc, mul_comm (w ^ d), mul_assoc]
  congr 1
  rw [← pow_sub_mul_pow w hid, mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hw), mul_one]

lemma IsRationalMap.comp_invOnePoint {f : OnePoint ℂ → OnePoint ℂ} (hf : IsRationalMap f) :
    IsRationalMap (f ∘ invOnePoint) := by
  obtain ⟨hc, r, hr⟩ := hf
  set d := max r.num.natDegree r.denom.natDegree
  set P' := revPoly d r.num
  set Q' := revPoly d r.denom
  have hQ'_ne : Q' ≠ 0 := by
    intro h0
    have hfin : {z : ℂ | r.denom.eval z = 0}.Finite :=
      (Finset.finite_toSet r.denom.roots.toFinset).subset fun z hz =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr hz)
    have hinf : ({z : ℂ | z ≠ 0 ∧ r.denom.eval z ≠ 0}).Nonempty := by
      have h1 : ({0} ∪ {z : ℂ | r.denom.eval z = 0}).Finite := (Set.finite_singleton 0).union hfin
      obtain ⟨z, hz⟩ := Set.Infinite.nonempty (Set.infinite_univ.diff h1)
      exact ⟨z, fun h => hz.2 (Or.inl h), fun h => hz.2 (Or.inr h)⟩
    obtain ⟨z, hz0, hzQ⟩ := hinf
    have h1 := congr_arg (Polynomial.eval z⁻¹) h0
    rw [Polynomial.eval_zero, revPoly_eval (le_max_right _ _) (inv_ne_zero hz0), inv_inv] at h1
    exact mul_ne_zero (pow_ne_zero d (inv_ne_zero hz0)) hzQ h1
  set r' : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) P' /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) Q'
  refine isRationalMap_of_cofinite (hc.comp invOnePoint.continuous) r' ?_
  have hfin1 : {w : ℂ | Q'.eval w = 0}.Finite :=
    (Finset.finite_toSet Q'.roots.toFinset).subset fun w hw =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ'_ne).mpr hw)
  have hfin2 : {w : ℂ | r'.denom.eval w = 0}.Finite :=
    (Finset.finite_toSet r'.denom.roots.toFinset).subset fun w hw =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r')).mpr hw)
  rw [Filter.eventually_cofinite]
  refine ((Set.finite_singleton 0).union (hfin1.union hfin2)).subset ?_
  intro w hw
  by_contra hnot
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, not_or] at hnot
  obtain ⟨hw0, hQ'w, hr'w⟩ := hnot
  have hQinv : r.denom.eval w⁻¹ ≠ 0 := by
    intro h0
    apply hQ'w
    rw [revPoly_eval (le_max_right _ _) hw0, h0, mul_zero]
  have hr'_eq : r'.eval (RingHom.id ℂ) w = P'.eval w / Q'.eval w := by
    have hmul : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q' * r' =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P' := by
      have hQ'_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q' ≠ 0 := fun h0 =>
        hQ'_ne (RatFunc.algebraMap_injective ℂ (by simpa using h0))
      exact mul_div_cancel₀ _ hQ'_alg
    have hev := congr_arg (RatFunc.eval (RingHom.id ℂ) w) hmul
    rw [RatFunc.eval_mul (f := RingHom.id ℂ) (a := w) (by simp)
      (by simpa [Polynomial.eval₂_id] using hr'w),
      RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at hev
    simp only [Polynomial.eval₂_id] at hev
    exact eq_div_of_mul_eq hQ'w (by simpa [mul_comm] using hev)
  apply hw
  change f (invOnePointFun (w : OnePoint ℂ)) = ((r'.eval (RingHom.id ℂ) w : ℂ) : OnePoint ℂ)
  simp only [invOnePointFun, hw0, ↓reduceIte]
  rw [hr w⁻¹ hQinv, ratFunc_eval_eq, hr'_eq,
    revPoly_eval (le_max_left _ _) hw0, revPoly_eval (le_max_right _ _) hw0,
    mul_div_mul_left _ _ (pow_ne_zero d hw0)]

lemma IsRationalMap.comp_shiftOnePoint {f : OnePoint ℂ → OnePoint ℂ} (hf : IsRationalMap f)
    (a : ℂ) : IsRationalMap (f ∘ shiftOnePoint a) := by
  obtain ⟨hc, r, hr⟩ := hf
  set s : Polynomial ℂ := Polynomial.X - Polynomial.C a
  set P' := r.num.comp s
  set Q' := r.denom.comp s
  have hQ'_ne : Q' ≠ 0 := by
    intro h0
    have hfin : {z : ℂ | r.denom.eval z = 0}.Finite :=
      (Finset.finite_toSet r.denom.roots.toFinset).subset fun z hz =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r)).mpr hz)
    obtain ⟨z, hz⟩ := Set.Infinite.nonempty (Set.infinite_univ.diff hfin)
    have h1 := congr_arg (Polynomial.eval (z + a)) h0
    simp [Q', s, Polynomial.eval_comp] at h1
    exact hz.2 h1
  set r' : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) P' /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) Q'
  refine isRationalMap_of_cofinite (hc.comp (shiftOnePoint a).continuous) r' ?_
  have hfin1 : {w : ℂ | Q'.eval w = 0}.Finite :=
    (Finset.finite_toSet Q'.roots.toFinset).subset fun w hw =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ'_ne).mpr hw)
  have hfin2 : {w : ℂ | r'.denom.eval w = 0}.Finite :=
    (Finset.finite_toSet r'.denom.roots.toFinset).subset fun w hw =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (RatFunc.denom_ne_zero r')).mpr hw)
  rw [Filter.eventually_cofinite]
  refine (hfin1.union hfin2).subset ?_
  intro w hw
  by_contra hnot
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hnot
  obtain ⟨hQ'w, hr'w⟩ := hnot
  have hQwa : r.denom.eval (w - a) ≠ 0 := by
    simpa [Q', s, Polynomial.eval_comp] using hQ'w
  have hr'_eq : r'.eval (RingHom.id ℂ) w = P'.eval w / Q'.eval w := by
    have hmul : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q' * r' =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P' := by
      have hQ'_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q' ≠ 0 := fun h0 =>
        hQ'_ne (RatFunc.algebraMap_injective ℂ (by simpa using h0))
      exact mul_div_cancel₀ _ hQ'_alg
    have hev := congr_arg (RatFunc.eval (RingHom.id ℂ) w) hmul
    rw [RatFunc.eval_mul (f := RingHom.id ℂ) (a := w) (by simp)
      (by simpa [Polynomial.eval₂_id] using hr'w),
      RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at hev
    simp only [Polynomial.eval₂_id] at hev
    exact eq_div_of_mul_eq hQ'w (by simpa [mul_comm] using hev)
  apply hw
  change f ((w - a : ℂ) : OnePoint ℂ) = ((r'.eval (RingHom.id ℂ) w : ℂ) : OnePoint ℂ)
  rw [hr (w - a) hQwa, ratFunc_eval_eq, hr'_eq]
  simp [P', Q', s, Polynomial.eval_comp]

lemma rationalMap_nhds_le_of_finite {f : OnePoint ℂ → OnePoint ℂ} (hf : IsRationalMap f)
    (hnc : ∀ c : OnePoint ℂ, ∃ x, f x ≠ c) (z w : ℂ)
    (hfw : f (z : OnePoint ℂ) = (w : OnePoint ℂ)) :
    𝓝 (f (z : OnePoint ℂ)) ≤ Filter.map f (𝓝 (z : OnePoint ℂ)) := by
  obtain ⟨hc, r, hr⟩ := hf
  have hQz : r.denom.eval z ≠ 0 := by
    intro h0
    have hinf := (rationalMap_pole_iff hc hr z).mpr h0
    rw [hfw] at hinf
    exact OnePoint.coe_ne_infty w hinf
  set g : ℂ → ℂ := fun u => r.num.eval u / r.denom.eval u
  have hg_an : AnalyticAt ℂ g z :=
    (r.num.differentiable.analyticAt z).div (r.denom.differentiable.analyticAt z) hQz
  have hnot_const : ¬ (∀ᶠ u in 𝓝 z, g u = g z) := by
    intro hev
    have hQopen : IsOpen {u : ℂ | r.denom.eval u ≠ 0} :=
      isClosed_singleton.isOpen_compl.preimage r.denom.continuous
    obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp (Filter.inter_mem hev (hQopen.mem_nhds hQz))
    have hpoly : r.num = Polynomial.C (g z) * r.denom := by
      set q := r.num - Polynomial.C (g z) * r.denom
      by_contra hne
      have hqne : q ≠ 0 := sub_ne_zero.mpr hne
      have hfin : {u : ℂ | q.eval u = 0}.Finite :=
        (Finset.finite_toSet q.roots.toFinset).subset fun u hu =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqne).mpr hu)
      have hUsub_q : U ⊆ {u : ℂ | q.eval u = 0} := by
        intro u hu
        have ⟨h1, h2⟩ := hUsub hu
        simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero]
        exact (div_eq_iff h2).mp h1
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen z hzU
      have hUinf : U.Infinite :=
        ((Set.Ioo_infinite hε).image (f := fun t : ℝ => z + (t : ℂ))
          (fun a _ b _ h => by simpa using congr_arg Complex.re h)).mono
          (by
            rintro _ ⟨t, ht, rfl⟩
            exact hball (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
                Real.norm_of_nonneg ht.1.le]
              exact ht.2))
      exact hUinf (hfin.subset hUsub_q)
    exact rationalMap_not_const_of_ne hc hr hnc (g z) hpoly
  have hle : 𝓝 (g z) ≤ Filter.map g (𝓝 z) :=
    hg_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hnot_const
  have hgz : (g z : OnePoint ℂ) = f (z : OnePoint ℂ) := by
    rw [hr z hQz, ratFunc_eval_eq]
  rw [← hgz, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq (g z),
    ← OnePoint.isOpenEmbedding_coe.map_nhds_eq z, Filter.map_map]
  have hle' : Filter.map ((↑) : ℂ → OnePoint ℂ) (𝓝 (g z)) ≤
      Filter.map (fun u : ℂ => ((g u : ℂ) : OnePoint ℂ)) (𝓝 z) := by
    simpa only [Filter.map_map, Function.comp_def] using Filter.map_mono hle
  refine hle'.trans (le_of_eq ?_)
  refine Filter.map_congr ?_
  have hQopen : IsOpen {u : ℂ | r.denom.eval u ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage r.denom.continuous
  filter_upwards [hQopen.mem_nhds hQz] with u hu
  simp only [Function.comp_apply, hr u hu, ratFunc_eval_eq, g]

lemma rationalMap_isOpenMap {f : OnePoint ℂ → OnePoint ℂ} (hf : IsRationalMap f)
    (hnc : ∀ c : OnePoint ℂ, ∃ x, f x ≠ c) : IsOpenMap f := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  cases x with
  | coe z =>
    cases hfx : f (z : OnePoint ℂ) with
    | coe w => exact hfx ▸ rationalMap_nhds_le_of_finite hf hnc z w hfx
    | infty =>
      have hf' : IsRationalMap (invOnePoint ∘ f) := IsRationalMap.invOnePoint_comp hf hnc
      have hnc' : ∀ c : OnePoint ℂ, ∃ y, (invOnePoint ∘ f) y ≠ c := fun c => by
        obtain ⟨y, hy⟩ := hnc (invOnePoint.symm c)
        exact ⟨y, fun h => hy (invOnePoint.symm_apply_eq.mpr h.symm).symm⟩
      have h0 : (invOnePoint ∘ f) (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
        rw [Function.comp_apply, hfx]; rfl
      have hle := rationalMap_nhds_le_of_finite hf' hnc' z 0 h0
      have h1 := Filter.map_mono (m := invOnePoint.symm) hle
      rw [Filter.map_map, Homeomorph.map_nhds_eq] at h1
      have hsimp : (⇑invOnePoint.symm ∘ (⇑invOnePoint ∘ f)) = f := by ext y; simp
      rw [hsimp, Function.comp_apply, Homeomorph.symm_apply_apply, hfx] at h1
      exact h1
  | infty =>
    have hf' : IsRationalMap (f ∘ invOnePoint) := IsRationalMap.comp_invOnePoint hf
    have hnc' : ∀ c : OnePoint ℂ, ∃ y, (f ∘ invOnePoint) y ≠ c := fun c => by
      obtain ⟨y, hy⟩ := hnc c
      exact ⟨invOnePoint.symm y, by simpa using hy⟩
    have h0 : invOnePoint ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
      change invOnePointFun ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty
      simp [invOnePointFun]
    have hle : 𝓝 ((f ∘ invOnePoint) ((0 : ℂ) : OnePoint ℂ)) ≤
        Filter.map (f ∘ invOnePoint) (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
      cases hfx : (f ∘ invOnePoint) ((0 : ℂ) : OnePoint ℂ) with
      | coe w => exact hfx ▸ rationalMap_nhds_le_of_finite hf' hnc' 0 w hfx
      | infty =>
        have hf'' : IsRationalMap (invOnePoint ∘ (f ∘ invOnePoint)) :=
          IsRationalMap.invOnePoint_comp hf' hnc'
        have hnc'' : ∀ c : OnePoint ℂ, ∃ y, (invOnePoint ∘ (f ∘ invOnePoint)) y ≠ c := fun c => by
          obtain ⟨y, hy⟩ := hnc' (invOnePoint.symm c)
          exact ⟨y, fun h => hy (invOnePoint.symm_apply_eq.mpr h.symm).symm⟩
        have h00 : (invOnePoint ∘ (f ∘ invOnePoint)) ((0 : ℂ) : OnePoint ℂ) =
            ((0 : ℂ) : OnePoint ℂ) := by
          rw [Function.comp_apply, hfx]; rfl
        have hle' := rationalMap_nhds_le_of_finite hf'' hnc'' 0 0 h00
        have h1 := Filter.map_mono (m := invOnePoint.symm) hle'
        rw [Filter.map_map, Homeomorph.map_nhds_eq] at h1
        have hsimp : (⇑invOnePoint.symm ∘ (⇑invOnePoint ∘ (f ∘ ⇑invOnePoint))) =
            f ∘ ⇑invOnePoint := by ext y; simp
        rw [hsimp, Function.comp_apply, Homeomorph.symm_apply_apply, hfx] at h1
        exact h1
    rw [Function.comp_apply, h0] at hle
    rw [← Filter.map_map, Homeomorph.map_nhds_eq, h0] at hle
    exact hle

/-! ### Section 3: Fatou and Julia set invariance -/

lemma juliaSet_empty_of_const {f : OnePoint ℂ → OnePoint ℂ} {c : OnePoint ℂ}
    (hf : ∀ x, f x = c) : juliaSet f = ∅ := by
  rw [juliaSet, Set.compl_empty_iff]
  ext z
  simp only [Set.mem_univ, iff_true, fatouSet, Set.mem_setOf_eq]
  refine ⟨Set.univ, Filter.univ_mem, fun x _ W hW => ?_⟩
  have hdiag : (x, x) ∈ interior W := by
    rw [mem_nhdsSet_iff_forall] at hW
    exact mem_interior_iff_mem_nhds.mpr (hW (x, x) rfl)
  have hmem : {y : OnePoint ℂ | (x, y) ∈ W} ∈ 𝓝 x := by
    have hcont : Continuous (fun y : OnePoint ℂ => (x, y)) :=
      continuous_const.prodMk continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hdiag)
  refine ⟨{y | (x, y) ∈ W}, hmem, fun n y hy => ?_⟩
  cases n with
  | zero => exact hy
  | succ k =>
    have h1 : f^[k + 1] x = c := by rw [Function.iterate_succ_apply', hf]
    have h2 : f^[k + 1] y = c := by rw [Function.iterate_succ_apply', hf]
    rw [h1, h2]
    exact subset_of_mem_nhdsSet hW rfl

lemma preimage_fatouSet_subset {f : OnePoint ℂ → OnePoint ℂ} (hc : Continuous f) :
    f ⁻¹' fatouSet f ⊆ fatouSet f := by
  intro z hz
  obtain ⟨N, hN, hNeq⟩ := hz
  refine ⟨f ⁻¹' N, hc.continuousAt.preimage_mem_nhds hN, fun x hx W hW => ?_⟩
  have hdiag : (x, x) ∈ interior W := by
    rw [mem_nhdsSet_iff_forall] at hW
    exact mem_interior_iff_mem_nhds.mpr (hW (x, x) rfl)
  have hV0 : {y : OnePoint ℂ | (x, y) ∈ W} ∈ 𝓝 x :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hdiag)
  obtain ⟨V1, hV1, hV1eq⟩ := hNeq (f x) hx W hW
  refine ⟨{y | (x, y) ∈ W} ∩ f ⁻¹' V1,
    Filter.inter_mem hV0 (hc.continuousAt.preimage_mem_nhds hV1), fun n y hy => ?_⟩
  cases n with
  | zero => exact hy.1
  | succ k =>
    simpa only [Function.iterate_succ_apply] using hV1eq k (f y) hy.2

lemma image_fatouSet_subset {f : OnePoint ℂ → OnePoint ℂ} (ho : IsOpenMap f) :
    f '' fatouSet f ⊆ fatouSet f := by
  rintro _ ⟨z, ⟨N, hN, hNeq⟩, rfl⟩
  obtain ⟨O, hOsub, hOopen, hzO⟩ := mem_nhds_iff.mp hN
  refine ⟨f '' O, (ho O hOopen).mem_nhds ⟨z, hzO, rfl⟩, ?_⟩
  rintro _ ⟨x, hxO, rfl⟩ W hW
  obtain ⟨V, hV, hVeq⟩ := hNeq x (hOsub hxO) W hW
  obtain ⟨V', hV'sub, hV'open, hxV'⟩ := mem_nhds_iff.mp hV
  refine ⟨f '' V', (ho V' hV'open).mem_nhds ⟨x, hxV', rfl⟩, ?_⟩
  rintro n _ ⟨y, hyV', rfl⟩
  simpa only [Function.iterate_succ_apply] using hVeq (n + 1) y (hV'sub hyV')

/-! ### Section 4: Clopen separation in compact `Uᶜ` -/

lemma exists_clopen_sep_poles {U P : Set (OnePoint ℂ)} (hUopen : IsOpen U)
    (hPfin : P.Finite) (hPU : Disjoint P U)
    {x : OnePoint ℂ} (hx : x ∈ Uᶜ)
    (hKP : Disjoint (connectedComponentIn Uᶜ x) P) :
    ∃ A : Set (OnePoint ℂ),
      IsCompact A ∧ A ⊆ Uᶜ ∧ connectedComponentIn Uᶜ x ⊆ A ∧
      IsOpen (U ∪ A) ∧ Disjoint (U ∪ A) P := by
  have hUc_closed : IsClosed Uᶜ := hUopen.isClosed_compl
  set Uc : Set (OnePoint ℂ) := Uᶜ
  haveI : CompactSpace Uc := isCompact_iff_compactSpace.mp hUc_closed.isCompact
  set x' : Uc := ⟨x, hx⟩
  have hPsub_fin : ((↑) ⁻¹' P : Set Uc).Finite := hPfin.preimage Subtype.val_injective.injOn
  have hsep : ∀ p : Uc, (p : OnePoint ℂ) ∈ P →
      ∃ C : Set Uc, IsClopen C ∧ x' ∈ C ∧ p ∉ C := by
    intro p hp
    have hp_not_mem : p ∉ connectedComponent x' := by
      intro hmem
      have hmem2 : (p : OnePoint ℂ) ∈ connectedComponentIn Uᶜ x := by
        rw [connectedComponentIn_eq_image hx]
        exact ⟨p, hmem, rfl⟩
      exact Set.disjoint_left.mp hKP hmem2 hp
    rw [connectedComponent_eq_iInter_isClopen x'] at hp_not_mem
    simp only [Set.mem_iInter, not_forall] at hp_not_mem
    obtain ⟨⟨C, hCclopen, hxC⟩, hpC⟩ := hp_not_mem
    exact ⟨C, hCclopen, hxC, hpC⟩
  choose C hCclopen hxC hpC using hsep
  classical
  set C' : Uc → Set Uc := fun p => if hp : (p : OnePoint ℂ) ∈ P then C p hp else Set.univ
  set A_sub : Set Uc := ⋂ p ∈ ((↑) ⁻¹' P : Set Uc), C' p
  have hA_clopen : IsClopen A_sub := by
    refine ⟨?_, ?_⟩
    · exact isClosed_biInter fun p hp => by
        dsimp only [C']; rw [dif_pos (show (p : OnePoint ℂ) ∈ P from hp)]; exact (hCclopen p hp).isClosed
    · exact hPsub_fin.isOpen_biInter fun p hp => by
        dsimp only [C']; rw [dif_pos (show (p : OnePoint ℂ) ∈ P from hp)]; exact (hCclopen p hp).isOpen
  set A : Set (OnePoint ℂ) := ((↑) : Uc → OnePoint ℂ) '' A_sub
  set B : Set (OnePoint ℂ) := ((↑) : Uc → OnePoint ℂ) '' A_subᶜ
  have hA_closed : IsClosed A :=
    hUc_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hA_clopen.isClosed
  have hB_closed : IsClosed B :=
    hUc_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hA_clopen.isOpen.isClosed_compl
  have hUA_eq : U ∪ A = Bᶜ := by
    ext y
    simp only [Set.mem_union, Set.mem_compl_iff, B, A, Set.mem_image]
    by_cases hy : y ∈ U
    · simp only [hy, true_or, true_iff, not_exists, not_and]
      rintro ⟨z, hz⟩ _ rfl
      exact hz hy
    · have hyc : y ∈ Uᶜ := hy
      simp only [hy, false_or]
      constructor
      · rintro ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
        exact hw (Subtype.ext hzw ▸ hz)
      · intro hnot
        refine ⟨⟨y, hyc⟩, ?_, rfl⟩
        by_contra hmem
        exact hnot ⟨⟨y, hyc⟩, hmem, rfl⟩
  refine ⟨A, hA_closed.isCompact, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩; exact z.2
  · rw [connectedComponentIn_eq_image hx]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    simp only [A_sub, Set.mem_iInter]
    intro p hp
    dsimp only [C']
    rw [dif_pos (show (p : OnePoint ℂ) ∈ P from hp)]
    exact (hCclopen p hp).connectedComponent_subset (hxC p hp) hz
  · rw [hUA_eq]
    exact hB_closed.isOpen_compl
  · rw [Set.disjoint_left]
    intro y hyUA hyP
    rcases hyUA with hyU | ⟨z, hzA, rfl⟩
    · exact Set.disjoint_right.mp hPU hyU hyP
    · simp only [A_sub, Set.mem_iInter] at hzA
      exact hpC z hyP (by simpa [C', hyP] using hzA z hyP)

/-! ### Section 5: Rectangular boundary integrals -/

noncomputable def rectIntegral (φ : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x : ℝ in x₁..x₂, φ (x + y₁ * I)) - (∫ x : ℝ in x₁..x₂, φ (x + y₂ * I)) +
    I * (∫ y : ℝ in y₁..y₂, φ (x₂ + y * I)) -
    I * (∫ y : ℝ in y₁..y₂, φ (x₁ + y * I))

lemma rectIntegral_inv_sub_eq_zero {c : ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hc : c ∉ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂) :
    rectIntegral (fun z => (z - c)⁻¹) x₁ x₂ y₁ y₂ = 0 := by
  have hdiff : DifferentiableOn ℂ (fun z => (z - c)⁻¹)
      (Set.uIcc (⟨x₁, y₁⟩ : ℂ).re (⟨x₂, y₂⟩ : ℂ).re ×ℂ
       Set.uIcc (⟨x₁, y₁⟩ : ℂ).im (⟨x₂, y₂⟩ : ℂ).im) := by
    intro z hz
    have hne : z - c ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      subst h0
      rw [Set.uIcc_of_le hx, Set.uIcc_of_le hy] at hz
      exact hc hz
    exact ((differentiableAt_id.sub (differentiableAt_const c)).inv hne).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun z => (z - c)⁻¹) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hdiff
  simpa only [rectIntegral, smul_eq_mul] using h

lemma log_sub_log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = Real.pi * I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast
  ring

lemma log_neg_sub_log_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) - Complex.log w = Real.pi * I := by
  have h := log_sub_log_neg_of_im_pos (w := -w) (by simpa using hw)
  simpa [neg_neg] using h

lemma rectIntegral_inv_eq_two_pi_I {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < 0) (hx₂ : 0 < x₂) (hy₁ : y₁ < 0) (hy₂ : 0 < y₂) :
    rectIntegral (fun z => z⁻¹) x₁ x₂ y₁ y₂ = 2 * Real.pi * I := by
  unfold rectIntegral
  have hbot : (∫ x : ℝ in x₁..x₂, ((x : ℂ) + y₁ * I)⁻¹) =
      Complex.log (x₂ + y₁ * I) - Complex.log (x₁ + y₁ * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Complex.log ((x : ℂ) + y₁ * I)) (fun x _ => ?_) ?_
    · have hslit : (x : ℂ) + y₁ * I ∈ Complex.slitPlane := by
        right; simp [hy₁.ne]
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + y₁ * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₁ : ℂ) * I)
      simpa [Function.comp_def] using
        ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x => ?_
      intro h0
      have := congr_arg Complex.im h0
      simp at this
      linarith
  have htop : (∫ x : ℝ in x₁..x₂, ((x : ℂ) + y₂ * I)⁻¹) =
      Complex.log (x₂ + y₂ * I) - Complex.log (x₁ + y₂ * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Complex.log ((x : ℂ) + y₂ * I)) (fun x _ => ?_) ?_
    · have hslit : (x : ℂ) + y₂ * I ∈ Complex.slitPlane := by
        right; simp [hy₂.ne']
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + y₂ * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₂ : ℂ) * I)
      simpa [Function.comp_def] using
        ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x => ?_
      intro h0
      have := congr_arg Complex.im h0
      simp at this
      linarith
  have hright : I * (∫ y : ℝ in y₁..y₂, ((x₂ : ℂ) + y * I)⁻¹) =
      Complex.log (x₂ + y₂ * I) - Complex.log (x₂ + y₁ * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => Complex.log ((x₂ : ℂ) + (y : ℂ) * I)) (fun y _ => ?_) ?_
    · have hslit : (x₂ : ℂ) + y * I ∈ Complex.slitPlane := by
        left; simp [hx₂]
      have h1 : HasDerivAt (fun t : ℝ => (x₂ : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x₂ : ℂ)
      simpa [Function.comp_def, mul_comm] using
        ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y h1
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine continuous_const.mul (Continuous.inv₀
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y => ?_)
      intro h0
      have := congr_arg Complex.re h0
      simp at this
      linarith
  have hleft : I * (∫ y : ℝ in y₁..y₂, ((x₁ : ℂ) + y * I)⁻¹) =
      Complex.log (-((x₁ : ℂ) + y₂ * I)) - Complex.log (-((x₁ : ℂ) + y₁ * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => Complex.log (-((x₁ : ℂ) + (y : ℂ) * I))) (fun y _ => ?_) ?_
    · have hslit : -((x₁ : ℂ) + y * I) ∈ Complex.slitPlane := by
        left; simp [hx₁]
      have h0 : HasDerivAt (fun t : ℝ => (x₁ : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x₁ : ℂ)
      have h1 : HasDerivAt (fun t : ℝ => -((x₁ : ℂ) + (t : ℂ) * I)) (-I) y := h0.neg
      have h2 := ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y h1
      have h3 : HasDerivAt (fun t : ℝ => Complex.log (-((x₁ : ℂ) + (t : ℂ) * I)))
          (-I * (-((x₁ : ℂ) + (y : ℂ) * I))⁻¹) y := by
        simpa [Function.comp_def] using h2
      have heq : -I * (-((x₁ : ℂ) + (y : ℂ) * I))⁻¹ = I * ((x₁ : ℂ) + (y : ℂ) * I)⁻¹ := by
        rw [inv_neg, neg_mul_neg]
      rw [heq] at h3
      exact h3
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine continuous_const.mul (Continuous.inv₀
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y => ?_)
      intro h0
      have := congr_arg Complex.re h0
      simp at this
      linarith
  rw [hbot, htop, hright, hleft]
  have h1 := log_sub_log_neg_of_im_pos (w := (x₁ : ℂ) + y₂ * I) (by simp [hy₂])
  have h2 := log_neg_sub_log_of_im_neg (w := (x₁ : ℂ) + y₁ * I) (by simp [hy₁])
  linear_combination h1 + h2

lemma rectIntegral_inv_sub_eq_two_pi_I {c : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < c.re) (hx₂ : c.re < x₂) (hy₁ : y₁ < c.im) (hy₂ : c.im < y₂) :
    rectIntegral (fun z => (z - c)⁻¹) x₁ x₂ y₁ y₂ = 2 * Real.pi * I := by
  have h := rectIntegral_inv_eq_two_pi_I (x₁ := x₁ - c.re) (x₂ := x₂ - c.re)
    (y₁ := y₁ - c.im) (y₂ := y₂ - c.im)
    (sub_neg.mpr hx₁) (sub_pos.mpr hx₂) (sub_neg.mpr hy₁) (sub_pos.mpr hy₂)
  rw [← h]
  unfold rectIntegral
  have hsub_x : ∀ y : ℝ, (∫ x : ℝ in x₁..x₂, ((x : ℂ) + y * I - c)⁻¹) =
      ∫ x : ℝ in (x₁ - c.re)..(x₂ - c.re), ((x : ℂ) + (y - c.im) * I)⁻¹ := by
    intro y
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => ((x : ℂ) + (y - c.im) * I)⁻¹) c.re]
    congr 1; ext x; congr 1
    apply Complex.ext <;> simp
  have hsub_y : ∀ x : ℝ, (∫ y : ℝ in y₁..y₂, ((x : ℂ) + y * I - c)⁻¹) =
      ∫ y : ℝ in (y₁ - c.im)..(y₂ - c.im), (((x - c.re : ℝ) : ℂ) + y * I)⁻¹ := by
    intro x
    rw [← intervalIntegral.integral_comp_sub_right
      (fun y : ℝ => (((x - c.re : ℝ) : ℂ) + y * I)⁻¹) c.im]
    congr 1; ext y; congr 1
    apply Complex.ext <;> simp
  rw [hsub_x y₁, hsub_x y₂, hsub_y x₂, hsub_y x₁]
  simp [Complex.ofReal_sub]

/-! ### Section 6: Logarithmic derivative of a rational function -/

lemma hasDerivAt_multiset_prod_sub (s : Multiset ℂ) (z : ℂ) (hz : ∀ α ∈ s, z ≠ α) :
    HasDerivAt (fun w : ℂ => (s.map (fun α => w - α)).prod)
      ((s.map (fun α => z - α)).prod * (s.map (fun α => (z - α)⁻¹)).sum) z := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, mul_zero]
    exact hasDerivAt_const z (1 : ℂ)
  | cons a s ih =>
    have hza : z ≠ a := hz a (Multiset.mem_cons_self a s)
    have hzs : ∀ α ∈ s, z ≠ α := fun α hα => hz α (Multiset.mem_cons_of_mem hα)
    have h1 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
    have h2 := ih hzs
    have hmul := h1.mul h2
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
    have heq : 1 * (Multiset.map (fun α => z - α) s).prod +
        (z - a) * ((Multiset.map (fun α => z - α) s).prod *
          (Multiset.map (fun α => (z - α)⁻¹) s).sum) =
        (z - a) * (Multiset.map (fun α => z - α) s).prod *
          ((z - a)⁻¹ + (Multiset.map (fun α => (z - α)⁻¹) s).sum) := by
      field_simp [hsub]
    rw [heq] at hmul
    exact hmul

lemma poly_log_deriv (p : Polynomial ℂ) (hp : p ≠ 0) (z : ℂ) (hz : p.eval z ≠ 0) :
    HasDerivAt (fun w => p.eval w) (p.eval z * (p.roots.map (fun α => (z - α)⁻¹)).sum) z := by
  have hfac : p = Polynomial.C p.leadingCoeff *
      (p.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := p))).symm
  have heval : ∀ w : ℂ, p.eval w = p.leadingCoeff * (p.roots.map (fun α => w - α)).prod := by
    intro w
    conv_lhs => rw [hfac]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hne : ∀ α ∈ p.roots, z ≠ α := by
    intro α hα hza
    subst hza
    exact hz (Polynomial.isRoot_of_mem_roots hα)
  have h := (hasDerivAt_multiset_prod_sub p.roots z hne).const_mul p.leadingCoeff
  simp only [funext heval]
  have heq : p.leadingCoeff * ((Multiset.map (fun α => z - α) p.roots).prod *
      (Multiset.map (fun α => (z - α)⁻¹) p.roots).sum) =
      p.leadingCoeff * (Multiset.map (fun α => z - α) p.roots).prod *
      (Multiset.map (fun α => (z - α)⁻¹) p.roots).sum := by ring
  rw [heq, ← heval z] at h
  exact h

lemma ratFunc_log_deriv (P Q : Polynomial ℂ) (hP : P ≠ 0) (hQ : Q ≠ 0) (z : ℂ)
    (hPz : P.eval z ≠ 0) (hQz : Q.eval z ≠ 0) :
    HasDerivAt (fun w => P.eval w / Q.eval w)
      ((P.eval z / Q.eval z) * ((P.roots.map (fun α => (z - α)⁻¹)).sum -
        (Q.roots.map (fun β => (z - β)⁻¹)).sum)) z := by
  have h1 := poly_log_deriv P hP z hPz
  have h2 := poly_log_deriv Q hQ z hQz
  have hdiv := h1.div h2 hQz
  have heq : (P.eval z * (P.roots.map (fun α => (z - α)⁻¹)).sum * Q.eval z -
      P.eval z * (Q.eval z * (Q.roots.map (fun β => (z - β)⁻¹)).sum)) / Q.eval z ^ 2 =
      (P.eval z / Q.eval z) * ((P.roots.map (fun α => (z - α)⁻¹)).sum -
        (Q.roots.map (fun β => (z - β)⁻¹)).sum) := by
    field_simp [hQz]
  rw [heq] at hdiv
  exact hdiv

/-! ### Section 7: Holomorphic logarithm from `SimplyConnectedSpace` -/

lemma hasDerivAt_of_exp_comp_eq {V : Set ℂ} [DecidablePred (· ∈ V)] (hVopen : IsOpen V) {w₀ : ℂ}
    {L : V → ℂ} (hLcont : Continuous L)
    (hLexp : ∀ w : V, Complex.exp (L w) = w.1 - w₀)
    {w : ℂ} (hw : w ∈ V) (hwne : w ≠ w₀) :
    HasDerivAt (fun u : ℂ => if hu : u ∈ V then L ⟨u, hu⟩ else 0) (w - w₀)⁻¹ w := by
  set F : ℂ → ℂ := fun u => if hu : u ∈ V then L ⟨u, hu⟩ else 0
  have hFcont : ContinuousAt F w := by
    have h1 : ContinuousAt (fun u : V => L u) ⟨w, hw⟩ := hLcont.continuousAt
    rw [ContinuousAt, tendsto_nhds]
    intro s hs hFs
    have hF_eq : F w = L ⟨w, hw⟩ := by simp [F, hw]
    rw [hF_eq] at hFs
    have hpre : L ⁻¹' s ∈ 𝓝 (⟨w, hw⟩ : V) := hLcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hFs)
    rw [nhds_subtype_eq_comap] at hpre
    obtain ⟨t, ht, htsub⟩ := Filter.mem_comap.mp hpre
    filter_upwards [Filter.inter_mem ht (hVopen.mem_nhds hw)] with u hu
    have hFu : F u = L ⟨u, hu.2⟩ := by simp [F, hu.2]
    show F u ∈ s
    rw [hFu]
    exact htsub hu.1
  have hFexp : ∀ᶠ u in 𝓝 w, Complex.exp (F u) = u - w₀ := by
    filter_upwards [hVopen.mem_nhds hw] with u hu
    simp [F, hu, hLexp ⟨u, hu⟩]
  have hexp_d : HasDerivAt Complex.exp (Complex.exp (F w)) (F w) := Complex.hasDerivAt_exp (F w)
  have hexp_ne : Complex.exp (F w) ≠ 0 := Complex.exp_ne_zero _
  have hFw_exp : Complex.exp (F w) = w - w₀ := by simp [F, hw, hLexp ⟨w, hw⟩]
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_exp : Tendsto (slope Complex.exp (F w)) (𝓝[≠] (F w)) (𝓝 (w - w₀)) := by
    rw [← hFw_exp]
    exact hasDerivAt_iff_tendsto_slope.mp hexp_d
  have hF_ne : ∀ᶠ u in 𝓝[≠] w, F u ≠ F w := by
    filter_upwards [hFexp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hune hFeq
    have h1 : u - w₀ = w - w₀ := by rw [← hu, hFeq, hFw_exp]
    exact hune (sub_left_inj.mp h1)
  have hFtend : Tendsto F (𝓝[≠] w) (𝓝[≠] (F w)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hFcont.tendsto.mono_left nhdsWithin_le_nhds, hF_ne⟩
  have hinv := (hslope_exp.comp hFtend).inv₀ (sub_ne_zero.mpr hwne)
  refine hinv.congr' ?_
  filter_upwards [hFexp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, hF_ne] with u hu hune hFne
  simp only [Function.comp_apply, slope_def_field, hu, hFw_exp, sub_sub_sub_cancel_right]
  rw [inv_div]

/-! ### Section 8: Grid cancellation and final contradiction -/

lemma exists_grid_shift (roots : Multiset ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ y₀ : ℝ, ∀ α ∈ roots,
      (∀ m : ℤ, α.re ≠ x₀ + m * δ) ∧ (∀ n : ℤ, α.im ≠ y₀ + n * δ) := by
  have haux : ∀ (S : Finset ℝ), ∃ t₀ : ℝ, ∀ s ∈ S, ∀ k : ℤ, s ≠ t₀ + k * δ := by
    intro S
    set bad : Finset ℝ := S.image (fun s => s - (⌊s / δ⌋ : ℤ) * δ)
    have hinf : (Set.Ico (0 : ℝ) δ).Infinite := Set.Ico_infinite hδ
    obtain ⟨t₀, ht₀, ht₀_not⟩ := (hinf.diff (Finset.finite_toSet bad)).nonempty
    refine ⟨t₀, fun s hs k hsk => ht₀_not ?_⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨s, hs, ?_⟩
    have hdiv : s / δ = t₀ / δ + k := by
      rw [hsk, add_div, mul_div_cancel_right₀ _ hδ.ne']
    have hfloor : ⌊s / δ⌋ = k := by
      rw [hdiv, Int.floor_eq_iff]
      constructor
      · have : 0 ≤ t₀ / δ := div_nonneg ht₀.1 hδ.le
        linarith
      · have : t₀ / δ < 1 := (div_lt_one hδ).mpr ht₀.2
        linarith
    rw [hfloor, hsk]
    ring
  obtain ⟨x₀, hx₀⟩ := haux (roots.map Complex.re).toFinset
  obtain ⟨y₀, hy₀⟩ := haux (roots.map Complex.im).toFinset
  refine ⟨x₀, y₀, fun α hα => ⟨?_, ?_⟩⟩
  · exact hx₀ α.re (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hα))
  · exact hy₀ α.im (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hα))

lemma finset_shift_cancel {S : Finset (ℤ × ℤ)} (e f : ℤ × ℤ → ℂ)
    (hbot : ∀ p ∈ S, (p.1, p.2 - 1) ∉ S → e p = f p)
    (htop : ∀ p ∈ S, (p.1, p.2 + 1) ∉ S → e (p.1, p.2 + 1) = f (p.1, p.2 + 1)) :
    ∑ p ∈ S, (e p - e (p.1, p.2 + 1)) = ∑ p ∈ S, (f p - f (p.1, p.2 + 1)) := by
  have hsplit : ∀ (g : ℤ × ℤ → ℂ),
      ∑ p ∈ S, (g p - g (p.1, p.2 + 1)) =
      (∑ p ∈ S.filter (fun p => (p.1, p.2 - 1) ∉ S), g p) -
      (∑ p ∈ S.filter (fun p => (p.1, p.2 + 1) ∉ S), g (p.1, p.2 + 1)) := by
    intro g
    rw [Finset.sum_sub_distrib]
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p => (p.1, p.2 - 1) ∈ S) g).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not S (fun p => (p.1, p.2 + 1) ∈ S)
      (fun p => g (p.1, p.2 + 1))).symm
    have hbij : ∑ p ∈ S.filter (fun p => (p.1, p.2 - 1) ∈ S), g p =
        ∑ p ∈ S.filter (fun p => (p.1, p.2 + 1) ∈ S), g (p.1, p.2 + 1) := by
      refine Finset.sum_bij (fun p _ => (p.1, p.2 - 1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.2, by simpa [sub_add_cancel] using hp.1⟩
      · intro p₁ _ p₂ _ h
        ext
        · exact (Prod.mk.inj h).1
        · have := (Prod.mk.inj h).2; omega
      · intro q hq
        simp only [Finset.mem_filter] at hq
        refine ⟨(q.1, q.2 + 1), ?_, ?_⟩
        · simp only [Finset.mem_filter]
          exact ⟨hq.2, by simpa using hq.1⟩
        · ext <;> simp
      · intro p _
        simp [sub_add_cancel]
    rw [h1, h2, hbij]
    ring
  rw [hsplit e, hsplit f]
  congr 1
  · exact Finset.sum_congr rfl fun p hp => hbot p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · exact Finset.sum_congr rfl fun p hp => htop p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

lemma finset_shift_cancel_x {S : Finset (ℤ × ℤ)} (e f : ℤ × ℤ → ℂ)
    (hleft : ∀ p ∈ S, (p.1 - 1, p.2) ∉ S → e p = f p)
    (hright : ∀ p ∈ S, (p.1 + 1, p.2) ∉ S → e (p.1 + 1, p.2) = f (p.1 + 1, p.2)) :
    ∑ p ∈ S, (e (p.1 + 1, p.2) - e p) = ∑ p ∈ S, (f (p.1 + 1, p.2) - f p) := by
  have hsplit : ∀ (g : ℤ × ℤ → ℂ),
      ∑ p ∈ S, (g (p.1 + 1, p.2) - g p) =
      (∑ p ∈ S.filter (fun p => (p.1 + 1, p.2) ∉ S), g (p.1 + 1, p.2)) -
      (∑ p ∈ S.filter (fun p => (p.1 - 1, p.2) ∉ S), g p) := by
    intro g
    rw [Finset.sum_sub_distrib]
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p => (p.1 + 1, p.2) ∈ S)
      (fun p => g (p.1 + 1, p.2))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not S (fun p => (p.1 - 1, p.2) ∈ S) g).symm
    have hbij : ∑ p ∈ S.filter (fun p => (p.1 + 1, p.2) ∈ S), g (p.1 + 1, p.2) =
        ∑ p ∈ S.filter (fun p => (p.1 - 1, p.2) ∈ S), g p := by
      refine Finset.sum_bij (fun p _ => (p.1 + 1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.2, by simpa using hp.1⟩
      · intro p₁ _ p₂ _ h
        ext
        · have := (Prod.mk.inj h).1; omega
        · exact (Prod.mk.inj h).2
      · intro q hq
        simp only [Finset.mem_filter] at hq
        refine ⟨(q.1 - 1, q.2), ?_, ?_⟩
        · simp only [Finset.mem_filter]
          exact ⟨hq.2, by simpa [sub_add_cancel] using hq.1⟩
        · ext <;> simp
      · intro p _
        rfl
    rw [h1, h2, hbij]
    ring
  rw [hsplit e, hsplit f]
  congr 1
  · exact Finset.sum_congr rfl fun p hp =>
      hright p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · exact Finset.sum_congr rfl fun p hp =>
      hleft p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

lemma core_contradiction
    {g : OnePoint ℂ → OnePoint ℂ} (hg : IsRationalMap g)
    (hnc : ∀ c : OnePoint ℂ, ∃ x, g x ≠ c)
    {W_C A_C : Set ℂ} (hWopen : IsOpen W_C) (hAcomp : IsCompact A_C) (hAW : A_C ⊆ W_C)
    {z₀ : ℂ} (hz₀A : z₀ ∈ A_C) {w₀ : ℂ} (hgz₀ : g (z₀ : OnePoint ℂ) = (w₀ : OnePoint ℂ))
    (hno_pole : ∀ z ∈ W_C, g (z : OnePoint ℂ) ≠ OnePoint.infty)
    (hw₀_not : (w₀ : OnePoint ℂ) ∉ g '' (((↑) : ℂ → OnePoint ℂ) '' (W_C \ A_C)))
    (hU_sc : SimplyConnectedSpace (g '' (((↑) : ℂ → OnePoint ℂ) '' (W_C \ A_C)))) :
    False := by
  classical
  obtain ⟨hgc, r, hr⟩ := hg
  set U_C : Set ℂ := W_C \ A_C
  set r₁ : RatFunc ℂ := r + RatFunc.C (-w₀)
  set P₁ : Polynomial ℂ := r₁.num
  set Q₁ : Polynomial ℂ := r₁.denom
  have hQ₁_ne : Q₁ ≠ 0 := RatFunc.denom_ne_zero r₁
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have hr10 : r₁ = 0 := by
      have h0' : r₁.num = 0 := h0
      have := RatFunc.num_div_denom r₁
      rw [h0', map_zero, zero_div] at this
      exact this.symm
    have hrw0 : r = RatFunc.C w₀ := by
      have h1 : r + RatFunc.C (-w₀) = 0 := hr10
      rw [map_neg] at h1
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
    apply rationalMap_not_const_of_ne hgc hr hnc w₀
    rw [hrw0]
    simp [RatFunc.num_C, RatFunc.denom_C]
  have hQ₁_no_root : ∀ z ∈ W_C, Q₁.eval z ≠ 0 := by
    intro z hz h0
    have hcop : IsCoprime P₁ Q₁ := RatFunc.isCoprime_num_denom r₁
    have hPz : P₁.eval z ≠ 0 := by
      intro hP0
      obtain ⟨a, b, hab⟩ := hcop
      have := congr_arg (Polynomial.eval z) hab
      simp [hP0, h0] at this
    have hQz : r.denom.eval z ≠ 0 := by
      intro hQ0
      exact hno_pole z hz ((rationalMap_pole_iff hgc hr z).mpr hQ0)
    have hmul : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁ * r₁ =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P₁ := by
      rw [← RatFunc.num_div_denom r₁, mul_div_cancel₀ _ (by simpa [map_eq_zero] using hQ₁_ne)]
    have hev := congr_arg (RatFunc.eval (RingHom.id ℂ) z) hmul
    have hr1_Q : r₁.denom.eval z = 0 := h0
    have hQ_dvd : r₁.denom ∣ r.denom := by
      have h1 := RatFunc.denom_add_dvd r (RatFunc.C (-w₀))
      rw [RatFunc.denom_C, mul_one] at h1
      exact h1
    exact hQz (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hQ_dvd h0)
  have hQ_no_root : ∀ z ∈ W_C, r.denom.eval z ≠ 0 := fun z hz h0 =>
    hno_pole z hz ((rationalMap_pole_iff hgc hr z).mpr h0)
  set g_C : ℂ → ℂ := fun z => P₁.eval z / Q₁.eval z + w₀
  have hg_eq : ∀ z ∈ W_C, g (z : OnePoint ℂ) = (g_C z : OnePoint ℂ) := by
    intro z hz
    rw [hr z (hQ_no_root z hz)]
    congr 1
    have hsub : r₁.eval (RingHom.id ℂ) z = r.eval (RingHom.id ℂ) z - w₀ := by
      have h := RatFunc.eval_add (f := RingHom.id ℂ) (a := z) (x := r) (y := RatFunc.C (-w₀))
        (by simpa [Polynomial.eval₂_id] using hQ_no_root z hz)
        (by rw [RatFunc.denom_C]; simp)
      rw [RatFunc.eval_C] at h
      simpa [r₁, sub_eq_add_neg] using h
    rw [ratFunc_eval_eq] at hsub
    simp only [g_C, P₁, Q₁, hsub, sub_add_cancel]
  have hP₁_z₀ : P₁.eval z₀ = 0 := by
    have h1 := hg_eq z₀ (hAW hz₀A)
    rw [hgz₀] at h1
    have h2 : g_C z₀ = w₀ := OnePoint.coe_injective h1.symm
    have h3 : P₁.eval z₀ / Q₁.eval z₀ = 0 := by
      simpa [g_C] using congr_arg (fun t => t - w₀) h2
    exact (div_eq_zero_iff.mp h3).resolve_right (hQ₁_no_root z₀ (hAW hz₀A))
  have hP₁_U : ∀ z ∈ U_C, P₁.eval z ≠ 0 := by
    intro z hz h0
    apply hw₀_not
    refine ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, ?_⟩
    rw [hg_eq z hz.1]
    simp [g_C, h0]
  -- Construct holomorphic logarithm L on V = g_C '' U_C
  set V : Set ℂ := g_C '' U_C
  have hV_coe : ((↑) : ℂ → OnePoint ℂ) '' V = g '' (((↑) : ℂ → OnePoint ℂ) '' U_C) := by
    ext x
    simp only [Set.mem_image, V]
    constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, hg_eq z hz.1⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨g_C z, ⟨z, hz, rfl⟩, (hg_eq z hz.1).symm⟩
  have hVopen : IsOpen V := by
    have hUopen : IsOpen (((↑) : ℂ → OnePoint ℂ) '' U_C) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap U_C (hWopen.sdiff hAcomp.isClosed)
    have hgUopen : IsOpen (g '' (((↑) : ℂ → OnePoint ℂ) '' U_C)) :=
      rationalMap_isOpenMap ⟨hgc, r, hr⟩ hnc _ hUopen
    rw [← hV_coe] at hgUopen
    exact OnePoint.isOpenEmbedding_coe.isOpen_iff_image_isOpen.mpr hgUopen
  haveI : LocallyPathConnectedSpace V := hVopen.locallyPathConnectedSpace
  have hV_homeo : V ≃ₜ (g '' (((↑) : ℂ → OnePoint ℂ) '' U_C)) := by
    have hemb := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding
    refine (hemb.homeomorphImage V).trans (Homeomorph.setCongr hV_coe)
  haveI : SimplyConnectedSpace V :=
    (ContinuousMap.HomotopyEquiv.simplyConnectedSpace_iff hV_homeo.toHomotopyEquiv).mpr hU_sc
  have hw₀_notV : w₀ ∉ V := by
    intro hw
    apply hw₀_not
    rw [← hV_coe]
    exact ⟨w₀, hw, rfl⟩
  have hVne : V.Nonempty := by
    haveI : Nonempty V := PathConnectedSpace.nonempty
    exact Set.nonempty_coe_sort.mp ‹Nonempty V›
  obtain ⟨v₀, hv₀⟩ := hVne
  have hv₀_ne : v₀ - w₀ ≠ 0 := sub_ne_zero.mpr fun h => hw₀_notV (h ▸ hv₀)
  obtain ⟨L, ⟨_, hLexp_fun⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (A := V)
      ⟨fun v : V => v.1 - w₀, continuous_subtype_val.sub continuous_const⟩
      (a₀ := ⟨v₀, hv₀⟩)
      (e₀ := Complex.log (v₀ - w₀))
      (Complex.exp_log hv₀_ne)
      (fun v => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ContinuousMap.coe_mk, sub_eq_zero]
        exact fun h => hw₀_notV (h ▸ v.2))
  have hLexp : ∀ v : V, Complex.exp (L v) = v.1 - w₀ := fun v =>
    congr_fun hLexp_fun v
  set L_ext : ℂ → ℂ := fun u => if hu : u ∈ V then L ⟨u, hu⟩ else 0
  set H : ℂ → ℂ := fun z => L_ext (g_C z)
  set φ : ℂ → ℂ := fun z =>
    (P₁.roots.map (fun α => (z - α)⁻¹)).sum - (Q₁.roots.map (fun β => (z - β)⁻¹)).sum
  have hHderiv : ∀ z ∈ U_C, HasDerivAt H (φ z) z := by
    intro z hz
    have hPz : P₁.eval z ≠ 0 := hP₁_U z hz
    have hQz : Q₁.eval z ≠ 0 := hQ₁_no_root z hz.1
    have hg_d : HasDerivAt g_C ((P₁.eval z / Q₁.eval z) * φ z) z :=
      (ratFunc_log_deriv P₁ Q₁ hP₁_ne hQ₁_ne z hPz hQz).add_const w₀
    have hg_ne : g_C z ≠ w₀ := by
      simp [g_C, div_ne_zero hPz hQz]
    have hL_d : HasDerivAt L_ext (g_C z - w₀)⁻¹ (g_C z) :=
      hasDerivAt_of_exp_comp_eq hVopen L.continuous hLexp ⟨z, hz, rfl⟩ hg_ne
    have hcomp := hL_d.comp z hg_d
    have heq : (g_C z - w₀)⁻¹ * (P₁.eval z / Q₁.eval z * φ z) = φ z := by
      have hsub : g_C z - w₀ = P₁.eval z / Q₁.eval z := by simp [g_C]
      rw [hsub, ← mul_assoc, inv_mul_cancel₀ (div_ne_zero hPz hQz), one_mul]
    rw [heq] at hcomp
    exact hcomp
  -- Construct finite grid covering A_C inside W_C
  obtain ⟨ε, hε, hthick⟩ := hAcomp.exists_thickening_subset_open hWopen hAW
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨x₀, y₀, hgrid⟩ := exists_grid_shift P₁.roots hδ
  obtain ⟨R, hR⟩ := hAcomp.isBounded.subset_closedBall (0 : ℂ)
  set N : ℕ := Nat.ceil ((max R 0 + |x₀| + |y₀|) / δ) + 2
  set sq : ℤ → ℤ → Set ℂ := fun m n =>
    Set.Icc (x₀ + m * δ) (x₀ + (m + 1) * δ) ×ℂ Set.Icc (y₀ + n * δ) (y₀ + (n + 1) * δ)
  letI : DecidablePred (fun p : ℤ × ℤ => (sq p.1 p.2 ∩ A_C).Nonempty) := Classical.decPred _
  set box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  set S : Finset (ℤ × ℤ) := box.filter (fun p => (sq p.1 p.2 ∩ A_C).Nonempty)
  have hA_in_box : ∀ z ∈ A_C, ∃ p ∈ box, z ∈ sq p.1 p.2 := by
    intro z hz
    set m : ℤ := ⌊(z.re - x₀) / δ⌋
    set n : ℤ := ⌊(z.im - y₀) / δ⌋
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    have hre : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hzR
    have him : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hzR
    have hN_bound : (max R 0 + |x₀| + |y₀|) / δ ≤ (N : ℝ) - 2 := by
      have := Nat.le_ceil ((max R 0 + |x₀| + |y₀|) / δ)
      push_cast [N]
      linarith
    have hm_le : m ≤ N := by
      have h1 : (z.re - x₀) / δ ≤ (max R 0 + |x₀| + |y₀|) / δ := by
        refine div_le_div_of_nonneg_right ?_ hδ.le
        have := le_abs_self z.re
        have := neg_le_abs x₀
        have := abs_nonneg y₀
        linarith [le_max_left R 0]
      have h2 : (m : ℝ) ≤ (z.re - x₀) / δ := Int.floor_le _
      have h3 : (m : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast h3
    have hm_ge : -(N : ℤ) ≤ m := by
      have h1 : -((max R 0 + |x₀| + |y₀|) / δ) ≤ (z.re - x₀) / δ := by
        rw [← neg_div]
        refine div_le_div_of_nonneg_right ?_ hδ.le
        have := neg_abs_le z.re
        have := le_abs_self x₀
        have := abs_nonneg y₀
        linarith [le_max_left R 0]
      have h2 : (z.re - x₀) / δ - 1 < (m : ℝ) := Int.sub_one_lt_floor _
      have h3 : (-(N : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    have hn_le : n ≤ N := by
      have h1 : (z.im - y₀) / δ ≤ (max R 0 + |x₀| + |y₀|) / δ := by
        refine div_le_div_of_nonneg_right ?_ hδ.le
        have := le_abs_self z.im
        have := abs_nonneg x₀
        have := neg_le_abs y₀
        linarith [le_max_left R 0]
      have h2 : (n : ℝ) ≤ (z.im - y₀) / δ := Int.floor_le _
      have h3 : (n : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast h3
    have hn_ge : -(N : ℤ) ≤ n := by
      have h1 : -((max R 0 + |x₀| + |y₀|) / δ) ≤ (z.im - y₀) / δ := by
        rw [← neg_div]
        refine div_le_div_of_nonneg_right ?_ hδ.le
        have := neg_abs_le z.im
        have := abs_nonneg x₀
        have := le_abs_self y₀
        linarith [le_max_left R 0]
      have h2 : (z.im - y₀) / δ - 1 < (n : ℝ) := Int.sub_one_lt_floor _
      have h3 : (-(N : ℤ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    refine ⟨(m, n), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩,
      Finset.mem_Icc.mpr ⟨hn_ge, hn_le⟩⟩, ?_⟩
    constructor
    · constructor
      · have := (le_div_iff₀ hδ).mp (Int.floor_le ((z.re - x₀) / δ))
        linarith
      · have := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one ((z.re - x₀) / δ))
        push_cast at this
        linarith
    · constructor
      · have := (le_div_iff₀ hδ).mp (Int.floor_le ((z.im - y₀) / δ))
        linarith
      · have := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one ((z.im - y₀) / δ))
        push_cast at this
        linarith
  have hsq_sub_W : ∀ p ∈ S, sq p.1 p.2 ⊆ W_C := by
    intro p hp z hz
    obtain ⟨a, ha_sq, ha_A⟩ := (Finset.mem_filter.mp hp).2
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨a, ha_A, ?_⟩
    have hre : |z.re - a.re| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hz.1.1, hz.1.2, ha_sq.1.1, ha_sq.1.2]
    have him : |z.im - a.im| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hz.2.1, hz.2.2, ha_sq.2.1, ha_sq.2.2]
    have hnorm : ‖z - a‖ ≤ |z.re - a.re| + |z.im - a.im| := by
      simpa using Complex.norm_le_abs_re_add_abs_im (z - a)
    have hlt : ‖z - a‖ < ε := by
      have hsq2 : (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 ≤ 2 * δ ^ 2 := by
        have h1 : (z.re - a.re) ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hre]
        have h2 : (z.im - a.im) ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp him]
        linarith
      have hlt2 : ‖z - a‖ ^ 2 < ε ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        have hδ_eq : δ = ε / 2 := rfl
        nlinarith [hδ_eq]
      nlinarith [norm_nonneg (z - a)]
    simpa [dist_eq_norm] using hlt
  have hnotS_disj : ∀ p : ℤ × ℤ, p ∉ S → Disjoint (sq p.1 p.2) A_C := by
    intro p hp
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨a, ha_sq, ha_A⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hbox : p ∈ box := by
      have haR : ‖a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ha_A
      have hre : |a.re| ≤ R := (Complex.abs_re_le_norm a).trans haR
      have him : |a.im| ≤ R := (Complex.abs_im_le_norm a).trans haR
      have hN_bound : (max R 0 + |x₀| + |y₀|) / δ ≤ (N : ℝ) - 2 := by
        have := Nat.le_ceil ((max R 0 + |x₀| + |y₀|) / δ)
        push_cast [N]
        linarith
      have hp1_le : p.1 ≤ N := by
        have h1 : (p.1 : ℝ) * δ ≤ a.re - x₀ := by linarith [ha_sq.1.1]
        have h2 : (p.1 : ℝ) ≤ (a.re - x₀) / δ := (le_div_iff₀ hδ).mpr h1
        have h3 : (a.re - x₀) / δ ≤ (max R 0 + |x₀| + |y₀|) / δ := by
          refine div_le_div_of_nonneg_right ?_ hδ.le
          have := le_abs_self a.re; have := neg_le_abs x₀; have := abs_nonneg y₀
          linarith [le_max_left R 0]
        exact_mod_cast (show (p.1 : ℝ) ≤ N by linarith)
      have hp1_ge : -(N : ℤ) ≤ p.1 := by
        have h1 : a.re - x₀ - δ ≤ (p.1 : ℝ) * δ := by linarith [ha_sq.1.2]
        have h2 : (a.re - x₀) / δ - 1 ≤ (p.1 : ℝ) := by
          rw [← div_self hδ.ne', ← sub_div]
          exact (div_le_iff₀ hδ).mpr h1
        have h3 : -((max R 0 + |x₀| + |y₀|) / δ) ≤ (a.re - x₀) / δ := by
          rw [← neg_div]
          refine div_le_div_of_nonneg_right ?_ hδ.le
          have := neg_abs_le a.re; have := le_abs_self x₀; have := abs_nonneg y₀
          linarith [le_max_left R 0]
        exact_mod_cast (show (-(N : ℤ) : ℝ) ≤ p.1 by push_cast; linarith)
      have hp2_le : p.2 ≤ N := by
        have h1 : (p.2 : ℝ) * δ ≤ a.im - y₀ := by linarith [ha_sq.2.1]
        have h2 : (p.2 : ℝ) ≤ (a.im - y₀) / δ := (le_div_iff₀ hδ).mpr h1
        have h3 : (a.im - y₀) / δ ≤ (max R 0 + |x₀| + |y₀|) / δ := by
          refine div_le_div_of_nonneg_right ?_ hδ.le
          have := le_abs_self a.im; have := abs_nonneg x₀; have := neg_le_abs y₀
          linarith [le_max_left R 0]
        exact_mod_cast (show (p.2 : ℝ) ≤ N by linarith)
      have hp2_ge : -(N : ℤ) ≤ p.2 := by
        have h1 : a.im - y₀ - δ ≤ (p.2 : ℝ) * δ := by linarith [ha_sq.2.2]
        have h2 : (a.im - y₀) / δ - 1 ≤ (p.2 : ℝ) := by
          rw [← div_self hδ.ne', ← sub_div]
          exact (div_le_iff₀ hδ).mpr h1
        have h3 : -((max R 0 + |x₀| + |y₀|) / δ) ≤ (a.im - y₀) / δ := by
          rw [← neg_div]
          refine div_le_div_of_nonneg_right ?_ hδ.le
          have := neg_abs_le a.im; have := abs_nonneg x₀; have := le_abs_self y₀
          linarith [le_max_left R 0]
        exact_mod_cast (show (-(N : ℤ) : ℝ) ≤ p.2 by push_cast; linarith)
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1_ge, hp1_le⟩,
        Finset.mem_Icc.mpr ⟨hp2_ge, hp2_le⟩⟩
    exact hp (Finset.mem_filter.mpr ⟨hbox, ⟨a, ha_sq, ha_A⟩⟩)
  -- Way 1: Sum of rectIntegral φ over S equals 0
  set vtx : ℤ → ℤ → ℂ := fun m n => ((x₀ + m * δ : ℝ) : ℂ) + ((y₀ + n * δ : ℝ) : ℂ) * I
  set hEdge : ℤ × ℤ → ℂ := fun p =>
    ∫ x : ℝ in (x₀ + p.1 * δ)..(x₀ + (p.1 + 1) * δ), φ ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I)
  set vEdge : ℤ × ℤ → ℂ := fun p =>
    I * ∫ y : ℝ in (y₀ + p.2 * δ)..(y₀ + (p.2 + 1) * δ), φ ((x₀ + p.1 * δ : ℝ) + (y : ℂ) * I)
  set hDiff : ℤ × ℤ → ℂ := fun p => H (vtx (p.1 + 1) p.2) - H (vtx p.1 p.2)
  set vDiff : ℤ × ℤ → ℂ := fun p => H (vtx p.1 (p.2 + 1)) - H (vtx p.1 p.2)
  have hEdge_eq : ∀ p : ℤ × ℤ,
      (∀ x ∈ Set.Icc (x₀ + p.1 * δ) (x₀ + (p.1 + 1) * δ),
        ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I) ∈ U_C) →
      hEdge p = hDiff p := by
    intro p hseg
    have hle : x₀ + p.1 * δ ≤ x₀ + (p.1 + 1) * δ := by linarith
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => H ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I))
      (f' := fun x : ℝ => φ ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I))
      (a := x₀ + p.1 * δ) (b := x₀ + (p.1 + 1) * δ)
      (fun x hx => by
        rw [Set.uIcc_of_le hle] at hx
        have hd := hHderiv _ (hseg x hx)
        have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + ((y₀ + p.2 * δ : ℝ) : ℂ) * I) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const
            (((y₀ + p.2 * δ : ℝ) : ℂ) * I)
        simpa [Function.comp_def] using (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hle]
        intro x hx
        have hxU := hseg x hx
        have hφ_cont : ContinuousAt φ ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I) := by
          have hPne : ∀ α ∈ P₁.roots, ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I) - α ≠ 0 := fun α hα h0 => by
            have h1 := sub_eq_zero.mp h0
            rw [← h1] at hα
            exact hP₁_U _ hxU (Polynomial.isRoot_of_mem_roots hα)
          have hQne : ∀ β ∈ Q₁.roots, ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I) - β ≠ 0 := fun β hβ h0 => by
            have h1 := sub_eq_zero.mp h0
            rw [← h1] at hβ
            exact hQ₁_no_root _ hxU.1 (Polynomial.isRoot_of_mem_roots hβ)
          have hsum_cont : ∀ s : Multiset ℂ,
              (∀ c ∈ s, ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I) - c ≠ 0) →
              ContinuousAt (fun z : ℂ => (s.map (fun c => (z - c)⁻¹)).sum)
                ((x : ℂ) + (y₀ + p.2 * δ : ℝ) * I) := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simpa using continuousAt_const
            | cons a s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons]
              exact ((continuousAt_id.sub continuousAt_const).inv₀
                (hs a (Multiset.mem_cons_self a s))).add
                (ih fun c hc => hs c (Multiset.mem_cons_of_mem hc))
          exact (hsum_cont P₁.roots hPne).sub (hsum_cont Q₁.roots hQne)
        have hcomp_cont : ContinuousAt (fun t : ℝ => φ ((t : ℂ) + ((y₀ + p.2 * δ : ℝ) : ℂ) * I)) x :=
          ContinuousAt.comp (g := φ) (f := fun t : ℝ => (t : ℂ) + ((y₀ + p.2 * δ : ℝ) : ℂ) * I)
            hφ_cont (by fun_prop)
        exact hcomp_cont.continuousWithinAt)
    simpa [hEdge, hDiff, vtx] using h1
  have vEdge_eq : ∀ p : ℤ × ℤ,
      (∀ y ∈ Set.Icc (y₀ + p.2 * δ) (y₀ + (p.2 + 1) * δ),
        ((x₀ + p.1 * δ : ℝ) + (y : ℂ) * I) ∈ U_C) →
      vEdge p = vDiff p := by
    intro p hseg
    have hle : y₀ + p.2 * δ ≤ y₀ + (p.2 + 1) * δ := by linarith
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => H (((x₀ + p.1 * δ : ℝ) : ℂ) + (y : ℂ) * I))
      (f' := fun y : ℝ => I * φ (((x₀ + p.1 * δ : ℝ) : ℂ) + (y : ℂ) * I))
      (a := y₀ + p.2 * δ) (b := y₀ + (p.2 + 1) * δ)
      (fun y hy => by
        rw [Set.uIcc_of_le hle] at hy
        have hd := hHderiv _ (hseg y hy)
        have hlin : HasDerivAt (fun t : ℝ => ((x₀ + p.1 * δ : ℝ) : ℂ) + (t : ℂ) * I) I y := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add
            ((x₀ + p.1 * δ : ℝ) : ℂ)
        simpa [Function.comp_def, mul_comm] using (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hlin)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hle]
        intro y hy
        have hyU := hseg y hy
        have hφ_cont : ContinuousAt φ (((x₀ + p.1 * δ : ℝ) : ℂ) + (y : ℂ) * I) := by
          have hPne : ∀ α ∈ P₁.roots, (((x₀ + p.1 * δ : ℝ) : ℂ) + (y : ℂ) * I) - α ≠ 0 :=
            fun α hα h0 => by
              have h1 := sub_eq_zero.mp h0
              rw [← h1] at hα
              exact hP₁_U _ hyU (Polynomial.isRoot_of_mem_roots hα)
          have hQne : ∀ β ∈ Q₁.roots, (((x₀ + p.1 * δ : ℝ) : ℂ) + (y : ℂ) * I) - β ≠ 0 :=
            fun β hβ h0 => by
              have h1 := sub_eq_zero.mp h0
              rw [← h1] at hβ
              exact hQ₁_no_root _ hyU.1 (Polynomial.isRoot_of_mem_roots hβ)
          have hsum_cont : ∀ s : Multiset ℂ,
              (∀ c ∈ s, (((x₀ + p.1 * δ : ℝ) : ℂ) + (y : ℂ) * I) - c ≠ 0) →
              ContinuousAt (fun z : ℂ => (s.map (fun c => (z - c)⁻¹)).sum)
                (((x₀ + p.1 * δ : ℝ) : ℂ) + (y : ℂ) * I) := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simpa using continuousAt_const
            | cons a s ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons]
              exact ((continuousAt_id.sub continuousAt_const).inv₀
                (hs a (Multiset.mem_cons_self a s))).add
                (ih fun c hc => hs c (Multiset.mem_cons_of_mem hc))
          exact (hsum_cont P₁.roots hPne).sub (hsum_cont Q₁.roots hQne)
        have hcomp_cont : ContinuousAt (fun t : ℝ => φ (((x₀ + p.1 * δ : ℝ) : ℂ) + (t : ℂ) * I)) y :=
          ContinuousAt.comp (g := φ) (f := fun t : ℝ => ((x₀ + p.1 * δ : ℝ) : ℂ) + (t : ℂ) * I)
            hφ_cont (by fun_prop)
        exact (continuousAt_const.mul hcomp_cont).continuousWithinAt)
    dsimp only [vEdge]
    rw [← intervalIntegral.integral_const_mul]
    simpa [vDiff, vtx] using h1
  have hsum_zero : ∑ p ∈ S,
      rectIntegral φ (x₀ + p.1 * δ) (x₀ + (p.1 + 1) * δ) (y₀ + p.2 * δ) (y₀ + (p.2 + 1) * δ) = 0 := by
    have hrew : ∀ p : ℤ × ℤ,
        rectIntegral φ (x₀ + p.1 * δ) (x₀ + (p.1 + 1) * δ) (y₀ + p.2 * δ) (y₀ + (p.2 + 1) * δ) =
        (hEdge p - hEdge (p.1, p.2 + 1)) + (vEdge (p.1 + 1, p.2) - vEdge p) := by
      intro p
      simp only [rectIntegral, hEdge, vEdge, Int.cast_add, Int.cast_one]
      ring
    simp_rw [hrew, Finset.sum_add_distrib]
    have hH_sum : ∑ p ∈ S, (hEdge p - hEdge (p.1, p.2 + 1)) =
        ∑ p ∈ S, (hDiff p - hDiff (p.1, p.2 + 1)) := by
      refine finset_shift_cancel hEdge hDiff ?_ ?_
      · intro p hp hnot
        refine hEdge_eq p fun x hx => ⟨hsq_sub_W p hp ⟨?_, ?_⟩, ?_⟩
        · simpa using hx
        · constructor <;> (simp; try linarith)
        · exact Set.disjoint_left.mp (hnotS_disj (p.1, p.2 - 1) hnot) ⟨by simpa using hx,
            by constructor <;> (simp [Int.cast_sub, Int.cast_one]; try linarith)⟩
      · intro p hp hnot
        refine hEdge_eq (p.1, p.2 + 1) fun x hx => ⟨hsq_sub_W p hp ⟨?_, ?_⟩, ?_⟩
        · simpa using hx
        · constructor <;> (simp [Int.cast_add, Int.cast_one]; try linarith)
        · exact Set.disjoint_left.mp (hnotS_disj (p.1, p.2 + 1) hnot) ⟨by simpa using hx,
            by constructor <;> (simp [Int.cast_add, Int.cast_one]; try linarith)⟩
    have hV_sum : ∑ p ∈ S, (vEdge (p.1 + 1, p.2) - vEdge p) =
        ∑ p ∈ S, (vDiff (p.1 + 1, p.2) - vDiff p) := by
      refine finset_shift_cancel_x vEdge vDiff ?_ ?_
      · intro p hp hnot
        refine vEdge_eq p fun y hy => ⟨hsq_sub_W p hp ⟨?_, ?_⟩, ?_⟩
        · constructor <;> (simp; try linarith)
        · simpa using hy
        · exact Set.disjoint_left.mp (hnotS_disj (p.1 - 1, p.2) hnot) ⟨
            by constructor <;> (simp [Int.cast_sub, Int.cast_one]; try linarith), by simpa using hy⟩
      · intro p hp hnot
        refine vEdge_eq (p.1 + 1, p.2) fun y hy => ⟨hsq_sub_W p hp ⟨?_, ?_⟩, ?_⟩
        · constructor <;> (simp [Int.cast_add, Int.cast_one]; try linarith)
        · simpa using hy
        · exact Set.disjoint_left.mp (hnotS_disj (p.1 + 1, p.2) hnot) ⟨
            by constructor <;> (simp [Int.cast_add, Int.cast_one]; try linarith), by simpa using hy⟩
    rw [hH_sum, hV_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [hDiff, vDiff]
    ring
  -- Way 2: Sum of rectIntegral φ over S equals 2 * π * I * k with k ≥ 1
  have hrect_sq : ∀ p ∈ S,
      rectIntegral φ (x₀ + p.1 * δ) (x₀ + (p.1 + 1) * δ) (y₀ + p.2 * δ) (y₀ + (p.2 + 1) * δ) =
      2 * Real.pi * I * ((P₁.roots.filter (fun α =>
        x₀ + p.1 * δ < α.re ∧ α.re < x₀ + (p.1 + 1) * δ ∧
        y₀ + p.2 * δ < α.im ∧ α.im < y₀ + (p.2 + 1) * δ)).card : ℂ) := by
    intro p hp
    set x₁ := x₀ + p.1 * δ
    set x₂ := x₀ + (p.1 + 1) * δ
    set y₁ := y₀ + p.2 * δ
    set y₂ := y₀ + (p.2 + 1) * δ
    have hxle : x₁ ≤ x₂ := by linarith
    have hyle : y₁ ≤ y₂ := by linarith
    have hrect_sum : ∀ (s : Multiset ℂ),
        (∀ c ∈ s, (∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y₁ * I) ≠ c) ∧
                  (∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y₂ * I) ≠ c) ∧
                  (∀ y ∈ Set.Icc y₁ y₂, ((x₂ : ℂ) + y * I) ≠ c) ∧
                  (∀ y ∈ Set.Icc y₁ y₂, ((x₁ : ℂ) + y * I) ≠ c)) →
        rectIntegral (fun z => (s.map (fun c => (z - c)⁻¹)).sum) x₁ x₂ y₁ y₂ =
        (s.map (fun c => rectIntegral (fun z => (z - c)⁻¹) x₁ x₂ y₁ y₂)).sum := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp [rectIntegral]
      | cons a s ih =>
        have ha := hs a (Multiset.mem_cons_self a s)
        have hs' := fun c hc => hs c (Multiset.mem_cons_of_mem hc)
        have hcont_inv : ∀ c : ℂ,
            (∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y₁ * I) ≠ c) →
            IntervalIntegrable (fun x : ℝ => (((x : ℂ) + y₁ * I) - c)⁻¹) MeasureTheory.volume x₁ x₂ := by
          intro c hc
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hxle]
          refine ContinuousOn.inv₀
            ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
            fun x hx => sub_ne_zero.mpr (hc x hx)
        have hcont_inv2 : ∀ c : ℂ,
            (∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y₂ * I) ≠ c) →
            IntervalIntegrable (fun x : ℝ => (((x : ℂ) + y₂ * I) - c)⁻¹) MeasureTheory.volume x₁ x₂ := by
          intro c hc
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hxle]
          refine ContinuousOn.inv₀
            ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
            fun x hx => sub_ne_zero.mpr (hc x hx)
        have hcont_invy2 : ∀ c : ℂ,
            (∀ y ∈ Set.Icc y₁ y₂, ((x₂ : ℂ) + y * I) ≠ c) →
            IntervalIntegrable (fun y : ℝ => (((x₂ : ℂ) + y * I) - c)⁻¹) MeasureTheory.volume y₁ y₂ := by
          intro c hc
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hyle]
          refine ContinuousOn.inv₀
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
              continuous_const).continuousOn
            fun y hy => sub_ne_zero.mpr (hc y hy)
        have hcont_invy1 : ∀ c : ℂ,
            (∀ y ∈ Set.Icc y₁ y₂, ((x₁ : ℂ) + y * I) ≠ c) →
            IntervalIntegrable (fun y : ℝ => (((x₁ : ℂ) + y * I) - c)⁻¹) MeasureTheory.volume y₁ y₂ := by
          intro c hc
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hyle]
          refine ContinuousOn.inv₀
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
              continuous_const).continuousOn
            fun y hy => sub_ne_zero.mpr (hc y hy)
        have hsum_int : ∀ (t : Multiset ℂ) (f : ℂ → ℝ → ℂ) (a b : ℝ),
            (∀ c ∈ t, IntervalIntegrable (f c) MeasureTheory.volume a b) →
            IntervalIntegrable (fun r => (t.map (fun c => f c r)).sum) MeasureTheory.volume a b := by
          intro t f a b ht
          induction t using Multiset.induction_on with
          | empty => simpa using intervalIntegrable_const
          | cons c t ih' =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            exact (ht c (Multiset.mem_cons_self c t)).add
              (ih' fun d hd => ht d (Multiset.mem_cons_of_mem hd))
        simp only [Multiset.map_cons, Multiset.sum_cons, rectIntegral] at ih ⊢
        rw [intervalIntegral.integral_add (hcont_inv a ha.1)
              (hsum_int s (fun c x => ((x : ℂ) + y₁ * I - c)⁻¹) x₁ x₂ fun c hc => hcont_inv c (hs' c hc).1),
            intervalIntegral.integral_add (hcont_inv2 a ha.2.1)
              (hsum_int s (fun c x => ((x : ℂ) + y₂ * I - c)⁻¹) x₁ x₂ fun c hc => hcont_inv2 c (hs' c hc).2.1),
            intervalIntegral.integral_add (hcont_invy2 a ha.2.2.1)
              (hsum_int s (fun c y => ((x₂ : ℂ) + y * I - c)⁻¹) y₁ y₂ fun c hc => hcont_invy2 c (hs' c hc).2.2.1),
            intervalIntegral.integral_add (hcont_invy1 a ha.2.2.2)
              (hsum_int s (fun c y => ((x₁ : ℂ) + y * I - c)⁻¹) y₁ y₂ fun c hc => hcont_invy1 c (hs' c hc).2.2.2)]
        linear_combination ih hs'
    have hP_bdry : ∀ α ∈ P₁.roots,
        (∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y₁ * I) ≠ α) ∧
        (∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y₂ * I) ≠ α) ∧
        (∀ y ∈ Set.Icc y₁ y₂, ((x₂ : ℂ) + y * I) ≠ α) ∧
        (∀ y ∈ Set.Icc y₁ y₂, ((x₁ : ℂ) + y * I) ≠ α) := by
      intro α hα
      obtain ⟨hre, him⟩ := hgrid α hα
      refine ⟨fun x _ h => him p.2 (by simpa using congr_arg Complex.im h.symm),
              fun x _ h => him (p.2 + 1) (by simpa [Int.cast_add, Int.cast_one] using congr_arg Complex.im h.symm),
              fun y _ h => hre (p.1 + 1) (by simpa [Int.cast_add, Int.cast_one] using congr_arg Complex.re h.symm),
              fun y _ h => hre p.1 (by simpa using congr_arg Complex.re h.symm)⟩
    have hQ_not_sq : ∀ β ∈ Q₁.roots, β ∉ sq p.1 p.2 := by
      intro β hβ hmem
      exact hQ₁_no_root β (hsq_sub_W p hp hmem) (Polynomial.isRoot_of_mem_roots hβ)
    have hQ_bdry : ∀ β ∈ Q₁.roots,
        (∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y₁ * I) ≠ β) ∧
        (∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y₂ * I) ≠ β) ∧
        (∀ y ∈ Set.Icc y₁ y₂, ((x₂ : ℂ) + y * I) ≠ β) ∧
        (∀ y ∈ Set.Icc y₁ y₂, ((x₁ : ℂ) + y * I) ≠ β) := by
      intro β hβ
      have hnot := hQ_not_sq β hβ
      refine ⟨fun x hx h => hnot (h ▸ ⟨by simpa using hx, by constructor <;> (simp; try linarith)⟩),
              fun x hx h => hnot (h ▸ ⟨by simpa using hx, by constructor <;> (simp; try linarith)⟩),
              fun y hy h => hnot (h ▸ ⟨by constructor <;> (simp; try linarith), by simpa using hy⟩),
              fun y hy h => hnot (h ▸ ⟨by constructor <;> (simp; try linarith), by simpa using hy⟩)⟩
    have hsub_rect : rectIntegral φ x₁ x₂ y₁ y₂ =
        rectIntegral (fun z => (P₁.roots.map (fun α => (z - α)⁻¹)).sum) x₁ x₂ y₁ y₂ -
        rectIntegral (fun z => (Q₁.roots.map (fun β => (z - β)⁻¹)).sum) x₁ x₂ y₁ y₂ := by
      have hsum_int : ∀ (t : Multiset ℂ) (g : ℂ → ℝ → ℂ) (a b : ℝ),
          (∀ c ∈ t, IntervalIntegrable (g c) MeasureTheory.volume a b) →
          IntervalIntegrable (fun r => (t.map (fun c => g c r)).sum) MeasureTheory.volume a b := by
        intro t g a b ht
        induction t using Multiset.induction_on with
        | empty => simpa using intervalIntegrable_const
        | cons c t ih' =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact (ht c (Multiset.mem_cons_self c t)).add
            (ih' fun d hd => ht d (Multiset.mem_cons_of_mem hd))
      have hint_x : ∀ (t : Multiset ℂ) (y : ℝ),
          (∀ c ∈ t, ∀ x ∈ Set.Icc x₁ x₂, ((x : ℂ) + y * I) ≠ c) →
          IntervalIntegrable (fun x : ℝ => (t.map (fun c => ((x : ℂ) + y * I - c)⁻¹)).sum)
            MeasureTheory.volume x₁ x₂ := by
        intro t y ht
        refine hsum_int t (fun c x => ((x : ℂ) + y * I - c)⁻¹) x₁ x₂ fun c hc => ?_
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hxle]
        exact ContinuousOn.inv₀
          ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
          fun x hx => sub_ne_zero.mpr (ht c hc x hx)
      have hint_y : ∀ (t : Multiset ℂ) (x : ℝ),
          (∀ c ∈ t, ∀ y ∈ Set.Icc y₁ y₂, ((x : ℂ) + y * I) ≠ c) →
          IntervalIntegrable (fun y : ℝ => (t.map (fun c => ((x : ℂ) + y * I - c)⁻¹)).sum)
            MeasureTheory.volume y₁ y₂ := by
        intro t x ht
        refine hsum_int t (fun c y => ((x : ℂ) + y * I - c)⁻¹) y₁ y₂ fun c hc => ?_
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hyle]
        exact ContinuousOn.inv₀
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
            continuous_const).continuousOn
          fun y hy => sub_ne_zero.mpr (ht c hc y hy)
      simp only [rectIntegral, φ]
      rw [intervalIntegral.integral_sub (hint_x P₁.roots y₁ fun c hc => (hP_bdry c hc).1)
            (hint_x Q₁.roots y₁ fun c hc => (hQ_bdry c hc).1),
          intervalIntegral.integral_sub (hint_x P₁.roots y₂ fun c hc => (hP_bdry c hc).2.1)
            (hint_x Q₁.roots y₂ fun c hc => (hQ_bdry c hc).2.1),
          intervalIntegral.integral_sub (hint_y P₁.roots x₂ fun c hc => (hP_bdry c hc).2.2.1)
            (hint_y Q₁.roots x₂ fun c hc => (hQ_bdry c hc).2.2.1),
          intervalIntegral.integral_sub (hint_y P₁.roots x₁ fun c hc => (hP_bdry c hc).2.2.2)
            (hint_y Q₁.roots x₁ fun c hc => (hQ_bdry c hc).2.2.2)]
      ring
    rw [hsub_rect, hrect_sum P₁.roots hP_bdry, hrect_sum Q₁.roots hQ_bdry]
    have hQzero : (Q₁.roots.map (fun β => rectIntegral (fun z => (z - β)⁻¹) x₁ x₂ y₁ y₂)).sum = 0 := by
      have : ∀ β ∈ Q₁.roots, rectIntegral (fun z => (z - β)⁻¹) x₁ x₂ y₁ y₂ = 0 := fun β hβ =>
        rectIntegral_inv_sub_eq_zero hxle hyle (hQ_not_sq β hβ)
      rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.sum_replicate, nsmul_zero]
    rw [hQzero, sub_zero]
    have hPterm : ∀ α ∈ P₁.roots,
        rectIntegral (fun z => (z - α)⁻¹) x₁ x₂ y₁ y₂ =
        if x₁ < α.re ∧ α.re < x₂ ∧ y₁ < α.im ∧ α.im < y₂ then 2 * Real.pi * I else 0 := by
      intro α hα
      split_ifs with hin
      · exact rectIntegral_inv_sub_eq_two_pi_I hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
      · refine rectIntegral_inv_sub_eq_zero hxle hyle fun hmem => hin ?_
        obtain ⟨hre, him⟩ := hgrid α hα
        exact ⟨lt_of_le_of_ne hmem.1.1 (hre p.1).symm,
               lt_of_le_of_ne hmem.1.2 (by simpa [x₂, Int.cast_add, Int.cast_one] using hre (p.1 + 1)),
               lt_of_le_of_ne hmem.2.1 (him p.2).symm,
               lt_of_le_of_ne hmem.2.2 (by simpa [y₂, Int.cast_add, Int.cast_one] using him (p.2 + 1))⟩
    rw [Multiset.map_congr rfl hPterm]
    set pred : ℂ → Prop := fun α => x₁ < α.re ∧ α.re < x₂ ∧ y₁ < α.im ∧ α.im < y₂
    have hfilt : ∀ (t : Multiset ℂ),
        (t.map (fun α => if pred α then (2 * Real.pi * I : ℂ) else 0)).sum =
        2 * Real.pi * I * ((t.filter pred).card : ℂ) := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
        split_ifs with ha
        · simp only [Multiset.card_add, Multiset.card_singleton, Nat.cast_add, Nat.cast_one, ih]
          ring
        · simp only [zero_add, ih]
    exact hfilt P₁.roots
  -- Combine Way 1 and Way 2
  set cnt : ℤ × ℤ → ℕ := fun p =>
    (P₁.roots.filter (fun α =>
      x₀ + p.1 * δ < α.re ∧ α.re < x₀ + (p.1 + 1) * δ ∧
      y₀ + p.2 * δ < α.im ∧ α.im < y₀ + (p.2 + 1) * δ)).card
  have hsum_pos : ∑ p ∈ S,
      rectIntegral φ (x₀ + p.1 * δ) (x₀ + (p.1 + 1) * δ) (y₀ + p.2 * δ) (y₀ + (p.2 + 1) * δ) =
      2 * Real.pi * I * ((∑ p ∈ S, cnt p : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hrect_sq, ← Finset.mul_sum]
    push_cast
    rfl
  obtain ⟨p₀, hp₀_box, hz₀_sq⟩ := hA_in_box z₀ hz₀A
  have hp₀_S : p₀ ∈ S := Finset.mem_filter.mpr ⟨hp₀_box, ⟨z₀, hz₀_sq, hz₀A⟩⟩
  have hz₀_root : z₀ ∈ P₁.roots := (Polynomial.mem_roots hP₁_ne).mpr hP₁_z₀
  have hcnt_pos : 0 < cnt p₀ := by
    refine Multiset.card_pos_iff_exists_mem.mpr ⟨z₀, ?_⟩
    rw [Multiset.mem_filter]
    obtain ⟨hre, him⟩ := hgrid z₀ hz₀_root
    exact ⟨hz₀_root,
      lt_of_le_of_ne hz₀_sq.1.1 (hre p₀.1).symm,
      lt_of_le_of_ne hz₀_sq.1.2 (by simpa [Int.cast_add, Int.cast_one] using hre (p₀.1 + 1)),
      lt_of_le_of_ne hz₀_sq.2.1 (him p₀.2).symm,
      lt_of_le_of_ne hz₀_sq.2.2 (by simpa [Int.cast_add, Int.cast_one] using him (p₀.2 + 1))⟩
  have htot_pos : 0 < ∑ p ∈ S, cnt p :=
    lt_of_lt_of_le hcnt_pos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp₀_S)
  rw [hsum_pos] at hsum_zero
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcast_ne : ((∑ p ∈ S, cnt p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htot_pos.ne'
  exact mul_ne_zero h2piI hcast_ne hsum_zero

end OMA.P_mo_105046

theorem OMA.solution : type_of% @OMA.S_mo_105046.main := by
  intro f hf U hUopen hUfatou _ _ hsc hbdd x hx hKne
  by_contra hno_pole
  push_neg at hno_pole
  obtain ⟨z₀, hz₀K, hz₀J⟩ := hKne
  have hnc : ∀ c : OnePoint ℂ, ∃ y, f y ≠ c := by
    intro c
    by_contra hall
    push_neg at hall
    have hjempty := OMA.P_mo_105046.juliaSet_empty_of_const hall
    rw [hjempty] at hz₀J
    exact hz₀J
  have hf_open : IsOpenMap f := OMA.P_mo_105046.rationalMap_isOpenMap hf hnc
  have hfz₀_not_fU : f z₀ ∉ f '' U := by
    rintro ⟨u, hu, hfu⟩
    have hfu_fatou : f u ∈ fatouSet f :=
      OMA.P_mo_105046.image_fatouSet_subset hf_open ⟨u, hUfatou hu, rfl⟩
    rw [hfu] at hfu_fatou
    exact hz₀J (OMA.P_mo_105046.preimage_fatouSet_subset hf.1 hfu_fatou)
  set P : Set (OnePoint ℂ) := {y | f y = OnePoint.infty}
  have hPfin : P.Finite := OMA.P_mo_105046.rationalMap_poles_finite hf
  have hPU : Disjoint P U := by
    rw [Set.disjoint_left]
    intro y hyP hyU
    exact hbdd (subset_closure ⟨y, hyU, hyP⟩)
  have hKP : Disjoint (connectedComponentIn Uᶜ x) P := by
    rw [Set.disjoint_left]
    intro y hyK hyP
    exact hno_pole y hyK hyP
  obtain ⟨A, hAcomp, hAUc, hKA, hUAopen, hUAP⟩ :=
    OMA.P_mo_105046.exists_clopen_sep_poles hUopen hPfin hPU hx hKP
  obtain ⟨p_inf, hp_inf⟩ := OMA.P_mo_105046.rationalMap_exists_pole hf hnc
  have hp_not_UA : p_inf ∉ U ∪ A := Set.disjoint_right.mp hUAP hp_inf
  -- Choose Möbius transformation M sending p_inf to ∞
  obtain ⟨M, hM_inf, hg_rat⟩ : ∃ M : OnePoint ℂ ≃ₜ OnePoint ℂ,
      M p_inf = OnePoint.infty ∧ IsRationalMap (f ∘ M.symm) := by
    cases hp : p_inf with
    | infty => exact ⟨Homeomorph.refl _, rfl, hf⟩
    | coe a =>
      refine ⟨OMA.P_mo_105046.mobiusPole a, ?_, ?_⟩
      · change OMA.P_mo_105046.invOnePointFun ((a - a : ℂ) : OnePoint ℂ) = OnePoint.infty
        simp [OMA.P_mo_105046.invOnePointFun]
      · have hcomp : f ∘ (OMA.P_mo_105046.mobiusPole a).symm =
            (f ∘ OMA.P_mo_105046.shiftOnePoint (-a)) ∘ OMA.P_mo_105046.invOnePoint := by
          ext y; rfl
        rw [hcomp]
        exact OMA.P_mo_105046.IsRationalMap.comp_invOnePoint
          (OMA.P_mo_105046.IsRationalMap.comp_shiftOnePoint hf (-a))
  set g : OnePoint ℂ → OnePoint ℂ := f ∘ M.symm
  have hnc_g : ∀ c : OnePoint ℂ, ∃ y, g y ≠ c := fun c => by
    obtain ⟨y, hy⟩ := hnc c
    exact ⟨M y, by simpa [g] using hy⟩
  set W' : Set (OnePoint ℂ) := M '' (U ∪ A)
  set A' : Set (OnePoint ℂ) := M '' A
  have hinf_not_W' : OnePoint.infty ∉ W' := by
    rintro ⟨y, hy, hyM⟩
    rw [← hM_inf] at hyM
    exact hp_not_UA (M.injective hyM ▸ hy)
  set W_C : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' W'
  set A_C : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' A'
  have hW'open : IsOpen W' := M.isOpenMap _ hUAopen
  have hW_C_open : IsOpen W_C := hW'open.preimage OnePoint.continuous_coe
  have hA'subW' : A' ⊆ W' := Set.image_mono Set.subset_union_right
  have hA_C_sub : A_C ⊆ W_C := Set.preimage_mono hA'subW'
  have hA_C_eq : ((↑) : ℂ → OnePoint ℂ) '' A_C = A' := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, A_C]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      cases y with
      | infty => exact absurd (hA'subW' hy) hinf_not_W'
      | coe z => exact ⟨z, hy, rfl⟩
  have hA_C_comp : IsCompact A_C := by
    have hA'comp : IsCompact A' := hAcomp.image M.continuous
    rw [← hA_C_eq] at hA'comp
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr hA'comp
  have hW_C_diff_eq : ((↑) : ℂ → OnePoint ℂ) '' (W_C \ A_C) = M '' U := by
    ext y
    simp only [Set.mem_image, Set.mem_diff, Set.mem_preimage, W_C, A_C]
    constructor
    · rintro ⟨z, ⟨hzW, hzA⟩, rfl⟩
      obtain ⟨u, huUA, huM⟩ := hzW
      rcases huUA with huU | huA
      · exact ⟨u, huU, huM⟩
      · exact absurd ⟨u, huA, huM⟩ hzA
    · rintro ⟨u, huU, rfl⟩
      cases hMu : M u with
      | infty => exact absurd ⟨u, Or.inl huU, hMu⟩ hinf_not_W'
      | coe z =>
        refine ⟨z, ⟨⟨u, Or.inl huU, hMu⟩, ?_⟩, rfl⟩
        rintro ⟨a, haA, haM⟩
        have hua : a = u := M.injective (haM.trans hMu.symm)
        exact hAUc (hua ▸ haA) huU
  have hz₀_in_A' : M z₀ ∈ A' := ⟨z₀, hKA hz₀K, rfl⟩
  cases hMz₀ : M z₀ with
  | infty => exact absurd (hA'subW' (hMz₀ ▸ hz₀_in_A')) hinf_not_W'
  | coe z₀_C =>
    have hz₀_C_A : z₀_C ∈ A_C := by
      show ((z₀_C : ℂ) : OnePoint ℂ) ∈ A'
      rw [← hMz₀]
      exact hz₀_in_A'
    cases hfz₀ : f z₀ with
    | infty => exact hno_pole z₀ hz₀K hfz₀
    | coe w₀ =>
      have hgz₀ : g (z₀_C : OnePoint ℂ) = (w₀ : OnePoint ℂ) := by
        simp only [g, Function.comp_apply, ← hMz₀, Homeomorph.symm_apply_apply, hfz₀]
      have hno_pole_g : ∀ z ∈ W_C, g (z : OnePoint ℂ) ≠ OnePoint.infty := by
        intro z hz hinf
        obtain ⟨u, huUA, huM⟩ := hz
        have hfu : f u = OnePoint.infty := by
          have : g (z : OnePoint ℂ) = f u := by
            simp only [g, Function.comp_apply, ← huM, Homeomorph.symm_apply_apply]
          rw [← this, hinf]
        exact Set.disjoint_left.mp hUAP huUA hfu
      have hg_img_eq : g '' (((↑) : ℂ → OnePoint ℂ) '' (W_C \ A_C)) = f '' U := by
        rw [hW_C_diff_eq]
        ext y
        simp only [Set.mem_image, g, Function.comp_apply]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, hu, by simp⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨M u, ⟨u, hu, rfl⟩, by simp⟩
      have hw₀_not : (w₀ : OnePoint ℂ) ∉ g '' (((↑) : ℂ → OnePoint ℂ) '' (W_C \ A_C)) := by
        rw [hg_img_eq, ← hfz₀]
        exact hfz₀_not_fU
      have hsc_g : SimplyConnectedSpace (g '' (((↑) : ℂ → OnePoint ℂ) '' (W_C \ A_C))) := by
        rw [hg_img_eq]
        exact hsc
      exact OMA.P_mo_105046.core_contradiction hg_rat hnc_g hW_C_open hA_C_comp hA_C_sub
        hz₀_C_A hgz₀ hno_pole_g hw₀_not hsc_g
