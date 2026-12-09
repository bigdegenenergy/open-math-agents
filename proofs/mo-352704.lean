import OMAStatements.S_mo_352704

open OMA.S_mo_352704
open Set Filter Topology

namespace OMA.P_mo_352704

variable {X : Type*} [TopologicalSpace X]

theorem envelope (S : Set (ZeroAtInftyContinuousMap X ℝ)) (hS : IsCompact S)
    (hne : S.Nonempty) (r : ℝ) (hr : 0 ≤ r) (hb : ∀ f ∈ S, ‖f‖ ≤ r) :
    ∃ g : ZeroAtInftyContinuousMap X ℝ, ‖g‖ ≤ r ∧ ∀ f ∈ S, ∀ x, |f x| ≤ g x := by
  let G : X → ℝ := fun x => sSup ((fun f : ZeroAtInftyContinuousMap X ℝ => |f x|) '' S)
  have hj : Continuous (fun p : X × ZeroAtInftyContinuousMap X ℝ => |p.2 p.1|) := by
    have h : Continuous (fun p : X × ZeroAtInftyContinuousMap X ℝ =>
        (p.2.toBCF, p.1)) :=
      (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_snd).prodMk continuous_fst
    exact (continuous_eval.comp h).abs
  have hG : Continuous G := hS.continuous_sSup hj
  have hm : ∀ x, ∃ f ∈ S, G x = |f x| ∧ ∀ k ∈ S, |k x| ≤ |f x| := by
    intro x
    exact hS.exists_sSup_image_eq_and_ge hne (hj.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hz : Tendsto G (cocompact X) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨t, htS, ht, hcov⟩ := hS.finite_cover_balls (half_pos hε)
    have hv : ∀ᶠ x in cocompact X, ∀ f ∈ t, dist (f x) 0 < ε / 2 :=
      (eventually_all_finite ht).2 fun f hf =>
        Metric.tendsto_nhds.mp (zero_at_infty f) _ (half_pos hε)
    filter_upwards [hv] with x hx
    obtain ⟨f, hf, hfx, _⟩ := hm x
    obtain ⟨k, hk, hfk⟩ := mem_iUnion₂.mp (hcov hf)
    have hdist : dist (f x) (k x) ≤ dist f k :=
      BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := k.toBCF) x
    have hh := dist_triangle (f x) (k x) 0
    have hfk' := Metric.mem_ball.mp hfk
    have hk' := hx k hk
    rw [show G x = |f x| from hfx, Real.dist_eq, sub_zero, abs_abs]
    rw [Real.dist_eq, sub_zero] at hh
    linarith
  let g : ZeroAtInftyContinuousMap X ℝ := ⟨⟨G, hG⟩, hz⟩
  refine ⟨g, ?_, ?_⟩
  · change ‖g.toBCF‖ ≤ r
    refine (BoundedContinuousFunction.norm_le hr).2 fun x => ?_
    obtain ⟨f, hf, hfx, _⟩ := hm x
    change ‖G x‖ ≤ r
    rw [hfx, Real.norm_eq_abs, abs_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm (f := f.toBCF) x).trans (hb f hf)
  · intro f hf x
    obtain ⟨k, hk, hkx, hle⟩ := hm x
    exact (hle f hf).trans_eq hkx.symm

theorem pos_bound (μ : PosMeas X) (f g : ZeroAtInftyContinuousMap X ℝ)
    (h : ∀ x, |f x| ≤ g x) : |μ.1 f| ≤ μ.1 g := by
  have h₁ := μ.2 (g - f) (fun x => by
    rw [ZeroAtInftyContinuousMap.sub_apply]
    exact sub_nonneg.mpr ((le_abs_self _).trans (h x)))
  have h₂ := μ.2 (g + f) (fun x => by
    rw [ZeroAtInftyContinuousMap.add_apply]
    linarith [neg_le_abs (f x), h x])
  rw [map_sub] at h₁
  rw [map_add] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem uniform_of_pointwise {ι : Type*} {l : Filter ι} {m : ι → PosMeas X} {μ : PosMeas X}
    (h : ∀ f, Tendsto (fun i => (m i).1 f) l (𝓝 (μ.1 f)))
    (K : Set (ZeroAtInftyContinuousMap X ℝ)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i f => (m i).1 f) (fun f => μ.1 f) l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let r := ε / (8 * (‖μ.1‖ + 1))
  have hn : 0 ≤ ‖μ.1‖ := μ.1.opNorm_nonneg
  have hd : 0 < 8 * (‖μ.1‖ + 1) := by positivity
  have hr : 0 < r := div_pos hε hd
  have hr' : r * (8 * (‖μ.1‖ + 1)) = ε := div_mul_cancel₀ _ hd.ne'
  let S := insert 0 (((fun p : ZeroAtInftyContinuousMap X ℝ × ZeroAtInftyContinuousMap X ℝ =>
    p.1 - p.2) '' (K ×ˢ K)) ∩ Metric.closedBall 0 r)
  have hS : IsCompact S :=
    ((hK.prod hK).image (continuous_fst.sub continuous_snd)).inter_right Metric.isClosed_closedBall |>.insert 0
  have hSb : ∀ f ∈ S, ‖f‖ ≤ r := by
    intro f hf
    rcases mem_insert_iff.mp hf with rfl | hf
    · simpa using hr.le
    · simpa [Metric.mem_closedBall, dist_zero_right] using hf.2
  obtain ⟨g, hg, hge⟩ := envelope S hS (⟨0, mem_insert _ _⟩) r hr.le hSb
  have hμg : μ.1 g ≤ ε / 8 := by
    have hb := μ.1.le_opNorm g
    rw [Real.norm_eq_abs] at hb
    have hmul := mul_le_mul_of_nonneg_left hg hn
    nlinarith [le_abs_self (μ.1 g), hr.le]
  obtain ⟨t, htK, ht, hcov⟩ := hK.finite_cover_balls hr
  have htlim : ∀ᶠ i in l, ∀ f ∈ t, dist ((m i).1 f) (μ.1 f) < ε / 4 :=
    (eventually_all_finite ht).2 fun f hf => Metric.tendsto_nhds.mp (h f) _ (by positivity)
  filter_upwards [htlim, Metric.tendsto_nhds.mp (h g) (ε / 4) (by positivity)] with i hi hig f hf
  obtain ⟨k, hk, hfk⟩ := mem_iUnion₂.mp (hcov hf)
  have hmem : f - k ∈ S := mem_insert_of_mem _ ⟨⟨(f,k), ⟨hf,htK hk⟩, rfl⟩,
    by simpa [Metric.mem_closedBall, dist_eq_norm] using (Metric.mem_ball.mp hfk).le⟩
  have ha := pos_bound μ (f-k) g (hge _ hmem)
  have hb := pos_bound (m i) (f-k) g (hge _ hmem)
  rw [map_sub] at ha hb
  have hh := hi k hk
  rw [Real.dist_eq] at hh hig ⊢
  rw [abs_sub_comm] at hb
  have htri := abs_sub_le (μ.1 f) (μ.1 k) ((m i).1 f)
  have htri' := abs_sub_le (μ.1 k) ((m i).1 k) ((m i).1 f)
  rw [abs_sub_comm (μ.1 k) ((m i).1 k)] at htri'
  linarith [le_abs_self ((m i).1 g - μ.1 g)]

end OMA.P_mo_352704

open OMA.P_mo_352704

theorem OMA.solution : type_of% @OMA.S_mo_352704.main := by
  intro X _ _ _
  apply le_antisymm
  · letI : TopologicalSpace (PosMeas X) := TopologicalSpace.induced
      (fun μ : PosMeas X => (StrongDual.toWeakDual μ.1 : WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ))) inferInstance
    apply continuous_iff_le_induced.mp
    rw [continuous_iff_continuousAt]
    intro μ
    apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℝ) ℝ _).mpr
    intro K hK
    apply uniform_of_pointwise _ K hK
    intro f
    have hc : Continuous (fun ν : PosMeas X => (StrongDual.toWeakDual ν.1 : WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ))) :=
      continuous_induced_dom
    exact ((WeakDual.eval_continuous f).comp hc).continuousAt
  · letI : TopologicalSpace (PosMeas X) := TopologicalSpace.induced
      (fun μ : PosMeas X => ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} μ.1) inferInstance
    apply continuous_iff_le_induced.mp
    apply WeakDual.continuous_of_continuous_eval
    intro f
    rw [continuous_iff_continuousAt]
    intro μ
    have hc : Continuous (fun ν : PosMeas X => ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} ν.1) := continuous_induced_dom
    have hu := (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℝ) ℝ _).mp (hc.continuousAt (x := μ)) {f} isCompact_singleton
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with ν hν
    simpa [dist_comm] using hν f (mem_singleton f)
