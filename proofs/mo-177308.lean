import OMAStatements.S_mo_177308

open Set Filter Function
open scoped Manifold ContDiff Topology EuclideanSpace
open OMA.S_mo_177308

namespace OMA.P_mo_177308

noncomputable section

abbrev S := Metric.sphere (0 : Model 5) 1
abbrev E := Model 4
abbrev R := Target 4

def center : S :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

def chart : OpenPartialHomeomorph S E := chartAt E center

lemma chart_target : chart.target = univ := by
  change (stereographic' 4 (-center)).target = univ
  simp

lemma chart_smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ chart chart.source :=
  contMDiffOn_chart (I := 𝓡 4) (x := center)

lemma chart_deriv_surj {x : S} (hx : x ∈ chart.source) :
    Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E) chart x) := by
  have hx' : x ∈ (extChartAt (𝓡 4) center).source := by
    rwa [extChartAt_source]
  have h := (isInvertible_mfderiv_extChartAt (I := 𝓡 4) hx').surjective
  change Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E) chart x) at h
  exact h

def axis (s : ℝ) : E := EuclideanSpace.single 0 s

lemma axis_zero (s : ℝ) : axis s 0 = s := by
  simp [axis]

lemma axis_succ (s : ℝ) (i : Fin 3) : axis s i.succ = 0 := by
  simp [axis]

lemma axis_continuous : Continuous axis := by
  have h : axis = fun s : ℝ => s • axis 1 := by
    funext s
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [axis_zero]
    · simp [axis_succ]
  rw [h]
  exact continuous_id.smul continuous_const

def height (s : ℝ) : ℝ := (s ^ 2 + 1) / 2

def poly (p : E × ℝ) : R :=
  Fin.cases (p.1 0 ^ 2 + 1 - 2 * p.2) (fun i => p.1 i.succ)

def coord (i : Fin 4) : E × ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ E ℝ)

def time : E × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ

lemma poly_smooth : ContDiff ℝ ∞ poly := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => (coord j.succ).contDiff) i
  exact (((coord 0).contDiff.pow 2).add contDiff_const).sub (contDiff_const.mul time.contDiff)

def dpoly (p : E × ℝ) : E × ℝ →L[ℝ] R :=
  ContinuousLinearMap.pi
    (Fin.cases ((2 * p.1 0) • coord 0 - (2 : ℝ) • time) (fun i => coord i.succ))

lemma poly_deriv (p : E × ℝ) : HasFDerivAt poly (dpoly p) p := by
  apply hasFDerivAt_pi''
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := ((((coord 0).hasFDerivAt (x := p)).pow 2).add_const (1 : ℝ)).sub
        (time.hasFDerivAt.const_mul (2 : ℝ))
    convert h using 1
    · funext v
      simp [poly, coord, time, mul_comm]
    · apply ContinuousLinearMap.ext
      intro v
      simp [dpoly, coord, time, two_mul]
  · exact (coord j.succ).hasFDerivAt

lemma dpoly_surj (p : E × ℝ) : Surjective (dpoly p) := by
  intro v
  refine ⟨(WithLp.toLp 2 (Fin.cases 0 (fun i => v i.succ)), -(v 0) / 2), ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [dpoly, coord, time]; ring
  · simp [dpoly, coord]

lemma sliced_deriv (p : E × ℝ) :
    HasFDerivAt (fun z => poly (z, p.2))
      ((dpoly p).comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1 := by
  have h : HasFDerivAt (fun z : E => (z, p.2)) (ContinuousLinearMap.inl ℝ E ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  exact (poly_deriv p).comp p.1 h

lemma dpoly_slice_surj (p : E × ℝ) (hp : p.1 0 ≠ 0) :
    Surjective ((dpoly p).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
  intro v
  refine ⟨WithLp.toLp 2 (Fin.cases (v 0 / (2 * p.1 0)) (fun i => v i.succ)), ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [dpoly, coord, time, hp, mul_div_cancel₀]
  · simp [dpoly, coord]

def U : Set (S × ℝ) := chart.source ×ˢ univ

def framedEquations (p : S × ℝ) : R := poly (chart p.1, p.2)

def W : Set (S × ℝ) :=
  {p ∈ U | p.2 ∈ Icc (0 : ℝ) 1 ∧ framedEquations p = 0}

lemma chart_symm_mem (v : E) : chart.symm v ∈ chart.source :=
  chart.map_target (by simp [chart_target])

lemma chart_right_inv (v : E) : chart (chart.symm v) = v :=
  chart.right_inv (by simp [chart_target])

lemma poly_zero_axis (s : ℝ) : poly (axis s, height s) = 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [poly, axis_zero, height]; ring
  · simp [poly, axis_succ]

lemma model_of_zero {p : E × ℝ} (h : poly p = 0) :
    p.1 = axis (p.1 0) ∧ p.2 = height (p.1 0) := by
  constructor
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [axis_zero]
    · simpa [poly, axis_succ] using congrFun h j.succ
  · have h0 := congrFun h 0
    simp [poly] at h0
    unfold height
    linarith

lemma W_compact : IsCompact W := by
  have heq : W = (fun s => (chart.symm (axis s), height s)) '' Icc (-1 : ℝ) 1 := by
    ext p
    rcases p with ⟨x, t⟩
    constructor
    · rintro ⟨hx, ht, hF⟩
      obtain ⟨ha, ht'⟩ := model_of_zero hF
      have ht' : t = height (chart x 0) := ht'
      refine ⟨chart x 0, ⟨?_, ?_⟩, ?_⟩
      · have hb := ht.2
        rw [ht', height] at hb
        nlinarith
      · have hb := ht.2
        rw [ht', height] at hb
        nlinarith
      · change chart x = axis (chart x 0) at ha
        dsimp only
        rw [← ha, chart.left_inv hx.1, ← ht']
    · rintro ⟨s, hs, he⟩
      rw [← he]
      refine ⟨⟨chart_symm_mem _, mem_univ _⟩, ⟨?_, ?_⟩, ?_⟩
      · unfold height
        positivity
      · have h := mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 1 + s by linarith [hs.1])
        unfold height
        nlinarith
      · simpa [framedEquations, chart_right_inv] using poly_zero_axis s
  rw [heq]
  apply isCompact_Icc.image_of_continuousOn
  have hc : Continuous chart.symm := by
    simpa [chart_target] using chart.continuousOn_symm
  exact ((hc.comp axis_continuous).prodMk (by unfold height; fun_prop)).continuousOn

lemma framed : FramedCobordism (𝓡 4) 1 W := by
  refine ⟨W_compact, ?_, U, framedEquations, chart.open_source.prod isOpen_univ, ?_, rfl, ?_, ?_⟩
  · intro p hp
    exact ⟨BoundarylessManifold.isInteriorPoint, hp.2.1⟩
  · have hc : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞
        (fun p : S × ℝ => chart p.1) U :=
      chart_smooth.comp contMDiff_fst.contMDiffOn (fun _ hp => hp.1)
    exact poly_smooth.contMDiff.comp_contMDiffOn
      (hc.prodMk_space contMDiff_snd.contMDiffOn)
  · intro p hp
    have hd := (chart_smooth.contMDiffAt (chart.open_source.mem_nhds hp.1.1)).mdifferentiableAt (by simp)
    have hid : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) id p.2 := mdifferentiableAt_id
    have h := MDifferentiableAt.prodMap' (p := p) hd hid
    have hp' : MDifferentiableAt (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, R) poly (chart p.1, p.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (poly_deriv _).differentiableAt.mdifferentiableAt
    have hmp : mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, R) poly (chart p.1, p.2)
        = dpoly (chart p.1, p.2) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact (poly_deriv _).fderiv
    change Surjective (mfderiv _ _ (poly ∘ Prod.map chart id) p)
    rw [mfderiv_comp p hp' h, mfderiv_prodMap hd hid, mfderiv_id]
    change Surjective ((mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ)) 𝓘(ℝ, R) poly (chart p.1, p.2)).comp _)
    rw [hmp]
    exact (dpoly_surj _).comp (fun ⟨u, v⟩ => by
      obtain ⟨u', hu'⟩ := chart_deriv_surj (x := p.1) hp.1.1 u
      exact ⟨(u', v), congrArg (fun y : E => (y, v)) hu'⟩)
  · intro t x hx ht
    obtain ⟨_, hxt⟩ := model_of_zero hx.2.2
    change t = height (chart x 0) at hxt
    have h0 : chart x 0 ≠ 0 := by
      intro h
      rw [h, height] at hxt
      rcases ht with rfl | rfl <;> norm_num at hxt
    have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E) chart x :=
      (chart_smooth.contMDiffAt (chart.open_source.mem_nhds hx.1.1)).mdifferentiableAt (by simp)
    have hd := sliced_deriv (chart x, t)
    change Surjective (mfderiv _ _ ((fun z => poly (z, t)) ∘ chart) x)
    rw [mfderiv_comp x hd.differentiableAt.mdifferentiableAt hc, mfderiv_eq_fderiv, hd.fderiv]
    exact (dpoly_slice_surj _ h0).comp (chart_deriv_surj hx.1.1)

lemma bottom_empty : slice W 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_, h⟩ := model_of_zero hx.2.2
  change (0 : ℝ) = height (chart x 0) at h
  unfold height at h
  nlinarith [sq_nonneg (chart x 0)]

lemma bottom : IsRegularZeroSet (𝓡 4) 3 (slice W 0) := by
  rw [bottom_empty]
  refine ⟨fun _ => 1, contMDiff_const, ?_, by simp⟩
  simp

lemma top_point : chart.symm (axis 1) ∈ slice W 1 := by
  refine ⟨⟨chart_symm_mem _, mem_univ _⟩, by norm_num, ?_⟩
  have h : height 1 = 1 := by norm_num [height]
  simpa [framedEquations, chart_right_inv, h] using poly_zero_axis 1

lemma top_chart_isolated {v : E} (hv : 0 < v 0) (h : chart.symm v ∈ slice W 1) :
    v = axis 1 := by
  have hF : poly (v, 1) = 0 := by
    simpa [framedEquations, chart_right_inv] using h.2.2
  obtain ⟨ha, ht⟩ := model_of_zero hF
  change (1 : ℝ) = height (v 0) at ht
  have hs : v 0 = 1 := by
    unfold height at ht
    nlinarith
  simpa [hs] using ha

lemma no_isolated_regular_zero (g : E → Target 3) (a : E)
    (hg : ContDiff ℝ ∞ g) (ha : g a = 0) (hiso : ∀ᶠ x in 𝓝 a, g x = 0 → x = a)
    (hsurj : Surjective (fderiv ℝ g a)) : False := by
  let D := fderiv ℝ g a
  have hD : D.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hd : HasStrictFDerivAt g D a := hg.contDiffAt.hasStrictFDerivAt (by simp)
  have hdim : Module.finrank ℝ D.ker = 1 := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ D.range + Module.finrank ℝ D.ker = Module.finrank ℝ E at h
    have he : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
    have ht : Module.finrank ℝ (Target 3) = 3 := by
      simp [Target, Module.finrank_fintype_fun_eq_card]
    rw [hD, finrank_top, he, ht] at h
    exact Nat.add_left_cancel (show 3 + Module.finrank ℝ D.ker = 3 + 1 from h)
  let φ := hd.implicitFunction g D hD (g a)
  have hφ : HasStrictFDerivAt φ D.ker.subtypeL 0 := hd.to_implicitFunction hD
  have hlim : Tendsto φ (𝓝 0) (𝓝 a) :=
    hd.tendsto_implicitFunction hD tendsto_const_nhds tendsto_id
  have hzeros : ∀ᶠ z in 𝓝 (0 : D.ker), g (φ z) = 0 := by
    have hp : Tendsto (fun z : D.ker => (g a, z)) (𝓝 0) (𝓝 (g a, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    simpa only [φ, ha] using hp.eventually (hd.map_implicitFunction_eq hD)
  have heq : φ =ᶠ[𝓝 (0 : D.ker)] fun _ => a := by
    filter_upwards [hzeros, hlim.eventually hiso] with z hz h
    exact h hz
  have hz := (hφ.hasFDerivAt.congr_of_eventuallyEq heq.symm).fderiv
  rw [fderiv_const_apply] at hz
  have hsub : Subsingleton D.ker := by
    refine ⟨fun u v => Subtype.ext ?_⟩
    have h (z : D.ker) : (z : E) = 0 := by
      simpa using (congrArg (fun L : D.ker →L[ℝ] E => L z) hz).symm
    rw [h u, h v]
  let _ := hsub
  simp [Module.finrank_zero_of_subsingleton] at hdim

lemma top : ¬ IsRegularZeroSet (𝓡 4) 3 (slice W 1) := by
  rintro ⟨f, hf, hf_eq, hf_surj⟩
  let a := axis 1
  let g := f ∘ chart.symm
  have hc : ContMDiff 𝓘(ℝ, E) (𝓡 4) ∞ chart.symm := by
    rw [← contMDiffOn_univ, ← chart_target]
    exact contMDiffOn_chart_symm (I := 𝓡 4) (x := center)
  have ha : g a = 0 := by
    have h := top_point
    rwa [hf_eq] at h
  have hpos : ∀ᶠ v : E in 𝓝 a, 0 < v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.eventually
      (Ioi_mem_nhds (show 0 < a 0 by simp [a, axis_zero]))
  have hiso : ∀ᶠ v in 𝓝 a, g v = 0 → v = a := by
    filter_upwards [hpos] with v hv hz
    apply top_chart_isolated hv
    rwa [hf_eq]
  refine no_isolated_regular_zero g a (hf.comp hc).contDiff ha hiso ?_
  have hsurj : Surjective (mfderiv 𝓘(ℝ, E) (𝓡 4) chart.symm a) := by
    have hm : a ∈ (extChartAt (𝓡 4) center).target := by
      rw [extChartAt_target]
      change a ∈ id ⁻¹' chart.target ∩ range id
      simp [chart_target]
    have hh := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) hm
    have hr : range (𝓡 4) = univ := ModelWithCorners.range_eq_univ _
    have hh' := hh.surjective
    rw [hr, mfderivWithin_univ] at hh'
    change Surjective (mfderiv 𝓘(ℝ, E) (𝓡 4) chart.symm a) at hh'
    exact hh'
  rw [← mfderiv_eq_fderiv, mfderiv_comp a
    (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
  exact (hf_surj _ top_point).comp hsurj

end
end OMA.P_mo_177308

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177308.main) := by
  intro h
  open OMA.P_mo_177308 in
  exact top (h 4 1 E S (𝓡 4) (by decide) W framed bottom)
