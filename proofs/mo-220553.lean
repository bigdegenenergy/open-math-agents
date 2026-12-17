import OMAStatements.S_mo_220553

open OMA.S_mo_220553
open Set Filter
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_220553

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : TangentBundle 𝓘(ℝ, E) M → ℝ}

/-- Along a positive ray, homogeneity makes the restriction of the metric affine. -/
lemma tangent_eq_zero (hF : FinslerMetric F) (p : M)
    (v : TangentSpace 𝓘(ℝ, E) p) : v = 0 := by
  by_contra hv
  have hRay : (fun t : ℝ => F ⟨p, v + t • v⟩) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (1 + t) * F ⟨p, v⟩) := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have hLine : v + t • v = (1 + t) • v := by rw [add_smul, one_smul]
    change F ⟨p, v + t • v⟩ = (1 + t) * F ⟨p, v⟩
    rw [hLine]
    exact hF.homogeneous p v (1 + t) (by linarith)
  have hAffine : (deriv fun t : ℝ => (1 + t) * F ⟨p, v⟩) = fun _ => F ⟨p, v⟩ := by
    funext t
    rw [deriv_mul_const_field, deriv_const_add_id, one_mul]
  have hSecond : deriv (deriv (fun t : ℝ => F ⟨p, v + t • v⟩)) 0 = 0 := by
    rw [hRay.deriv.deriv_eq, hAffine, deriv_const]
  have hPositive := hF.positive_hessian p v v hv hv
  rw [hSecond] at hPositive
  exact (lt_irrefl (0 : ℝ)) hPositive

lemma zero_section_value (hF : FinslerMetric F) (p : M) :
    F ⟨p, 0⟩ = 0 := by
  have h := hF.homogeneous p 0 2 (by norm_num)
  rw [smul_zero] at h
  linarith

lemma constant_geodesic (hF : FinslerMetric F) (p : M) :
    IsGeodesic F (Path.refl p) := by
  unfold IsGeodesic
  rw [Path.refl_extend]
  change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun _ => p) (Ioo 0 1) ∧ _
  have hs : speed F (fun _ => p) = fun _ => 0 := by
    funext t
    simp [speed, zero_section_value hF]
  refine ⟨contMDiffOn_const, ⟨0, fun t _ => congrFun hs t⟩, ?_⟩
  intro t ht
  refine ⟨1, zero_lt_one, ?_⟩
  intro a ha b hb hab η hη hηa hηb
  change length F (fun _ => p) a b ≤ length F η a b
  have hl : length F (fun _ => p) a b = 0 := by
    simp [length, hs]
  rw [hl]
  exact zero_le

lemma singleton_convex (hF : FinslerMetric F) (p : M) :
    GeodesicallyConvex F {p} := by
  intro x hx y hy
  have hx' : x = p := hx
  have hy' : y = p := hy
  subst x
  subst y
  refine ⟨Path.refl p, ⟨constant_geodesic hF p, fun t => ?_⟩, ?_⟩
  · simp
  · intro γ hγ
    apply Path.ext
    funext t
    exact hγ.2 t

end OMA.P_mo_220553

theorem OMA.solution : type_of% @OMA.S_mo_220553.main := by
  intro E _ _ M _ _ _ _ _ _ F hF p
  have hE : Subsingleton E := ⟨fun v w => by
    have hv : v = 0 := OMA.P_mo_220553.tangent_eq_zero hF p v
    have hw : w = 0 := OMA.P_mo_220553.tangent_eq_zero hF p w
    exact hv.trans hw.symm⟩
  have hSource : (chartAt E p).source = {p} := by
    ext x
    constructor
    · intro hx
      exact (chartAt E p).injOn hx (mem_chart_source E p) (hE.elim _ _)
    · intro hx
      have hx' : x = p := hx
      subst x
      exact mem_chart_source E p
  have hopen : IsOpen ({p} : Set M) := hSource ▸ (chartAt E p).open_source
  refine ⟨fun _ => {p}, fun _ => ⟨hopen, mem_singleton p,
    OMA.P_mo_220553.singleton_convex hF p⟩, ?_⟩
  intro V hV
  exact ⟨0, singleton_subset_iff.mpr (mem_of_mem_nhds hV)⟩
