import OMAStatements.S_mo_226247

open OMA.S_mo_226247
open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_226247.main := by
  classical
  intro X E ι _ _ _ _ _ _ c u hcover hconn hu s hs hsn
  constructor
  · rintro ⟨t, ht, x₀, ht₀⟩
    let f : X → ℂ := fun x => s x * t x
    have hf (i : ι) : AnalyticOnNhd ℂ (f ∘ c i) (c i).source := by
      refine AnalyticOnNhd.congr (c i).open_source ((hs i).mul (ht i)) ?_
      intro z hz
      change (s (c i z) * u i z) * (t (c i z) / u i z) = s (c i z) * t (c i z)
      rw [mul_assoc, mul_comm (u i z), div_mul_cancel₀ _ (hu i z hz)]
    have continuous_f : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨i, hi⟩ := hcover x
      exact ((c i).continuousAt_iff_continuousAt_comp_right hi).2
        ((hf i _ ((c i).map_target hi)).continuousAt)
    have saturates (S : Set X)
        (hS : ∀ i x, x ∈ (c i).target → x ∈ S → (c i).target ⊆ S) :
        IsClopen S := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro x hx
        obtain ⟨i, hi⟩ := hcover x
        refine Filter.mem_of_superset ((c i).open_target.mem_nhds hi) ?_
        intro y hy hyS
        exact hx (hS i y hy hyS hi)
      · rw [isOpen_iff_mem_nhds]
        intro x hx
        obtain ⟨i, hi⟩ := hcover x
        exact Filter.mem_of_superset ((c i).open_target.mem_nhds hi) (hS i x hi hx)
    obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty (α := X)) continuous_f.norm.continuousOn
    let M : Set X := {x | ‖f x‖ = ‖f p‖}
    have hM : IsClopen M := saturates M (by
      intro i x hx hxM y hy
      have hmax : IsMaxOn (norm ∘ (f ∘ c i)) (c i).source ((c i).symm x) := by
        intro z hz
        change ‖f (c i z)‖ ≤ ‖f (c i ((c i).symm x))‖
        rw [(c i).right_inv hx, show ‖f x‖ = ‖f p‖ from hxM]
        exact hp (Set.mem_univ _)
      have h := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (hconn i) (c i).open_source (hf i).differentiableOn ((c i).map_target hx) hmax
        ((c i).map_target hy)
      change ‖f (c i ((c i).symm y))‖ = ‖f (c i ((c i).symm x))‖ at h
      rw [(c i).right_inv hy, (c i).right_inv hx] at h
      exact h.trans hxM)
    have norm_eq (x : X) : ‖f x‖ = ‖f p‖ := by
      change x ∈ M
      rw [hM.eq_univ ⟨p, rfl⟩]
      exact Set.mem_univ x
    intro x hx
    have f_zero : ∀ y, f y = 0 := by
      intro y
      apply norm_eq_zero.mp
      rw [norm_eq y, ← norm_eq x]
      simp [f, hx]
    let Z : Set X := interior {y | s y = 0}
    have hZ : IsClopen Z := saturates Z (by
      intro i y hy hyZ
      have hz := (c i).map_target hy
      have he : (fun z => s (c i z) * u i z) =ᶠ[𝓝 ((c i).symm y)] 0 := by
        have he' : {w | s (c i w) = 0} ∈ 𝓝 ((c i).symm y) := by
          change (c i) ⁻¹' {v | s v = 0} ∈ 𝓝 ((c i).symm y)
          apply ((c i).continuousAt hz).preimage_mem_nhds
          rw [(c i).right_inv hy]
          exact mem_interior_iff_mem_nhds.mp hyZ
        filter_upwards [he'] with w hw
        change s (c i w) = 0 at hw
        simp [hw]
      have hzero := (hs i).eqOn_zero_of_preconnected_of_eventuallyEq_zero (hconn i) hz he
      intro w hw
      apply mem_interior_iff_mem_nhds.mpr
      refine Filter.mem_of_superset ((c i).open_target.mem_nhds hw) ?_
      intro v hv
      have heq := hzero ((c i).map_target hv)
      change s (c i ((c i).symm v)) * u i ((c i).symm v) = 0 at heq
      rw [(c i).right_inv hv] at heq
      exact (mul_eq_zero.mp heq).resolve_right (hu i _ ((c i).map_target hv)))
    have hx₀Z : x₀ ∈ Z := by
      obtain ⟨i, hi⟩ := hcover x₀
      let g : X → ℂ := fun w => t w / u i ((c i).symm w)
      have hg : ContinuousAt g x₀ := by
        apply ((c i).continuousAt_iff_continuousAt_comp_right hi).2
        have ha := (ht i _ ((c i).map_target hi)).continuousAt
        refine ha.congr ?_
        filter_upwards [(c i).open_source.mem_nhds ((c i).map_target hi)] with z hz
        change t (c i z) / u i z = t (c i z) / u i ((c i).symm (c i z))
        rw [(c i).left_inv hz]
      have hg₀ : g x₀ ≠ 0 := div_ne_zero ht₀ (hu i _ ((c i).map_target hi))
      apply mem_interior_iff_mem_nhds.mpr
      have hne : g ⁻¹' {v : ℂ | v ≠ 0} ∈ 𝓝 x₀ :=
        hg.preimage_mem_nhds (isOpen_ne.mem_nhds hg₀)
      filter_upwards [hne] with w hw
      change g w ≠ 0 at hw
      exact (mul_eq_zero.mp (f_zero w)).resolve_right (fun h => hw (by simp [g, h]))
    obtain ⟨w, hw⟩ := hsn
    have hwZ : w ∈ Z := by
      rw [hZ.eq_univ ⟨x₀, hx₀Z⟩]
      exact Set.mem_univ w
    have hwzero : w ∈ {y | s y = 0} := interior_subset hwZ
    exact hw hwzero
  · intro hsn'
    refine ⟨fun x => (s x)⁻¹, ?_, ?_⟩
    · intro i
      refine AnalyticOnNhd.congr (c i).open_source ((hs i).inv fun z hz =>
        mul_ne_zero (hsn' _) (hu i z hz)) ?_
      intro z hz
      change (s (c i z) * u i z)⁻¹ = (s (c i z))⁻¹ / u i z
      rw [div_eq_mul_inv, mul_inv_rev, mul_comm]
    · obtain ⟨x, hx⟩ := hsn
      exact ⟨x, inv_ne_zero hx⟩
