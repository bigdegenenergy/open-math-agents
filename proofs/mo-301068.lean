import OMAStatements.S_mo_301068
import Mathlib

/-! Credit: @bigdegenenergy, @samuelkahessay -/

open MeasureTheory Filter Topology

namespace OMAProof301068

open OMA.S_mo_301068

lemma graph_closed {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    IsClosed (mulGraph μ f) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  have h1 : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto _).comp hlim
  have h2 : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto _).comp hlim
  obtain ⟨ns1, hns1, hA⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h2' : Tendsto (fun k => (q (ns1 k)).2) atTop (𝓝 p.2) := h2.comp hns1.tendsto_atTop
  obtain ⟨ns2, hns2, hB⟩ := (tendstoInMeasure_of_tendsto_Lp h2').exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n, (q n).2 x = f x * (q n).1 x := ae_all_iff.2 fun n => hq n
  show ∀ᵐ x ∂μ, p.2 x = f x * p.1 x
  filter_upwards [hall, hA, hB] with x hx hAx hBx
  have hA' := hAx.comp hns2.tendsto_atTop
  have hC : Tendsto (fun k => (q (ns1 (ns2 k))).2 x) atTop (𝓝 (f x * p.1 x)) := by
    simp_rw [hx]
    exact hA'.const_mul (f x)
  exact tendsto_nhds_unique hBx hC

lemma graph_nonempty {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    (mulGraph μ f).Nonempty := by
  refine ⟨((0 : Lp ℂ 2 μ), (0 : Lp ℂ 2 μ)), ?_⟩
  have h0 : ∀ᵐ x ∂μ, ((0 : Lp ℂ 2 μ) : X → ℂ) x = 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx]
    rfl
  show ∀ᵐ x ∂μ, ((0 : Lp ℂ 2 μ) : X → ℂ) x = f x * ((0 : Lp ℂ 2 μ) : X → ℂ) x
  filter_upwards [h0] with x hx
  rw [hx, mul_zero]

lemma infDist_transfer {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U : E ≃ₗᵢ[ℂ] F) (A : Set (E × E)) (B : Set (F × F))
    (hAB : ∀ u v, (u, v) ∈ A ↔ (U u, U v) ∈ B) (p : E × E) :
    Metric.infDist p A = Metric.infDist (U p.1, U p.2) B := by
  let Φ : E × E → F × F := fun p => (U p.1, U p.2)
  have hΦ : Isometry Φ := Isometry.of_dist_eq fun p q => by
    simp [Φ, Prod.dist_eq]
  have himg : Φ '' A = B := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨u, v⟩, h, hh⟩
      rw [← hh]
      exact (hAB u v).1 h
    · intro h
      refine ⟨(U.symm x, U.symm y), (hAB _ _).2 (by simpa using h), by simp [Φ]⟩
  rw [← himg]
  exact (Metric.infDist_image hΦ).symm

theorem solution_aux : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → ℂ) (g : Y → ℂ),
    Measurable f → Measurable g →
    ((∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν, ∀ u v,
      (u, v) ∈ mulGraph μ f ↔ (U u, U v) ∈ mulGraph ν g) ↔
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)),
      ∀ (s : Finset ι) (a c : ι → ℂ),
        Metric.infDist (∑ i ∈ s, a i • e i, ∑ i ∈ s, c i • e i) (mulGraph μ f) =
        Metric.infDist (∑ i ∈ s, a i • b i, ∑ i ∈ s, c i • b i) (mulGraph ν g)) := by
  intro X Y _ _ μ ν f g _ _
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
    classical
    let b : HilbertBasis w ℂ (Lp ℂ 2 ν) := HilbertBasis.ofRepr (U.symm.trans e.repr)
    have hb : ∀ i, b i = U (e i) := by
      intro i
      rw [← b.repr_symm_single, ← e.repr_symm_single]
      rfl
    refine ⟨w, e, b, ?_⟩
    intro s a c
    rw [infDist_transfer U _ _ hU]
    simp [map_sum, hb]
  · rintro ⟨ι, e, b, h⟩
    classical
    let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := e.repr.trans b.repr.symm
    have hUe : ∀ i, U (e i) = b i := by
      intro i
      simp [U, HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
    have hdense : Dense ((Submodule.span ℂ (Set.range e) : Set (Lp ℂ 2 μ))) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top]
      exact e.dense_span
    have hcont1 : Continuous fun p : Lp ℂ 2 μ × Lp ℂ 2 μ =>
        Metric.infDist p (mulGraph μ f) := Metric.continuous_infDist_pt _
    have hcont2 : Continuous fun p : Lp ℂ 2 μ × Lp ℂ 2 μ =>
        Metric.infDist (U p.1, U p.2) (mulGraph ν g) :=
      (Metric.continuous_infDist_pt _).comp
        ((U.continuous.comp continuous_fst).prodMk (U.continuous.comp continuous_snd))
    have heq := Continuous.ext_on (hdense.prod hdense) hcont1 hcont2 (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c1, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
      obtain ⟨c2, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
      have hh := h (c1.support ∪ c2.support) c1 c2
      have e1 : (c1.sum fun i a => a • e i) = ∑ i ∈ c1.support ∪ c2.support, c1 i • e i :=
        Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun i _ => zero_smul _ _)
      have e2 : (c2.sum fun i a => a • e i) = ∑ i ∈ c1.support ∪ c2.support, c2 i • e i :=
        Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun i _ => zero_smul _ _)
      show Metric.infDist _ _ = Metric.infDist _ _
      simp only [e1, e2, map_sum, map_smul, hUe]
      exact hh)
    refine ⟨U, fun u v => ?_⟩
    rw [(graph_closed μ f).mem_iff_infDist_zero (graph_nonempty μ f),
      (graph_closed ν g).mem_iff_infDist_zero (graph_nonempty ν g)]
    have := congrFun heq (u, v)
    simp only at this
    rw [this]

end OMAProof301068

theorem OMA.solution : type_of% @OMA.S_mo_301068.main := OMAProof301068.solution_aux
