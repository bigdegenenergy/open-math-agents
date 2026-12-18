import OMAReductions.R_mo_37380_R1
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Credit: @bigdegenenergy -/

open Topology Set Filter

private theorem closedBallPreimageBasis {X E : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {f : X → E} (hf : IsEmbedding f) (x : X) :
    (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (fun r => f ⁻¹' Metric.closedBall (f x) r) := by
  rw [hf.isInducing.nhds_eq_comap x]
  exact Metric.nhds_basis_closedBall.comap f

private theorem convexBallPreimageContractible {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : IsEmbedding f)
    (hc : Convex ℝ (range f)) (x : X) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace (f ⁻¹' Metric.closedBall (f x) r) := by
  let B := Metric.closedBall (f x) r
  have hB : f x ∈ B := Metric.mem_closedBall_self hr.le
  have hC : ContractibleSpace (range f ∩ B : Set E) :=
    (hc.inter (convex_closedBall (f x) r)).contractibleSpace
      ⟨f x, mem_range_self x, hB⟩
  let e := (hf.homeomorphImage (f ⁻¹' B)).trans
    (Homeomorph.setCongr (image_preimage_eq_range_inter (f := f) (t := B)))
  exact e.contractibleSpace_iff.mpr hC

private theorem convexRangeStronglyLocallyContractible {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : IsEmbedding f)
    (hc : Convex ℝ (range f)) : StronglyLocallyContractibleSpace X :=
  StronglyLocallyContractibleSpace.of_bases (closedBallPreimageBasis hf)
    (fun x _ hr => convexBallPreimageContractible hf hc x hr)

theorem OMA.solution : OMA.R_mo_37380_R1.H1 := by
  rintro X _ ⟨n, C, _, hC, ⟨e⟩⟩ x U hU
  let f : X → EuclideanSpace ℝ (Fin n) := Subtype.val ∘ e
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hRange : range f = C := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (e z).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, ?_⟩
      change (e (e.symm ⟨y, hy⟩)).val = y
      rw [e.apply_symm_apply]
  have hConv : Convex ℝ (range f) := hRange.symm ▸ hC
  have hb := closedBallPreimageBasis hf x
  obtain ⟨r, hr, hrU⟩ := hb.mem_iff.mp hU
  let V := f ⁻¹' Metric.closedBall (f x) r
  refine ⟨V, hb.mem_iff.mpr ⟨r, hr, subset_rfl⟩, hrU,
    Metric.isClosed_closedBall.preimage hf.continuous,
    convexBallPreimageContractible hf hConv x hr, ?_⟩
  let g : V → EuclideanSpace ℝ (Fin n) := f ∘ Subtype.val
  have hg : IsEmbedding g := hf.comp IsEmbedding.subtypeVal
  apply convexRangeStronglyLocallyContractible hg
  rw [show range g = f '' V by rw [show g = f ∘ Subtype.val from rfl,
    Set.range_comp, Subtype.range_val]]
  change Convex ℝ (f '' (f ⁻¹' Metric.closedBall (f x) r))
  rw [image_preimage_eq_range_inter]
  exact hConv.inter (convex_closedBall (f x) r)
