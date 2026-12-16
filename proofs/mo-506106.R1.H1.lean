import OMAReductions.R_mo_506106_R1
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactness.Paracompact

open Set Topology Metric

-- Credit: @bigdegenenergy.

/-- Use a locally finite family from the basis of chart balls. The chart sends
    each nonempty finite intersection to a bounded open convex set. -/
theorem OMA.solution : OMA.R_mo_506106_R1.H1 := by
  classical
  intro n M _ f hf
  let E := Fin n → ℝ
  let : LocallyCompactSpace M := hf.locallyCompactSpace
  let : SecondCountableTopology M := hf.isEmbedding.secondCountableTopology
  let : T2Space M := hf.isEmbedding.t2Space
  let : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hbasis (x : M) : (𝓝 x).HasBasis
      (fun r : ℝ => 0 < r ∧ ball (f x) r ⊆ range f)
      (fun r => f ⁻¹' ball (f x) r) := by
    rw [hf.isEmbedding.isInducing.nhds_eq_comap x]
    exact (nhds_basis_ball.restrict_subset
      (hf.isOpen_range.mem_nhds (mem_range_self x))).comap f
  obtain ⟨ι, c, r, hr, hcover, hlocal⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hbasis
  let B (i : ι) : Set E := ball (f (c i)) (r i)
  let V (i : ι) : Set M := f ⁻¹' B i
  let C := range V
  have hrep (U : C) : ∃ i, V i = (U : Set M) := U.property
  choose rep hrep using hrep
  refine ⟨C, ?_, ?_, hlocal.on_range, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact isOpen_ball.preimage hf.continuous
  · intro x
    have hx : x ∈ ⋃ i, V i := hcover.symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨V i, mem_range_self i, hi⟩
  · intro F hF
    let A : Set E := ⋂ U ∈ F, B (rep U)
    have hpre : {x : M | ∀ U ∈ F, x ∈ (U : Set M)} = f ⁻¹' A := by
      ext x
      simp only [A, mem_ofPred_eq, mem_preimage, mem_iInter]
      exact forall₂_congr fun U _ => by rw [← hrep U]; rfl
    dsimp only
    rw [hpre]
    rintro ⟨x, hx⟩
    obtain ⟨U, hU⟩ := hF
    have hsub : A ⊆ B (rep U) := by
      intro y hy
      exact mem_iInter.mp (mem_iInter.mp hy U) hU
    have hrange : A ⊆ range f := hsub.trans (hr (rep U)).2
    have hopen : IsOpen A := isOpen_biInter_finset fun _ _ => isOpen_ball
    have hconv : Convex ℝ A := convex_iInter fun _ => convex_iInter fun _ => convex_ball ..
    have hne : (interior A).Nonempty := hopen.interior_eq.symm ▸ ⟨f x, hx⟩
    obtain ⟨g, hg, _, _⟩ :=
      exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne
        (isBounded_ball.subset hsub)
    rw [hopen.interior_eq] at hg
    exact ⟨(hf.isEmbedding.homeomorphOfSubsetRange hrange).trans
      ((g.isEmbedding.homeomorphImage A).trans
        ((Homeomorph.setCongr hg).trans (Homeomorph.unitBall (E := E)).symm))⟩
