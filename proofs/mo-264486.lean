import OMAStatements.S_mo_264486
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

open OMA.S_mo_264486
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro f _ hf
    exact hf.is_zero_at_infty
  · intro f hcont hzero
    let g : ZeroAtInftyContinuousMap X ℝ := ⟨⟨f, hcont⟩, hzero⟩
    refine ⟨‖g.toBCF‖, fun x => ?_⟩
    have hx : g.toBCF x = f x := rfl
    simpa only [Real.norm_eq_abs, hx] using BoundedContinuousFunction.norm_coe_le_norm g.toBCF x
  · let S : Set (BoundedContinuousFunction X ℝ) := {f | Tendsto f (cocompact X) (𝓝 0)}
    change (0 : BoundedContinuousFunction X ℝ) ∈ S ∧
      (∀ f ∈ S, ∀ g ∈ S, f + g ∈ S) ∧
      (∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) ∧
      (∀ (c : ℝ), ∀ f ∈ S, c • f ∈ S) ∧ IsClosed S
    refine ⟨tendsto_const_nhds, ?_, ?_, ?_, ?_⟩
    · intro f (hf : Tendsto f _ _) g (hg : Tendsto g _ _)
      simpa only [add_zero] using! hf.add hg
    · intro f (hf : Tendsto f _ _) g (hg : Tendsto g _ _)
      simpa only [mul_zero] using! hf.mul hg
    · intro c f (hf : Tendsto f _ _)
      exact hf.const_smul_zero c
    · have hS : S = Set.range (ZeroAtInftyContinuousMap.toBCF :
          ZeroAtInftyContinuousMap X ℝ → BoundedContinuousFunction X ℝ) := by
        ext f
        constructor
        · intro hf
          exact ⟨⟨f.toContinuousMap, hf⟩, rfl⟩
        · rintro ⟨g, rfl⟩
          exact g.zero_at_infty'
      rw [hS]
      exact ZeroAtInftyContinuousMap.isClosed_range_toBCF
