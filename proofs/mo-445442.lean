import OMAStatements.S_mo_445442
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

open OMA.S_mo_445442
open Set Function MeasureTheory TopologicalSpace Filter
open ContDiff

namespace OMA.P_mo_445442

lemma pair_separates {n : ℕ} {f g : Smooth n}
    (h : ∀ φ : Test n, pair f φ = pair g φ) : f = g := by
  apply Subtype.ext
  have hf : Continuous f.val := f.property.continuous
  have hg : Continuous g.val := g.property.continuous
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf hg
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro ψ hs hc
  exact h ⟨ψ, hs, hc⟩

lemma countable_tests {n : ℕ} {F : Type*} [TopologicalSpace F] [SecondCountableTopology F]
    (u : F ≃ Smooth n) (h : ∀ φ, Continuous (fun f => pair (u f) φ)) :
    ∃ φ : ℕ → Test n, Injective (fun (f : F) i => pair (u f) (φ i)) := by
  classical
  let U (ψ : Test n) : Set (F × F) := {p | pair (u p.1) ψ ≠ pair (u p.2) ψ}
  obtain ⟨s, hs, hU⟩ := isOpen_iUnion_countable U fun ψ =>
    isOpen_ne_fun ((h ψ).comp continuous_fst) ((h ψ).comp continuous_snd)
  let z : Test n := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero⟩
  let t := insert z s
  haveI : Countable t := (hs.insert z).to_subtype
  haveI : Nonempty t := ⟨⟨z, mem_insert z s⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat t
  refine ⟨fun i => (e i).val, ?_⟩
  intro f g hfg
  by_contra hne
  have hm : (f, g) ∈ ⋃ ψ, U ψ := by
    by_contra hn
    apply hne
    apply u.injective
    apply pair_separates
    intro ψ
    by_contra hp
    exact hn (mem_iUnion.2 ⟨ψ, hp⟩)
  rw [← hU] at hm
  obtain ⟨ψ, hψ⟩ := mem_iUnion.1 hm
  obtain ⟨hψs, hneψ⟩ := mem_iUnion.1 hψ
  obtain ⟨i, hi⟩ := he ⟨ψ, mem_insert_of_mem z hψs⟩
  exact hneψ (by simpa only [hi] using congrFun hfg i)

end OMA.P_mo_445442

open OMA.P_mo_445442

theorem OMA.solution : type_of% @OMA.S_mo_445442.main := by
  classical
  intro n _ _ F _ _ _ _ u h
  obtain ⟨φ, hφ⟩ := countable_tests u h
  let a (f : F) (i : ℕ) := pair (u f) (φ i)
  let b (T : Ambient n) (i : ℕ) := observe T (φ i)
  have ha : Continuous a := continuous_pi fun i => h (φ i)
  have ea : MeasurableEmbedding a := ha.measurableEmbedding hφ
  have hb : Measurable b := measurable_pi_lambda _ fun i => by
    unfold b observe
    exact (continuous_eval_const _).measurable
  haveI : Nonempty F := ⟨u.symm ⟨fun _ => 0, contDiff_const⟩⟩
  let r : Ambient n → F := ea.invFun ∘ b
  have hr : Measurable r := ea.measurable_invFun.comp hb
  have recovers : ∀ T f, represents T (u f) → r T = f := by
    intro T f hf
    have heq : b T = a f := funext fun i => hf (φ i)
    change ea.invFun (b T) = f
    rw [heq]
    exact ea.leftInverse_invFun f
  refine ⟨r, φ, hr, recovers, ?_, ?_⟩
  · intro A hA
    refine ⟨r ⁻¹' A, hr hA, ?_⟩
    intro T f hf
    change (r T ∈ A ↔ f ∈ A)
    rw [recovers T f hf]
  intro μ hμ
  letI : IsProbabilityMeasure μ := hμ
  constructor
  · intro hreg
    have hrep : ∀ᵐ T ∂μ, represents T (u (r T)) := by
      filter_upwards [hreg] with T hT
      obtain ⟨f, hf⟩ := hT
      have hg : represents T (u (u.symm f)) := by simpa using hf
      rw [recovers T (u.symm f) hg]
      exact hg
    have hmap : (μ.map r).map a = μ.map b := by
      rw [Measure.map_map ea.measurable hr]
      apply Measure.map_congr
      filter_upwards [hrep] with T hT
      exact funext fun i => (hT (φ i)).symm
    refine ⟨μ.isProbabilityMeasure_map hr.aemeasurable, hrep, fun ν => ?_⟩
    change ν.map a = μ.map b ↔ ν = μ.map r
    rw [← hmap]
    exact ea.map_injective.eq_iff
  · intro hinner
    constructor
    · intro hsub
      exact ⟨μ.support, μ.isClosed_support,
        μ.support_mem_ae_of_innerRegularWRT_isCompact_isOpen hinner, hsub⟩
    · rintro ⟨C, hc, hae, hsub⟩
      exact (μ.support_subset_of_isClosed hc hae).trans hsub
