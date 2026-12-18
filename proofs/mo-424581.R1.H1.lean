import OMAReductions.R_mo_424581_R1

-- Credit: @bigdegenenergy
open MeasureTheory TopologicalSpace
open OMA.S_mo_424581 (IsUniversallyMeasurable)

private theorem compact_metrizable_polish (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] : PolishSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  have : CompleteSpace X := complete_of_compact
  have : SecondCountableTopology X := EMetric.secondCountable_of_sigmaCompact X
  exact PolishSpace.mk

-- Finite pushforwards to the compact metrizable target are regular.
private theorem universal_preimage_of_measurable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {f : Y → X} (hf : Measurable f) {s : Set X}
    (hs : IsUniversallyMeasurable s) : IsUniversallyMeasurable (f ⁻¹' s) := by
  intro μ hμ _
  have : IsFiniteMeasure (μ.map f) := μ.isFiniteMeasure_map f
  exact (hs (μ.map f) inferInstance
    (Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _)).preimage
      (hf.quasiMeasurePreserving μ)

private theorem uncountable_compact_metrizable_equiv {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (hX : ¬ Countable X) (hY : ¬ Countable Y) :
    ∃ φ : X ≃ Y, ∀ M : Set X,
      IsUniversallyMeasurable M ↔ IsUniversallyMeasurable (φ '' M) := by
  have : PolishSpace X := compact_metrizable_polish X
  have : PolishSpace Y := compact_metrizable_polish Y
  let e : X ≃ᵐ Y := PolishSpace.measurableEquivOfNotCountable hX hY
  refine ⟨e.toEquiv, fun M => ⟨?_, ?_⟩⟩
  · intro hM
    rw [e.toEquiv.image_eq_preimage_symm]
    exact universal_preimage_of_measurable e.symm.measurable hM
  · intro hM
    have h := universal_preimage_of_measurable e.measurable hM
    change IsUniversallyMeasurable (e.toEquiv ⁻¹' (e.toEquiv '' M)) at h
    rwa [Equiv.preimage_image] at h

theorem OMA.solution : OMA.R_mo_424581_R1.H1 := by
  unfold OMA.R_mo_424581_R1.H1
  intros
  exact uncountable_compact_metrizable_equiv (by assumption) (by assumption)
