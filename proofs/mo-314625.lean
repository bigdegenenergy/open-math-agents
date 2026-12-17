import OMAStatements.S_mo_314625

open MeasureTheory Set
open OMA.S_mo_314625
open scoped ENNReal OMA.S_mo_314625

namespace OMA.P_mo_314625

local instance : NullSingletonClass leb where
  measure_singleton x := measure_singleton (μ := borelVolume) x

def coordinate (x : Interval) : ℝ := (show BorelInterval from x).1

theorem coordinate_injective : Function.Injective coordinate :=
  fun _ _ h => Subtype.ext h

theorem coordinate_measurable : Measurable coordinate :=
  (measurable_subtype_coe (p := fun x : ℝ => x ∈ Icc (0 : ℝ) 1)).nullMeasurable.measurable'

theorem ae_coordinate_ne (c : ℝ) : ∀ᵐ x ∂leb, coordinate x ≠ c := by
  have hs : ({x : Interval | coordinate x = c} : Set Interval).Subsingleton :=
    fun x hx y hy => coordinate_injective (hx.trans hy.symm)
  exact hs.countable.ae_notMem leb

noncomputable def representative (c : ℝ) (x : Interval) : ℝ :=
  if coordinate x = c then c + 1 else c

theorem representative_ae (c : ℝ) :
    representative c =ᵐ[leb] Function.const Interval c := by
  filter_upwards [ae_coordinate_ne c] with x hx
  simp [representative, hx]

theorem representative_measurable (c : ℝ) : Measurable (representative c) :=
  Measurable.ite (measurableSet_eq_fun coordinate_measurable measurable_const)
    measurable_const measurable_const

theorem interval_isometry : Isometry onInterval := by
  apply AddMonoidHomClass.isometry_of_norm
  intro c
  simpa [onInterval] using
    (Lp.norm_const (p := ∞) (μ := leb) c (by simp : (∞ : ℝ≥0∞) ≠ 0))

theorem interval_mul (c d : ℝ) :
    (onInterval (c * d)).1 = (onInterval c).1 * (onInterval d).1 := by
  change AEEqFun.const Interval (c * d) =
    (AEEqFun.const Interval c : Interval →ₘ[leb] ℝ) * AEEqFun.const Interval d
  exact (AEEqFun.mk_mul_mk _ _ _ _).symm

theorem coordinate_memLp : MemLp coordinate ∞ leb :=
  memLp_of_bounded
    (Filter.Eventually.of_forall fun x : Interval => (show BorelInterval from x).2)
    coordinate_measurable.aestronglyMeasurable ∞

theorem spectrum_surjective : Function.Surjective onSpectrum := by
  intro f
  refine ⟨f PUnit.unit, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_const (p := ∞) (μ := mass) (f PUnit.unit)] with x hx
  exact hx.trans (congrArg (fun s => f s) (Subsingleton.elim PUnit.unit x))

theorem no_equivalence :
    ¬ ∃ e : Lp ℝ ∞ leb ≃ₗ[ℝ] Lp ℝ ∞ mass, ∀ c, e (onInterval c) = onSpectrum c := by
  rintro ⟨e, he⟩
  obtain ⟨c, hc⟩ := spectrum_surjective (e (coordinate_memLp.toLp coordinate))
  have h : onInterval c = coordinate_memLp.toLp coordinate :=
    e.injective ((he c).trans hc)
  have hconst : coordinate =ᵐ[leb] Function.const Interval c := by
    calc
      coordinate =ᵐ[leb] coordinate_memLp.toLp coordinate :=
        coordinate_memLp.coeFn_toLp.symm
      _ =ᵐ[leb] onInterval c := by rw [h]
      _ =ᵐ[leb] Function.const Interval c := Lp.coeFn_const ∞ leb c
  have hfalse : ∀ᵐ _ ∂leb, False := by
    filter_upwards [hconst, ae_coordinate_ne c] with x h₁ h₂
    exact h₂ h₁
  exact hfalse.exists.choose_spec

end OMA.P_mo_314625

open OMA.P_mo_314625

theorem OMA.solution : type_of% @OMA.S_mo_314625.main := by
  refine ⟨interval_isometry, interval_isometry.isClosedEmbedding.isClosed_range, interval_mul,
    ?_, ?_, no_equivalence⟩
  · intro χ
    ext
  · refine ⟨representative, ?_, ?_, ?_⟩
    · intro c
      exact ⟨representative_measurable c, (representative_ae c).trans (Lp.coeFn_const ∞ leb c).symm⟩
    · intro x y hxy
      refine ⟨coordinate x, ?_⟩
      have hy : coordinate y ≠ coordinate x :=
        fun h => hxy (coordinate_injective h.symm)
      simp [representative, hy]
    · intro c
      calc
        (∫ x, representative c x ∂leb) = c := by
          calc
            _ = ∫ _ : Interval, c ∂leb := integral_congr_ae (representative_ae c)
            _ = c := by rw [integral_const, probReal_univ, one_smul]
        _ = ∫ _ : PUnit.{1}, c ∂mass := by
          rw [integral_const, probReal_univ, one_smul]
        _ = ∫ s, (onSpectrum c : PUnit.{1} → ℝ) s ∂mass :=
          (integral_congr_ae (Lp.coeFn_const ∞ mass c)).symm
