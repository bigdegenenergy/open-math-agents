import OMAReductions.R_mo_481514_R1

/-! Credit: @bigdegenenergy. -/

open MeasureTheory
open OMA.S_mo_481514 (P1 wassersteinOne)
open scoped ENNReal

universe u

section

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def pointMass (x : X) : P1 X :=
  ⟨⟨Measure.dirac x, inferInstance⟩, ⟨x, by
    change (∫⁻ z, edist z x ∂Measure.dirac x) ≠ ⊤
    simp [lintegral_dirac]⟩⟩

private theorem pointMass_cost_lower (x y : X) :
    edist x y ≤ wassersteinOne X (pointMass x) (pointMass y) := by
  unfold wassersteinOne
  refine le_iInf fun γ => le_iInf fun h₁ => le_iInf fun h₂ => ?_
  change (γ : Measure (X × X)).fst = Measure.dirac x at h₁
  change (γ : Measure (X × X)).snd = Measure.dirac y at h₂
  have ha : ∀ᵐ z ∂(γ : Measure (X × X)), z.1 = x := by
    rw [ae_iff]
    change (γ : Measure (X × X)) (Prod.fst ⁻¹' ({x} : Set X)ᶜ) = 0
    rw [← Measure.fst_apply (measurableSet_singleton x).compl, h₁]
    simp
  have hb : ∀ᵐ z ∂(γ : Measure (X × X)), z.2 = y := by
    rw [ae_iff]
    change (γ : Measure (X × X)) (Prod.snd ⁻¹' ({y} : Set X)ᶜ) = 0
    rw [← Measure.snd_apply (measurableSet_singleton y).compl, h₂]
    simp
  have hc : (fun z : X × X => edist z.1 z.2) =ᵐ[(γ : Measure (X × X))]
      (fun _ => edist x y) := by
    filter_upwards [ha, hb] with z hz₁ hz₂
    rw [hz₁, hz₂]
  rw [lintegral_congr_ae hc, lintegral_const, measure_univ, mul_one]

private theorem product_cost_upper {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D)
    (μ ν : P1 X) : wassersteinOne X μ ν ≤ D := by
  let γ : ProbabilityMeasure (X × X) := μ.val.prod ν.val
  have h₁ : (γ : Measure (X × X)).fst = (μ.val : Measure X) := Measure.fst_prod
  have h₂ : (γ : Measure (X × X)).snd = (ν.val : Measure X) := Measure.snd_prod
  calc
    wassersteinOne X μ ν ≤ ∫⁻ z, edist z.1 z.2 ∂(γ : Measure (X × X)) := by
      unfold wassersteinOne
      exact (iInf_le _ γ).trans ((iInf_le _ h₁).trans (iInf_le _ h₂))
    _ ≤ ∫⁻ _, D ∂(γ : Measure (X × X)) := lintegral_mono (fun z => hD z.1 z.2)
    _ = D := by rw [lintegral_const, measure_univ, mul_one]

-- The least uniform upper bound is the length: the product coupling gives
-- the bound, and the two endpoint masses force it to be sharp.
private theorem interval_least_bound {r : ℝ} (hr : 0 ≤ r)
    (f : X ≃ᵢ Set.Icc (0 : ℝ) r) {D : ℝ≥0∞} :
    (∀ μ ν : P1 X, wassersteinOne X μ ν ≤ D) ↔ ENNReal.ofReal r ≤ D := by
  constructor
  · intro h
    let lo : Set.Icc (0 : ℝ) r := ⟨0, le_rfl, hr⟩
    let hi : Set.Icc (0 : ℝ) r := ⟨r, hr, le_rfl⟩
    have hh : edist (f.symm hi) (f.symm lo) = ENNReal.ofReal r := by
      rw [edist_dist, f.symm.dist_eq]
      change ENNReal.ofReal (dist r 0) = ENNReal.ofReal r
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr]
    rw [← hh]
    exact (pointMass_cost_lower (f.symm hi) (f.symm lo)).trans
      (h (pointMass (f.symm hi)) (pointMass (f.symm lo)))
  · intro h μ ν
    refine product_cost_upper (fun x y => le_trans ?_ h) μ ν
    apply (edist_le_ofReal hr).2
    rw [← f.dist_eq x y]
    change dist ((f x : Set.Icc (0 : ℝ) r) : ℝ) (f y : ℝ) ≤ r
    rw [Real.dist_eq, abs_le]
    have hx := (f x).property
    have hy := (f y).property
    exact ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩

end

theorem OMA.solution : OMA.R_mo_481514_R1.H1 := by
  intro X Y _ _ _ _ _ _ r s hr hs f g he
  obtain ⟨e, he⟩ := he
  apply le_antisymm
  · apply (ENNReal.ofReal_le_ofReal_iff hs).1
    apply (interval_least_bound hr f).1
    intro μ ν
    rw [← he μ ν]
    exact (interval_least_bound hs g).2 le_rfl (e μ) (e ν)
  · apply (ENNReal.ofReal_le_ofReal_iff hr).1
    apply (interval_least_bound hs g).1
    intro σ τ
    obtain ⟨μ, rfl⟩ := e.surjective σ
    obtain ⟨ν, rfl⟩ := e.surjective τ
    rw [he μ ν]
    exact (interval_least_bound hr f).2 le_rfl μ ν
