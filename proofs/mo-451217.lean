import OMAStatements.S_mo_451217

open MeasureTheory ProbabilityTheory
open OMA.S_mo_451217
open scoped BigOperators NNReal

namespace OMA.P_mo_451217

lemma measurable_below {m : ℕ} (a : ℝ) : MeasurableSet (below (m := m) a) := by
  have h (k : Fin m) : Measurable (fun x : Fin m → ℝ => partialSum x k) := by
    unfold partialSum
    exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have heq : below (m := m) a = ⋂ k : Fin m, {x | partialSum x k ≤ a} := by
    ext x
    simp [below]
  rw [heq]
  exact MeasurableSet.iInter (fun k => measurableSet_le (h k) measurable_const)

lemma density_nonneg (γ : ℝ≥0) (hγ : γ ≠ 0) (x : ℝ) :
    0 ≤ cauchyPDFReal 0 γ x :=
  (cauchyPDF_pos 0 hγ x).le

lemma integrable_density (m : ℕ) (γ : ℝ≥0) :
    Integrable (fun x : Fin m → ℝ => ∏ i, cauchyPDFReal 0 γ (x i)) volume :=
  Integrable.fintype_prod
    (μ := fun _ : Fin m => (volume : Measure ℝ))
    (fun _ => integrable_cauchyPDFReal 0)

lemma cauchy_pi_density (m : ℕ) (γ : ℝ≥0) (hγ : γ ≠ 0) :
    (Measure.pi fun _ : Fin m => cauchyMeasure 0 γ) =
      (volume : Measure (Fin m → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, cauchyPDFReal 0 γ (x i))) := by
  apply Measure.pi_eq
  intro s hs
  have hset : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hm (i : Fin m) :
      cauchyMeasure 0 γ (s i) = ENNReal.ofReal (∫ x in s i, cauchyPDFReal 0 γ x) := by
    rw [cauchyMeasure_of_scale_ne_zero 0 hγ, withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_cauchyPDFReal 0).restrict
      (ae_of_all _ (density_nonneg γ hγ))).symm
  rw [withDensity_apply _ hset,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_density m γ).restrict
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => density_nonneg γ hγ (x i))]
  change ENNReal.ofReal
      (∫ x, ∏ i, cauchyPDFReal 0 γ (x i)
        ∂((Measure.pi fun _ : Fin m => (volume : Measure ℝ)).restrict (Set.univ.pi s))) = _
  rw [Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun _ : Fin m => cauchyPDFReal 0 γ),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => setIntegral_nonneg (hs i) (fun x _ =>
      density_nonneg γ hγ x))]
  simp only [hm]

end OMA.P_mo_451217

open OMA.P_mo_451217

theorem OMA.solution : type_of% @OMA.S_mo_451217.main := by
  intro Ω _ μ n γ hγ X hX hind hlaw a
  have hne : γ ≠ 0 := ne_of_gt hγ
  let Y : Ω → Fin (n + 1) → ℝ := fun ω i => X i ω
  have hY : Measurable Y := measurable_pi_lambda _ hX
  have hregion : {ω | runningMax (fun i => X i ω) ≤ a} = Y ⁻¹' below a := by
    ext ω
    simp [runningMax, Finset.sup'_le_iff, below, Y]
  have hjoint : μ.map Y = Measure.pi (fun _ : Fin (n + 1) => cauchyMeasure 0 γ) := by
    rw [show μ.map Y = Measure.pi (fun i => μ.map (X i)) from
      hind.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)]
    simp only [hlaw]
  rw [hregion, measureReal_def, ← Measure.map_apply hY (measurable_below a),
    hjoint, cauchy_pi_density _ _ hne, withDensity_apply _ (measurable_below a),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_density (n + 1) γ).restrict
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => density_nonneg γ hne (x i)),
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurable_below a)
      (fun x _ => Finset.prod_nonneg fun i _ => density_nonneg γ hne (x i)))]
