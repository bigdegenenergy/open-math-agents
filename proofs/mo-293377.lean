import OMAStatements.S_mo_293377

open OMA.S_mo_293377
open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_293377

lemma integral_mul_eq {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f g x : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (f * g) μ) (hg : Integrable g μ)
    (hx : μ[g | m] =ᵐ[μ] x) :
    (∫ w, (f * g) w ∂μ) = ∫ w, (f * x) w ∂μ := by
  calc
    _ = ∫ w, μ[f * g | m] w ∂μ := (integral_condExp hm).symm
    _ = ∫ w, (f * x) w ∂μ := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hfg hg, hx] with w hw hxw
      simpa only [Pi.mul_apply, hxw] using hw

end OMA.P_mo_293377

theorem OMA.solution : type_of% @OMA.S_mo_293377.main := by
  intro Ω m₀ μ hμ Y hY T hT hY₁ hY₂ h₁ h₂
  let X := T ∘ Y
  let m := (inferInstance : MeasurableSpace (ℝ × ℝ)).comap X
  letI : MeasurableSpace Ω := m₀
  let a : Ω → ℝ := Prod.fst ∘ X
  let b : Ω → ℝ := Prod.snd ∘ X
  let c : Ω → ℝ := Prod.fst ∘ Y
  let d : Ω → ℝ := Prod.snd ∘ Y
  have hX : Measurable[m₀] X := hT.comp hY
  have hm : m ≤ m₀ := hX.comap_le
  have ha : StronglyMeasurable[m] a :=
    (measurable_fst.comp (comap_measurable X)).stronglyMeasurable
  have hb : StronglyMeasurable[m] b :=
    (measurable_snd.comp (comap_measurable X)).stronglyMeasurable
  have hc : MemLp c 2 μ := hY₁
  have hd : MemLp d 2 μ := hY₂
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have ha₂ : MemLp a 2 μ := (memLp_congr_ae h₁).mp (hc.condExp (m := m) htwo)
  have hb₂ : MemLp b 2 μ := (memLp_congr_ae h₂).mp (hd.condExp (m := m) htwo)
  letI : ENNReal.HolderTriple 2 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
  have hab := ha₂.integrable_mul hb₂
  have had := ha₂.integrable_mul hd
  have hbc := hb₂.integrable_mul hc
  have hcd := hc.integrable_mul hd
  have hleft : (∫ w, (a * d) w ∂μ) = ∫ w, (a * b) w ∂μ :=
    OMA.P_mo_293377.integral_mul_eq hm ha had (hd.integrable htwo) h₂
  have hright : (∫ w, (b * c) w ∂μ) = ∫ w, (b * a) w ∂μ :=
    OMA.P_mo_293377.integral_mul_eq hm hb hbc (hc.integrable htwo) h₁
  have hM : StronglyMeasurable (fun z : ℝ × ℝ => z.1 * z.2) :=
    (measurable_fst.mul measurable_snd).stronglyMeasurable
  change (∫ w, ((a - c) * (b - d)) w ∂μ) =
    (∫ y, y.1 * y.2 ∂Measure.map Y μ) - (∫ x, x.1 * x.2 ∂Measure.map X μ)
  rw [integral_map_of_stronglyMeasurable hY hM, integral_map_of_stronglyMeasurable hX hM]
  change _ = (∫ w, (c * d) w ∂μ) - (∫ w, (a * b) w ∂μ)
  calc
    _ = ∫ w, (a * b) w - (a * d) w - (b * c) w + (c * d) w ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
        ring
    _ = _ := by
      have hadd := integral_add ((hab.sub had).sub hbc) hcd
      have hsub₁ := integral_sub (hab.sub had) hbc
      have hsub₂ := integral_sub hab had
      simp only [Pi.sub_apply] at hadd hsub₁ hsub₂
      rw [hadd, hsub₁, hsub₂, hleft, hright, mul_comm b a]
      ring
