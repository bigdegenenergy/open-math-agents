import OMAStatements.S_mo_69592
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open OMA.S_mo_69592 MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped ENNReal Topology Function

namespace OMA.P_mo_69592

noncomputable def avg (f : Polynomial ℤ) (p : ℕ) (hp : p.Prime) : ℝ :=
  letI : Fact p.Prime := ⟨hp⟩
  letI := borel ℤ_[p]
  letI : BorelSpace ℤ_[p] := ⟨rfl⟩
  ∫ x : ℤ_[p], Polynomial.aeval ‖x‖ f ∂addHaarMeasure (⊤ : PositiveCompacts ℤ_[p])

lemma avg_eq (f : Polynomial ℤ) (p : ℕ) [hp : Fact p.Prime]
    [m : MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    (∫ x : ℤ_[p], Polynomial.aeval ‖x‖ f ∂μ) = avg f p hp.out := by
  have hm : m = borel ℤ_[p] := BorelSpace.measurable_eq
  subst m
  letI := borel ℤ_[p]
  have hμ : addHaarMeasure (⊤ : PositiveCompacts ℤ_[p]) = μ :=
    (addHaarMeasure_eq_iff _ μ).2 (measure_univ (μ := μ))
  simp only [avg, hμ]

variable {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
  (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

lemma scale (g : ℤ_[p] → ℝ) :
    (∫ x in {x : ℤ_[p] | ‖x‖ < 1}, g x ∂μ) =
      (p : ℝ)⁻¹ * ∫ x, g ((p : ℤ_[p]) * x) ∂μ := by
  let B := {x : ℤ_[p] | ‖x‖ < 1}
  let M := fun x : ℤ_[p] => (p : ℤ_[p]) * x
  have hB : MeasurableSet B := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hr : range M = B := by
    ext x
    change (∃ y : ℤ_[p], (p : ℤ_[p]) * y = x) ↔ ‖x‖ < 1
    simpa only [dvd_def, eq_comm (a := x)] using (PadicInt.norm_lt_one_iff_dvd x).symm
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hM : MeasurableEmbedding M :=
    (continuous_const.mul continuous_id).isClosedEmbedding
      (fun _ _ h => mul_left_cancel₀ hp0 h) |>.measurableEmbedding
  have hz (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ x ∈ B := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    exact (PadicInt.norm_lt_one_iff_dvd x).symm
  let F (a : ZMod p) := {x : ℤ_[p] | PadicInt.toZMod x = a}
  have hF (a : ZMod p) : F a = (fun x : ℤ_[p] => -(a.val : ℤ_[p]) + x) ⁻¹' B := by
    ext x
    change PadicInt.toZMod x = a ↔ -(a.val : ℤ_[p]) + x ∈ B
    rw [← hz, map_add, map_neg, map_natCast, ZMod.natCast_zmod_val, neg_add_eq_zero]
    exact eq_comm
  have hu : (⋃ a, F a) = univ := by ext x; simp [F]
  have hd : Pairwise (Disjoint on F) := by
    intro a b hab
    exact disjoint_left.mpr fun x ha hb => hab (ha.symm.trans hb)
  have hsum := measure_iUnion (μ := μ) hd
    (fun a => by rw [hF]; exact hB.preimage (measurable_const.add measurable_id))
  rw [hu, measure_univ] at hsum
  simp only [hF, measure_preimage_add, tsum_fintype,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hmass : (μ B).toReal = (p : ℝ)⁻¹ := by
    have he := congrArg ENNReal.toReal hsum
    simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at he
    rw [inv_eq_one_div, eq_div_iff (by exact_mod_cast hp.out.ne_zero)]
    linarith
  let ν := μ.comap M
  haveI : ν.IsAddLeftInvariant := ⟨fun a => by
    ext s hs
    have hm : Measurable (fun x : ℤ_[p] => a + x) := measurable_const.add measurable_id
    rw [Measure.map_apply hm hs]
    change μ.comap M _ = μ.comap M _
    rw [hM.comap_apply, hM.comap_apply]
    have ht : M '' ((a + ·) ⁻¹' s) = (M a + ·) ⁻¹' (M '' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨a + y, hy, mul_add ..⟩
      · rintro ⟨y, hy, he⟩
        refine ⟨y - a, ?_, ?_⟩
        · simpa [add_comm a] using hy
        · change (p : ℤ_[p]) * y = M a + x at he
          dsimp [M] at *
          rw [mul_sub, he, add_comm, add_sub_cancel_right]
    rw [ht, measure_preimage_add]⟩
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hν := isAddInvariant_eq_smul_of_compactSpace ν μ
  have hc : (addHaarScalarFactor ν μ : ℝ≥0∞) = μ B := by
    have he := congrArg (fun m : Measure ℤ_[p] => m univ) hν
    simpa [ν, hM.comap_apply, hr] using he.symm
  change ν = (addHaarScalarFactor ν μ : ℝ≥0∞) • μ at hν
  change ∫ x, g x ∂μ.restrict B = _
  rw [← hr, ← hM.map_comap, hM.integral_map, ← show ν = μ.comap M from rfl,
    hν, hc, integral_smul_measure, hmass] <;> rfl

lemma quadratic (hp2 : p ≠ 2) :
    (∫ x : ℤ_[p], ‖x ^ 2 - 1‖ ∂μ) = ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  let g (x : ℤ_[p]) := 1 - ‖x‖
  have hn : Integrable (fun x : ℤ_[p] => ‖x‖) μ := continuous_norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : ∫ x, g x ∂μ = 1 - ∫ x : ℤ_[p], ‖x‖ ∂μ := by
    rw [integral_sub (integrable_const _) hn, integral_const]; simp
  have hg : indicator {x : ℤ_[p] | ‖x‖ < 1} g = g := by
    ext x
    by_cases hx : ‖x‖ < 1
    · exact indicator_of_mem (s := {x : ℤ_[p] | ‖x‖ < 1}) (a := x) hx _
    · have hx' : x ∉ {x : ℤ_[p] | ‖x‖ < 1} := hx
      rw [indicator_of_notMem hx']
      dsimp [g]
      linarith [PadicInt.norm_le_one x]
  have hs := scale μ g
  rw [← integral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet, hg, hi] at hs
  simp only [g, norm_mul, PadicInt.norm_p] at hs
  rw [integral_sub (integrable_const _) (hn.const_mul _), integral_const, integral_const_mul] at hs
  simp at hs
  have htwo : ‖(2 : ℤ_[p])‖ = 1 := by
    apply PadicInt.norm_natCast_eq_one_iff.mpr
    apply hp.out.coprime_iff_not_dvd.mpr
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).1 h with h | h
    · exact hp.out.ne_one h
    · exact hp2 h
  have he (x : ℤ_[p]) : ‖x ^ 2 - 1‖ = ‖x - 1‖ + ‖x + 1‖ - 1 := by
    have ha := PadicInt.nonarchimedean (x + 1) (-(x - 1))
    rw [show x + 1 + -(x - 1) = 2 by ring, htwo, norm_neg, le_max_iff] at ha
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, norm_mul]
    rcases ha with ha | ha
    · rw [le_antisymm (PadicInt.norm_le_one _) ha]; ring
    · rw [le_antisymm (PadicInt.norm_le_one _) ha]; ring
  have ht (a : ℤ_[p]) : (∫ x : ℤ_[p], ‖a + x‖ ∂μ) = ∫ x : ℤ_[p], ‖x‖ ∂μ :=
    (measurePreserving_add_left μ a).integral_comp (MeasurableEquiv.addLeft a).measurableEmbedding _
  simp_rw [he, sub_eq_add_neg _ (1 : ℤ_[p]), add_comm _ (-1 : ℤ_[p]), add_comm _ (1 : ℤ_[p])]
  rw [integral_sub, integral_add, ht, ht, integral_const]
  · simp only [probReal_univ, smul_eq_mul, one_mul]
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    field_simp at hs ⊢
    nlinarith
  all_goals first | exact integrable_const _ | exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

end OMA.P_mo_69592

open OMA.P_mo_69592 in
theorem OMA.solution : type_of% @OMA.S_mo_69592.main := by
  classical
  refine ⟨?_, fun p _ hp2 _ _ μ _ _ => quadratic μ hp2, ?_, ?_, by norm_num⟩
  · intro f
    let c : ℝ := (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Polynomial.aeval |x| f
    let R (t : ℝ) := if h : ∃ p : ℕ, p.Prime ∧ (p : ℝ) = t then avg f h.choose h.choose_spec.1 else c
    refine ⟨R, ?_, ?_⟩
    · intro p hp _ _ μ _ _
      rw [avg_eq]
      have h : ∃ q : ℕ, q.Prime ∧ (q : ℝ) = p := ⟨p, hp.out, rfl⟩
      have he : h.choose = p := by exact_mod_cast h.choose_spec.2
      simp only [R, dif_pos h]
      congr
      exact he.symm
    · apply (Filter.tendsto_congr' (f₁ := fun _ : ℝ => c) (f₂ := R) ?_).mp tendsto_const_nhds
      filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
      change c = dite _ _ _
      symm
      apply dif_neg
      rintro ⟨p, hp, rfl⟩
      exact (not_le_of_gt (show (p : ℝ) < 2 from ht)) (by exact_mod_cast hp.two_le)
  · have h : ContinuousAt (fun t : ℝ => (t - 1) / (t + 1)) 1 :=
      (continuous_id.sub continuous_const).continuousAt.div
        (continuous_id.add continuous_const).continuousAt (by norm_num)
    simpa [ContinuousAt] using h
  · have he : (∫ x in (-1 : ℝ)..1, |x ^ 2 - 1|) = ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      change |x ^ 2 - 1| = 1 - x ^ 2
      have h₁ : -1 ≤ x := hx.1
      have h₂ : x ≤ 1 := hx.2
      rw [abs_of_nonpos (show x ^ 2 - 1 ≤ 0 by nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1 + x by linarith)])]
      ring
    rw [he, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    norm_num
