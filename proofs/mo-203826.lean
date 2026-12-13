import OMAStatements.S_mo_203826
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open OMA.S_mo_203826
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_203826.main := by
  constructor
  · intro α _ μ f hf φ M hφ hb hlim
    let C := max M 0
    let tail (k : ℕ) (x : α) := max (|f x| - (k : ℝ)) 0
    have htail (k : ℕ) : ∀ x, 0 ≤ tail k x ∧ tail k x ≤ |f x| := by
      intro x
      exact ⟨le_max_right _ _, max_le (sub_le_self _ (Nat.cast_nonneg _)) (abs_nonneg _)⟩
    have hm (k : ℕ) : AEStronglyMeasurable (tail k) μ := by
      have hcont : Continuous (fun t : ℝ => max (t - (k : ℝ)) 0) :=
        (continuous_id.sub continuous_const).max continuous_const
      exact hcont.comp_aestronglyMeasurable hf.abs.aestronglyMeasurable
    have hi (k : ℕ) : Integrable (tail k) μ := by
      refine hf.abs.mono_nonneg (hm k) (Eventually.of_forall fun x => (htail k x).1)
        (Eventually.of_forall fun x => (htail k x).2)
    have ht : Tendsto (fun k => ∫ x, tail k x ∂μ) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
        (fun x => |f x|) hm hf.abs
        (fun k => Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (htail k x).1] using (htail k x).2) ?_
      · simpa using h
      · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
        obtain ⟨k, hk⟩ := exists_nat_ge |f x|
        filter_upwards [eventually_ge_atTop k] with n hn
        exact (max_eq_right (sub_nonpos.mpr (hk.trans (Nat.cast_le.mpr hn)))).symm
    have hbound (k n : ℕ) :
        |∫ x, f x * φ n x ∂μ| ≤
          (k : ℝ) * (∫ x, |φ n x| ∂μ) + C * (∫ x, tail k x ∂μ) := by
      have h₁ : Integrable (fun x => (k : ℝ) * |φ n x|) μ :=
        (hφ n).abs.const_mul _
      have h₂ : Integrable (fun x => C * tail k x) μ := (hi k).const_mul _
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (f := fun x => f x * φ n x) (h₁.add h₂) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hf' : |f x| ≤ (k : ℝ) + tail k x := by
        have := le_max_left (|f x| - (k : ℝ)) 0
        change |f x| - (k : ℝ) ≤ tail k x at this
        linarith
      calc
        |f x| * |φ n x| ≤ ((k : ℝ) + tail k x) * |φ n x| :=
          mul_le_mul_of_nonneg_right hf' (abs_nonneg _)
        _ = (k : ℝ) * |φ n x| + |φ n x| * tail k x := by ring
        _ ≤ _ := add_le_add_right
          (mul_le_mul_of_nonneg_right ((hb n x).trans (le_max_left _ _)) (htail k x).1) _
    have hab (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, |∫ x, f x * φ n x ∂μ| < ε := by
      have hCt : Tendsto (fun k => C * (∫ x, tail k x ∂μ)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C)).mul ht
      obtain ⟨k, hk⟩ := ((tendsto_order.mp hCt).2 (ε / 2) (by linarith)).exists
      have hkl : Tendsto (fun n => (k : ℝ) * (∫ x, |φ n x| ∂μ)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (k : ℝ))).mul hlim
      filter_upwards [(tendsto_order.mp hkl).2 (ε / 2) (by linarith)] with n hn
      linarith [hbound k n]
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb'
      filter_upwards [hab (-b) (by linarith)] with n hn
      linarith [neg_le_abs (∫ x, f x * φ n x ∂μ)]
    · intro b hb'
      filter_upwards [hab b hb'] with n hn
      exact (le_abs_self _).trans_lt hn
  · let φ (n : ℕ) (x : ℝ) := max (1 - ((n : ℝ) + 1) * |x|) 0
    have hc (n : ℕ) : Continuous (φ n) := by
      exact (continuous_const.sub (continuous_const.mul continuous_abs)).max continuous_const
    have hn (n : ℕ) (x : ℝ) : 0 ≤ φ n x := le_max_right _ _
    have hb (n : ℕ) (x : ℝ) : |φ n x| ≤ 1 := by
      rw [abs_of_nonneg (hn n x)]
      exact max_le (sub_le_self _ (mul_nonneg (by positivity) (abs_nonneg _))) zero_le_one
    have hz (n : ℕ) (x : ℝ) (hx : 1 ≤ ((n : ℝ) + 1) * |x|) : φ n x = 0 :=
      max_eq_right (sub_nonpos.mpr hx)
    let s := Set.Icc (-1 : ℝ) 1
    have hs : MeasurableSet s := measurableSet_Icc
    have hout (n : ℕ) (x : ℝ) (hx : x ∉ s) : φ n x = 0 := by
      have hax : 1 ≤ |x| := by
        by_contra h
        exact hx ⟨(abs_lt.mp (lt_of_not_ge h)).1.le, (abs_lt.mp (lt_of_not_ge h)).2.le⟩
      exact hz n x (by nlinarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x])
    let g := s.indicator (fun _ => (1 : ℝ))
    have hg : Integrable g volume := by
      apply (integrable_indicator_iff hs).mpr
      exact integrableOn_const (by simp [s, Real.volume_Icc])
    have hdom (n : ℕ) (x : ℝ) : ‖φ n x‖ ≤ g x := by
      by_cases hx : x ∈ s
      · simpa only [g, Set.indicator_of_mem hx, Real.norm_eq_abs] using hb n x
      · simp [g, Set.indicator_of_notMem hx, hout n x hx]
    have hi (n : ℕ) : Integrable (φ n) volume :=
      hg.mono' (hc n).aestronglyMeasurable (Eventually.of_forall (hdom n))
    refine ⟨φ, hc, hi, hout, hb, ?_, ?_⟩
    · intro n
      simp [φ]
    · simp_rw [abs_of_nonneg (hn _ _)]
      have h := tendsto_integral_of_dominated_convergence (μ := volume) (f := fun _ => 0)
        g (fun n => (hi n).aestronglyMeasurable) hg
        (fun n => Eventually.of_forall (hdom n)) ?_
      · simpa using h
      · have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
          rw [ae_iff]
          simpa using (measure_singleton (μ := volume) (0 : ℝ))
        filter_upwards [hae] with x hx
        have hxpos : 0 < |x| := abs_pos.mpr hx
        obtain ⟨k, hk⟩ := exists_nat_ge (1 / |x|)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k] with n hn'
        apply (hz n x _).symm
        apply (div_le_iff₀ hxpos).mp
        have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn'
        linarith
