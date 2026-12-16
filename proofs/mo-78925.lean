import OMAStatements.S_mo_78925

open OMA.S_mo_78925
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace OMA.P_mo_78925

noncomputable section

def decay (τ : ℝ) (n : ℕ) : ℝ :=
  exp (-(((n : ℝ) + 1) ^ 2) * τ)

def spatialTerm (τ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  decay τ n * sin (((n : ℝ) + 1) * (π / 2)) * sin (((n : ℝ) + 1) * y)

def mass (τ : ℝ) : ℝ := ∫ y in 0..π, kernel π τ (π / 2) y

lemma decay_pos (τ : ℝ) (n : ℕ) : 0 < decay τ n := exp_pos _

lemma decay_summable {τ : ℝ} (hτ : 0 < τ) : Summable (decay τ) := by
  apply (summable_geometric_of_lt_one (exp_pos (-τ)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hτ))).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (decay_pos τ n).le, ← exp_nat_mul]
  unfold decay
  apply exp_le_exp.mpr
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  calc
    -(((n : ℝ) + 1) ^ 2) * τ ≤ -(n : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (neg_le_neg hs) hτ.le
    _ = (n : ℝ) * -τ := by ring

lemma norm_spatialTerm_le (τ : ℝ) (n : ℕ) (y : ℝ) :
    ‖spatialTerm τ n y‖ ≤ decay τ n := by
  rw [spatialTerm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (decay_pos τ n)]
  calc
    decay τ n * |sin (((n : ℝ) + 1) * (π / 2))| * |sin (((n : ℝ) + 1) * y)| ≤
        decay τ n * 1 * 1 := by
          have hd := (decay_pos τ n).le
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (abs_sin_le_one _) hd
          · exact abs_sin_le_one _
          · exact abs_nonneg _
          · exact mul_nonneg hd zero_le_one
    _ = decay τ n := by ring

lemma mass_as_integral_series {τ : ℝ} (hτ : 0 < τ) :
    mass τ = (2 / π) * ∑' n : ℕ, (∫ y in 0..π, spatialTerm τ n y) := by
  have hCont (n : ℕ) : Continuous (spatialTerm τ n) := by
    unfold spatialTerm
    fun_prop
  have hNorm : Summable (fun n : ℕ => ∫ y in Ioc 0 π, ‖spatialTerm τ n y‖) := by
    apply ((decay_summable hτ).mul_left π).of_norm_bounded
    intro n
    rw [← intervalIntegral.integral_of_le pi_pos.le, Real.norm_of_nonneg]
    · simpa [mul_comm] using
        (intervalIntegral.integral_mono_on (μ := volume) pi_pos.le
          ((hCont n).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          (fun y _ => norm_spatialTerm_le τ n y))
    · exact intervalIntegral.integral_nonneg pi_pos.le (fun _ _ => norm_nonneg _)
  unfold mass kernel
  simp only [if_pos hτ, div_self pi_ne_zero, mul_one]
  change (∫ y in 0..π, (2 / π) * ∑' n : ℕ, spatialTerm τ n y) = _
  rw [intervalIntegral.integral_const_mul]
  congr 1
  simp only [intervalIntegral.integral_of_le pi_pos.le]
  exact (integral_tsum_of_summable_integral_norm
    (fun n => ((hCont n).intervalIntegrable 0 π).1) hNorm).symm

lemma integral_spatialTerm (τ : ℝ) (n : ℕ) :
    (∫ y in 0..π, spatialTerm τ n y) =
      decay τ n * sin (((n : ℝ) + 1) * (π / 2)) *
        ((((n : ℝ) + 1)⁻¹) * (1 - cos (((n : ℝ) + 1) * π))) := by
  unfold spatialTerm
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left sin (by positivity)]
  simp

def amplitude (τ : ℝ) (n : ℕ) : ℝ := decay τ (2 * n) / (2 * (n : ℝ) + 1)

lemma integral_spatialTerm_even (τ : ℝ) (k : ℕ) :
    (∫ y in 0..π, spatialTerm τ (2 * k) y) =
      2 * ((-1 : ℝ) ^ k * amplitude τ k) := by
  rw [integral_spatialTerm]
  push_cast
  rw [show (2 * (k : ℝ) + 1) * (π / 2) = π / 2 + k * π by ring,
    sin_add_nat_mul_pi, sin_pi_div_two, mul_one,
    show (2 * (k : ℝ) + 1) * π = π + (2 * k : ℕ) * π by push_cast; ring,
    cos_add_nat_mul_pi, cos_pi]
  have hsign : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hsign]
  unfold amplitude
  ring

lemma integral_spatialTerm_odd (τ : ℝ) (k : ℕ) :
    (∫ y in 0..π, spatialTerm τ (2 * k + 1) y) = 0 := by
  rw [integral_spatialTerm]
  have hs : ((↑(2 * k + 1) : ℝ) + 1) * (π / 2) = (↑(k + 1) : ℝ) * π := by
    push_cast
    ring
  rw [hs, sin_nat_mul_pi]
  ring

lemma amplitude_summable {τ : ℝ} (hτ : 0 < τ) : Summable (amplitude τ) := by
  apply ((decay_summable hτ).comp_injective (show Function.Injective
    (fun n : ℕ => 2 * n) from fun a b h => by dsimp at h; omega)).of_norm_bounded
  intro n
  have hd : 0 < 2 * (n : ℝ) + 1 := by positivity
  change ‖decay τ (2 * n) / (2 * (n : ℝ) + 1)‖ ≤ decay τ (2 * n)
  rw [Real.norm_of_nonneg (div_nonneg (decay_pos τ (2 * n)).le hd.le)]
  exact (div_le_iff₀ hd).mpr (le_mul_of_one_le_right (decay_pos τ (2 * n)).le (by linarith [Nat.cast_nonneg (α := ℝ) n]))

lemma amplitude_antitone {τ : ℝ} (hτ : 0 < τ) : Antitone (amplitude τ) := by
  intro m n hmn
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hs : (2 * (m : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by gcongr
  have hd : decay τ (2 * n) ≤ decay τ (2 * m) := by
    unfold decay
    push_cast
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) hτ.le)
  unfold amplitude
  exact div_le_div_of_nonneg_right hd (by positivity) |>.trans
    (div_le_div_of_nonneg_left (decay_pos τ (2 * m)).le (by positivity) (by gcongr))

lemma mass_as_alternating {τ : ℝ} (hτ : 0 < τ) :
    mass τ = (4 / π) * ∑' n : ℕ, (-1 : ℝ) ^ n * amplitude τ n := by
  let F : ℕ → ℝ := fun n => ∫ y in 0..π, spatialTerm τ n y
  have hEven (k : ℕ) : F (2 * k) = 2 * ((-1 : ℝ) ^ k * amplitude τ k) :=
    integral_spatialTerm_even τ k
  have hOdd (k : ℕ) : F (2 * k + 1) = 0 := integral_spatialTerm_odd τ k
  have he : Summable (fun k : ℕ => F (2 * k)) := by
    simp only [hEven]
    exact (amplitude_summable hτ).alternating.mul_left 2
  have ho : Summable (fun k : ℕ => F (2 * k + 1)) := by
    simp only [hOdd, summable_zero]
  have hs : (∑' k, F k) = 2 * ∑' n : ℕ, (-1 : ℝ) ^ n * amplitude τ n := by
    calc
      (∑' k, F k) = (∑' k, F (2 * k)) + ∑' k, F (2 * k + 1) :=
        (tsum_even_add_odd (f := F) he ho).symm
      _ = _ := by simp only [hEven, hOdd, tsum_zero, add_zero, tsum_mul_left]
  rw [mass_as_integral_series hτ]
  change (2 / π) * (∑' k, F k) = _
  rw [hs]
  ring

lemma mass_bounds {τ : ℝ} (hτ : 0 < τ) :
    (4 / π) * ((2 / 3) * exp (-τ)) ≤ mass τ ∧ mass τ ≤ 4 / π := by
  have hlim := (amplitude_summable hτ).tendsto_alternating_series_tsum
  have hlo := Antitone.alternating_series_le_tendsto hlim (amplitude_antitone hτ) 1
  have hhi := Antitone.tendsto_le_alternating_series hlim (amplitude_antitone hτ) 0
  have hlo' : exp (-τ) - exp (-9 * τ) / 3 ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * amplitude τ n := by
    norm_num [Finset.sum_range_succ, amplitude, decay, sub_eq_add_neg] at hlo ⊢
    exact hlo
  have hhi' : (∑' n : ℕ, (-1 : ℝ) ^ n * amplitude τ n) ≤ exp (-τ) := by
    simpa [amplitude, decay] using hhi
  have he : exp (-9 * τ) ≤ exp (-τ) := exp_le_exp.mpr (by linarith)
  rw [mass_as_alternating hτ]
  constructor
  · exact mul_le_mul_of_nonneg_left (show (2 / 3) * exp (-τ) ≤ _ by linarith) (by positivity)
  · simpa using mul_le_mul_of_nonneg_left
      (hhi'.trans (exp_le_one_iff.mpr (by linarith))) (show 0 ≤ 4 / π by positivity)

lemma mass_zero : mass 0 = 0 := by simp [mass, kernel]

lemma mass_comparison :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a b : ℝ, 0 ≤ a → 0 < b → b ≤ 1 → ‖mass a‖ ≤ C * ‖mass b‖ := by
  let d : ℝ := (4 / π) * ((2 / 3) * exp (-1))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨(4 / π) / d, by positivity, ?_⟩
  intro a b ha hb hb1
  have hlow : d ≤ mass b := by
    apply le_trans _ (mass_bounds hb).1
    dsimp [d]
    gcongr
  have hupper : ‖mass a‖ ≤ 4 / π := by
    rcases ha.eq_or_lt with ha0 | ha'
    · rw [← ha0, mass_zero, norm_zero]
      positivity
    · rw [Real.norm_of_nonneg (le_trans (by positivity) (mass_bounds ha').1)]
      exact (mass_bounds ha').2
  calc
    ‖mass a‖ ≤ 4 / π := hupper
    _ = (4 / π) / d * d := (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ (4 / π) / d * ‖mass b‖ := by
      rw [Real.norm_of_nonneg (hd.le.trans hlow)]
      gcongr

lemma no_time_density (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, 0 < t → (∫ s in 0..t, f s * mass (t - s)) = 1) : False := by
  obtain ⟨C, hC, hcomp⟩ := mass_comparison
  let g : ℝ → ℝ := fun s => C * ‖f s * mass (1 - s)‖
  have hg : IntervalIntegrable g volume 0 1 :=
    (intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (by rw [hf 1 zero_lt_one]; exact one_ne_zero)).norm.const_mul C
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      1 ≤ ∫ s in 0..t, g s := by
    have hht : IntervalIntegrable g volume 0 t :=
      hg.mono_set (uIcc_subset_uIcc (by simp) (by simpa using ⟨ht.1.le, ht.2.le⟩))
    have h := intervalIntegral.norm_integral_le_of_norm_le ht.1.le
      (f := fun s => f s * mass (t - s)) (g := g)
      (ae_of_all _ fun s hs => by
        simp only [g, norm_mul]
        rw [mul_left_comm C]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact hcomp _ _ (sub_nonneg.mpr hs.2) (sub_pos.mpr (hs.2.trans_lt ht.2))
          (by linarith [hs.1])) hht
    simpa [hf t ht.1] using h
  have hlim : Tendsto (fun t => ∫ s in 0..t, g s) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have hc := intervalIntegral.continuousWithinAt_primitive
      (a := (0 : ℝ)) (b₀ := (0 : ℝ)) (b₁ := (0 : ℝ)) (b₂ := (1 : ℝ))
      (μ := volume) (by simp) (by simpa using hg)
    have hm := hc.mono Ioo_subset_Icc_self
    simpa only [ContinuousWithinAt, intervalIntegral.integral_same] using hm
  have : NeBot (𝓝[Ioo (0 : ℝ) 1] 0) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one)
  have hle := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono (fun t ht => hbound t ht))
  norm_num at hle

end

end OMA.P_mo_78925

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78925.main) := by
  intro h
  obtain ⟨f, hf⟩ := h π pi_pos (π / 2) (by positivity) (by linarith [pi_pos])
  apply OMA.P_mo_78925.no_time_density f
  intro t ht
  simpa only [OMA.P_mo_78925.mass, ← intervalIntegral.integral_const_mul] using hf t ht
