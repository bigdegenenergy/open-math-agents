import OMAStatements.S_mo_339934

open OMA.S_mo_339934
open MeasureTheory MeasureTheory.Measure Set Metric

namespace OMA.P_mo_339934

abbrev E := C(Set.Icc (0 : ℝ) 1, ℝ)

noncomputable def f (r : ℝ) (n : ℕ) : E :=
  ⟨fun x => r / 2 * min 1 ((2 : ℝ)^n * x.1), by fun_prop⟩

theorem f_bound (r : ℝ) (hr : 0 < r) (n : ℕ) : ‖f r n‖ ≤ r / 2 := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖r / 2 * min 1 ((2 : ℝ)^n * x.1)‖ ≤ r / 2
  have hx : 0 ≤ x.1 := x.2.1
  have hmin : 0 ≤ min (1 : ℝ) (2^n * x.1) := le_min (by norm_num) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := min_le_left (1 : ℝ) (2^n * x.1)
  nlinarith

theorem f_sep (r : ℝ) (hr : 0 < r) {i j : ℕ} (hij : i < j) :
    r / 4 ≤ dist (f r i) (f r j) := by
  have hp : (0 : ℝ) < 2^j := by positivity
  have hp1 : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  let x : Set.Icc (0 : ℝ) 1 := ⟨1 / (2 : ℝ)^j,
    ⟨by positivity, (div_le_iff₀ hp).2 (by simpa using hp1)⟩⟩
  have hj : (2 : ℝ)^j * x.1 = 1 := by
    change (2 : ℝ)^j * (1 / (2 : ℝ)^j) = 1
    field_simp
  have hi : (2 : ℝ)^i * x.1 ≤ 1 / 2 := by
    change (2 : ℝ)^i * (1 / (2 : ℝ)^j) ≤ 1 / 2
    rw [mul_one_div, div_le_iff₀ hp]
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show i + 1 ≤ j by omega)
    rw [pow_succ] at h
    linarith
  have h1 : f r j x = r / 2 := by
    change r / 2 * min 1 ((2 : ℝ)^j * x.1) = _
    rw [hj, min_self, mul_one]
  have h2 : f r i x ≤ r / 4 := by
    change r / 2 * min 1 ((2 : ℝ)^i * x.1) ≤ _
    have h := (min_le_right (1 : ℝ) ((2 : ℝ)^i * x.1)).trans hi
    nlinarith
  have h := ContinuousMap.dist_apply_le_dist (f := f r i) (g := f r j) x
  rw [Real.dist_eq, h1, abs_of_nonpos (by linarith)] at h
  linarith

end OMA.P_mo_339934

open OMA.P_mo_339934

theorem OMA.solution : type_of% @OMA.S_mo_339934.main := by
  classical
  intro m hm μ hi hf
  letI := m
  letI := hm
  letI := hi
  letI := hf
  by_contra hn
  letI : NeZero μ := ⟨hn⟩
  haveI : MeasureTheory.Measure.InnerRegular μ := inferInstance
  haveI : IsOpenPosMeasure μ := inferInstance
  obtain ⟨s, hs0, hso, hsfin⟩ := μ.exists_isOpen_measure_lt_top (0 : E)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hso 0 hs0
  have hfin : μ (ball (0 : E) r) < ⊤ := (measure_mono hsub).trans_lt hsfin
  let B : ℕ → Set E := fun n => ball (f r n) (r / 10)
  have heq (n : ℕ) : μ (B n) = μ (ball (0 : E) (r / 10)) := by
    have hh : ball (0 : E) (r / 10) = (f r n + ·) ⁻¹' B n := by
      ext z
      simp [B, Metric.mem_ball, dist_eq_norm]
    rw [hh, measure_preimage_add]
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [f_sep r hr h]
    · rw [dist_comm]
      linarith [f_sep r hr h]
  have hsub' : (⋃ n, B n) ⊆ ball (0 : E) r := by
    intro z hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    have hz' : dist z (f r n) < r / 10 := hn
    have hb := f_bound r hr n
    have ht := dist_triangle z (f r n) (0 : E)
    simp only [dist_zero_right] at ht
    change dist z 0 < r
    rw [dist_zero_right]
    linarith
  have hpos : μ (ball (0 : E) (r / 10)) ≠ 0 :=
    (measure_ball_pos μ (0 : E) (by positivity)).ne'
  apply (ne_of_lt hfin)
  calc
    μ (ball (0 : E) r) = ⊤ := top_le_iff.mp (calc
      ⊤ = ∑' _ : ℕ, μ (ball (0 : E) (r / 10)) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero hpos).symm
      _ = ∑' n : ℕ, μ (B n) := by simp_rw [heq]
      _ = μ (⋃ n, B n) := (measure_iUnion hdis (fun _ => isOpen_ball.measurableSet)).symm
      _ ≤ μ (ball (0 : E) r) := measure_mono hsub')
