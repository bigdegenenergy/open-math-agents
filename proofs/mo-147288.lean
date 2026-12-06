import OMAStatements.S_mo_147288

open OMA.S_mo_147288
open MeasureTheory Set
open scoped BigOperators

namespace OMA.P_mo_147288

lemma cis_norm (u : ℝ) : ‖cis u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I u

lemma cis_diff (u v : ℝ) : ‖cis u - cis v‖ ≤ ‖u - v‖ := by
  have h : cis u = cis (u - v) * cis v := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← sub_one_mul, norm_mul, cis_norm, mul_one]
  unfold cis
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma wave_norm (k x : Point) : ‖wave k x‖ = 1 :=
  cis_norm _

lemma wave_diff (k x y : Point) :
    ‖wave k x - wave k y‖ ≤ 2 * Real.pi * ‖k‖ * ‖x - y‖ := by
  unfold wave
  apply (cis_diff _ _).trans
  rw [← mul_sub, ← inner_sub_right, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ (2 * Real.pi) * (‖k‖ * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) k (x - y)) (by positivity)
    _ = _ := by ring

lemma point_bound (k x y : Point) (a b : ℂ) (r e : ℝ)
    (hr : ‖x - y‖ ≤ r) (he : ‖a - b‖ ≤ e) :
    ‖a * wave k x - b * wave k y‖ ≤ e + ‖b‖ * (2 * Real.pi * ‖k‖ * r) := by
  have h : a * wave k x - b * wave k y =
      (a - b) * wave k x + b * (wave k x - wave k y) := by ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, wave_norm, mul_one]
  apply add_le_add he
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (wave_diff k x y).trans (mul_le_mul_of_nonneg_left hr (by positivity))

end OMA.P_mo_147288

open OMA.P_mo_147288

theorem OMA.solution : type_of% @OMA.S_mo_147288.main := by
  intro n cells inst nodes samples radius err f k value tolerance hcover hint hdata hcompute
  have hcell (i : Fin n) :
      ‖(∫ x, f x * wave k x ∂cells i) -
          (cells i).real univ • (samples i * wave k (nodes i))‖ ≤
        (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) * (cells i).real univ := by
    rw [← integral_const, ← integral_sub (hint i) (integrable_const _)]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hdata i] with x hx
    exact point_bound k x (nodes i) (f x) (samples i) (radius i) (err i) hx.1 hx.2
  have hfield : ‖field f k - rule cells nodes samples k‖ ≤
      ∑ i, (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) * (cells i).real univ := by
    rw [field, hcover, integral_finsetSum_measure (fun i _ => hint i),
      rule, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hcell i))
  calc
    ‖field f k - value‖ =
        ‖(field f k - rule cells nodes samples k) + (rule cells nodes samples k - value)‖ := by
          congr 1
          abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hfield hcompute
