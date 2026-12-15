import OMAStatements.S_mo_365457

open OMA.S_mo_365457

namespace OMA.P_mo_365457

variable {X : Type} [MetricSpace X] {B : Set X}

private theorem inclusion (B : Set X) : Isometry (Subtype.val : B → X) :=
  Isometry.of_dist_eq fun _ _ => rfl

private noncomputable abbrev left (B : Set X) [Nonempty B] : X → Double B :=
  Metric.toGlueL (inclusion B) (inclusion B)

private noncomputable abbrev right (B : Set X) [Nonempty B] : X → Double B :=
  Metric.toGlueR (inclusion B) (inclusion B)

private theorem dist_left [Nonempty B] (x y : X) :
    dist (left B x) (left B y) = dist x y :=
  (Metric.toGlueL_isometry (inclusion B) (inclusion B)).dist_eq x y

private theorem dist_across [Nonempty B] (x y : X) :
    dist (left B x) (right B y) = ⨅ z : B, dist x (z : X) + dist y (z : X) := by
  change (⨅ z : B, dist x (z : X) + dist y (z : X)) + 0 = _
  exact add_zero _

private theorem copies_agree [Nonempty B] {z : X} (hz : z ∈ B) :
    left B z = right B z :=
  congrFun (Metric.toGlue_commute (inclusion B) (inclusion B)) ⟨z, hz⟩

private theorem dist_across_of_between [Nonempty B] {x y z : X} (hz : z ∈ B)
    (h : dist x y = dist x z + dist y z) :
    dist (left B x) (right B y) = dist x y := by
  rw [dist_across]
  apply le_antisymm
  · refine ciInf_le_of_le ⟨0, ?_⟩ (⟨z, hz⟩ : B) h.ge
    rintro _ ⟨w, rfl⟩
    positivity
  · refine le_ciInf fun w => ?_
    rw [dist_comm y (w : X)]
    exact dist_triangle x (w : X) y

private theorem dist_across_self_pos [Nonempty B] (hB : IsClosed B) {x : X} (hx : x ∉ B) :
    0 < dist (right B x) (left B x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl x hx
  rw [dist_comm, dist_across]
  apply hε.trans_le
  refine le_ciInf fun z => ?_
  have hzx : ε ≤ dist (z : X) x := by
    apply le_of_not_gt
    intro hd
    exact (hball (Metric.mem_ball.mpr hd)) z.property
  rw [dist_comm x (z : X)]
  linarith

private theorem angle_flat {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    comparisonAngle k a b (a + b) = Real.pi := by
  have hd : 0 < Real.sinh (k * a) * Real.sinh (k * b) :=
    mul_pos (Real.sinh_pos_iff.mpr (mul_pos hk ha)) (Real.sinh_pos_iff.mpr (mul_pos hk hb))
  unfold comparisonAngle
  rw [mul_add, Real.cosh_add, sub_add_eq_sub_sub, sub_self, zero_sub,
    neg_div, div_self hd.ne', Real.arccos_neg_one]

private theorem angle_equal_sides_pos {k a c : ℝ} (hk : 0 < k) (ha : 0 < a) (hc : 0 < c) :
    0 < comparisonAngle k a a c := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hk ha)
  have hcosh := Real.one_lt_cosh.mpr (mul_pos hk hc).ne'
  rw [comparisonAngle, Real.arccos_pos, div_lt_iff₀ (mul_pos hs hs), one_mul]
  nlinarith [Real.cosh_sq_sub_sinh_sq (k * a)]

private theorem avoids_boundary [Nonempty B] (hB : IsClosed B) {k : ℝ} (hk : 0 < k)
    (hcompare : FourPointComparison (Double B) k) {x y z : X}
    (hx : x ∉ B) (hy : y ∉ B) (h : dist x y = dist z x + dist z y) : z ∉ B := by
  intro hz
  have hzx : 0 < dist z x := dist_pos.mpr (fun he => hx (he ▸ hz))
  have hzy : 0 < dist z y := dist_pos.mpr (fun he => hy (he ▸ hz))
  have hzx' : dist (left B z) (right B x) = dist z x := by
    rw [copies_agree hz]
    exact (Metric.toGlueR_isometry (inclusion B) (inclusion B)).dist_eq z x
  have hyx' : dist (left B y) (right B x) = dist z y + dist z x := by
    calc
      _ = dist y x := dist_across_of_between hz (by
        rw [dist_comm y x, dist_comm y z, dist_comm x z, add_comm]
        exact h)
      _ = _ := by rw [dist_comm y x, h, add_comm]
  have hfour := hcompare (left B z) (left B x) (left B y) (right B x)
    (by simpa only [dist_left] using hzx) (by simpa only [dist_left] using hzy)
    (by simpa only [hzx'] using hzx)
  simp only [dist_left, hzx', hyx', h, angle_flat hk hzx hzy, angle_flat hk hzy hzx] at hfour
  have hpos := angle_equal_sides_pos hk hzx (dist_across_self_pos hB hx)
  linarith

end OMA.P_mo_365457

theorem OMA.solution : type_of% @OMA.S_mo_365457.main := by
  intro X _ B _ hB hbound γ hγ hx hy t ht
  obtain ⟨k, hk, hcompare⟩ := hbound
  have h0 := hγ 0 (by simp) t ht
  have h1 := hγ t ht 1 (by simp)
  rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at h0
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at h1
  apply OMA.P_mo_365457.avoids_boundary hB hk hcompare hx hy
  rw [dist_comm (γ t) (γ 0), h0, h1]
  ring
