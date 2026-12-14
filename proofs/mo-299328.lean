import OMAStatements.S_mo_299328

open OMA.S_mo_299328
open Set
open scoped BigOperators ENNReal

namespace OMA.P_mo_299328

def horizontal (b t : ℝ) : Plane := WithLp.toLp 2 (t, b)

lemma horizontal_isometry (b : ℝ) : Isometry (horizontal b) := by
  apply Isometry.of_dist_eq
  intro s t
  change dist (WithLp.toLp 2 (s, b)) (WithLp.toLp 2 (t, b)) = dist s t
  rw [dist_eq_norm, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self,
    WithLp.norm_toLp_fst, ← dist_eq_norm]

lemma horizontal_closed (b : ℝ) : ClosedLift (horizontal b) := by
  refine ⟨(horizontal_isometry b).continuous.continuousOn, ?_⟩
  change (((1 : ℝ) : UnitCircle), (b : UnitCircle)) =
    (((0 : ℝ) : UnitCircle), (b : UnitCircle))
  rw [AddCircle.coe_period]
  rfl

lemma horizontal_winding (b : ℝ) : winding (horizontal b) = horizontalStep := by
  simp [winding, horizontal, horizontalStep, ← WithLp.toLp_sub, Prod.mk_sub_mk]

lemma horizontal_length (b : ℝ) : curveLength (horizontal b) = 1 := by
  calc
    curveLength (horizontal b) = eVariationOn id (Icc (0 : ℝ) 1) := by
      simp [curveLength, eVariationOn, (horizontal_isometry b).edist_eq]
    _ = 1 := by simp [eVariationOn_id_Icc]

lemma horizontal_image (b : ℝ) :
    curveImage (horizontal b) = horizontalSlice (b : UnitCircle) := by
  ext p
  constructor
  · rintro ⟨t, _, rfl⟩
    rfl
  · intro hp
    obtain ⟨t, ht, heq⟩ := AddCircle.eq_coe_Ico p.1
    refine ⟨t, Ico_subset_Icc_self ht, Prod.ext heq ?_⟩
    exact hp.symm

lemma winding_length (γ : ℝ → Plane) :
    ENNReal.ofReal ‖winding γ‖ ≤ curveLength γ := by
  simpa [winding, curveLength, edist_dist, dist_eq_norm] using
    (eVariationOn.edist_le γ (s := Icc (0 : ℝ) 1)
      (x := 1) (y := 0) (by norm_num) (by norm_num))

lemma weighted_minimum (n : ℕ) (γ : Fin n → ℝ → Plane) (w : Fin n → ℚ)
    (h : (∑ i, (w i : ℝ) • winding (γ i)) = horizontalStep) :
    1 ≤ ∑ i, ENNReal.ofReal |(w i : ℝ)| * curveLength (γ i) := by
  have hnorm : ‖horizontalStep‖ = 1 := by simp [horizontalStep]
  calc
    1 = ENNReal.ofReal ‖∑ i, (w i : ℝ) • winding (γ i)‖ := by simp [h, hnorm]
    _ ≤ ENNReal.ofReal (∑ i, ‖(w i : ℝ) • winding (γ i)‖) :=
      ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ = ∑ i, ENNReal.ofReal |(w i : ℝ)| * ENNReal.ofReal ‖winding (γ i)‖ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ ∑ i, ENNReal.ofReal |(w i : ℝ)| * curveLength (γ i) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := winding_length (γ i)
      gcongr

lemma distinct_slices :
    horizontalSlice 0 ≠ horizontalSlice ((1 / 2 : ℝ) : UnitCircle) := by
  intro h
  have hmem : ((0, 0) : FlatTorus) ∈ horizontalSlice 0 := rfl
  rw [h] at hmem
  have hc : ((0 : ℝ) : UnitCircle) = ((1 / 2 : ℝ) : UnitCircle) := hmem
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
    (x := 0) (y := 1 / 2) (p := 1) (by norm_num) (by norm_num)).mp hc
  norm_num at he

end OMA.P_mo_299328

open OMA.P_mo_299328

theorem OMA.solution : type_of% @OMA.S_mo_299328.main := by
  refine ⟨?_, fun n γ w _ => weighted_minimum n γ w, distinct_slices⟩
  intro c
  obtain ⟨b, _, rfl⟩ := AddCircle.eq_coe_Ico c
  exact ⟨horizontal b, horizontal_closed b, horizontal_winding b, horizontal_length b,
    horizontal_image b⟩
