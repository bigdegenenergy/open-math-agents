import OMAStatements.S_mo_456431

open OMA.S_mo_456431

namespace OMA.P_mo_456431

open MeasureTheory Set

noncomputable def boxA : Box :=
  ⟨(0, 0, 0), 1, 2, 1, by norm_num, false⟩

noncomputable def boxB : Box :=
  ⟨(0, 0, 0), 1, 2, 1, by norm_num, true⟩

noncomputable def boxC : Box :=
  ⟨(5 / 4, 0, 0), 1 / 4, 1 / 4, 1 / 4, by norm_num, false⟩

noncomputable def boxD : Box :=
  ⟨(0, 0, 0), 1, 1, 1, by norm_num, false⟩

noncomputable def boxE : Box :=
  ⟨(2, 2, 2), 1, 1, 1, by norm_num, false⟩

lemma dataAB : data boxA = data boxB := by
  unfold data
  simp only [Prod.mk.injEq, true_and]
  refine ⟨rfl, ?_⟩
  funext v w
  simp only [squaredDist, vertex, boxA, boxB, Prod.fst_add, Prod.snd_add, if_true,
    Bool.false_eq_true, if_false]
  ring

lemma disjBC : Disjoint (surface boxB) (surface boxC) := by
  rw [Set.disjoint_left]
  intro p hB hC
  simp only [surface, boxB, boxC, if_true, Bool.false_eq_true, if_false] at hB hC
  obtain ⟨h1, h2, h3, h4⟩ := hB
  obtain ⟨k1, k2, k3, k4⟩ := hC
  rw [abs_le] at k1 k2 k3
  simp only [sub_zero] at h1 h2 h3 h4 k2 k3
  rcases h4 with h | h | h
  · rw [abs_eq (by norm_num)] at h
    rcases h with h | h <;> linarith [k1.1, k1.2]
  · rw [abs_eq (by norm_num)] at h
    rcases h with h | h <;> linarith [k2.1, k2.2]
  · rw [abs_eq (by norm_num)] at h
    rcases h with h | h <;> linarith [k3.1, k3.2]

noncomputable def proj (p : Point) : Fin 2 → ℝ := ![p.2.1, p.2.2]

lemma proj_lip : LipschitzWith 1 proj := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  fin_cases i
  · simp only [proj]
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · simp only [proj]
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)

lemma posAC : 0 < μH[2] (surface boxA ∩ surface boxC) := by
  have hsub : Icc (fun _ : Fin 2 => (-1 / 4 : ℝ)) (fun _ => 1 / 4) ⊆
      proj '' (surface boxA ∩ surface boxC) := by
    intro g hg
    have h0 : -1 / 4 ≤ g 0 ∧ g 0 ≤ 1 / 4 := ⟨hg.1 0, hg.2 0⟩
    have h1 : -1 / 4 ≤ g 1 ∧ g 1 ≤ 1 / 4 := ⟨hg.1 1, hg.2 1⟩
    refine ⟨(1, g 0, g 1), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [surface, boxA, Bool.false_eq_true, if_false, sub_zero]
        refine ⟨by norm_num, ?_, ?_, Or.inl (by norm_num)⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
      · simp only [surface, boxC, Bool.false_eq_true, if_false, sub_zero]
        refine ⟨by norm_num, ?_, ?_, Or.inl (by norm_num)⟩
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
    · funext i
      fin_cases i <;> rfl
  have hvol : 0 < (volume : Measure (Fin 2 → ℝ))
      (Icc (fun _ : Fin 2 => (-1 / 4 : ℝ)) (fun _ => 1 / 4)) := by
    rw [Real.volume_Icc_pi]
    apply pos_iff_ne_zero.mpr
    rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    norm_num
  have hH : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin 2)
    simpa using this
  have hle := proj_lip.hausdorffMeasure_image_le (d := 2) (by norm_num)
    (surface boxA ∩ surface boxC)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  calc (0 : ENNReal) < volume (Icc (fun _ : Fin 2 => (-1 / 4 : ℝ)) (fun _ => 1 / 4)) := hvol
    _ ≤ μH[2] (proj '' (surface boxA ∩ surface boxC)) := by
        rw [hH]; exact measure_mono hsub
    _ ≤ _ := hle

lemma interDE : surface boxD ∩ surface boxE ⊆ {((1 : ℝ), (1 : ℝ), (1 : ℝ))} := by
  intro p ⟨hD, hE⟩
  simp only [surface, boxD, boxE, Bool.false_eq_true, if_false, sub_zero] at hD hE
  obtain ⟨h1, h2, h3, -⟩ := hD
  obtain ⟨k1, k2, k3, -⟩ := hE
  rw [abs_le] at h1 h2 h3 k1 k2 k3
  obtain ⟨x, y, z⟩ := p
  simp only at h1 h2 h3 k1 k2 k3
  simp only [Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end OMA.P_mo_456431

open OMA.P_mo_456431 in
theorem OMA.solution : type_of% @OMA.S_mo_456431.main := by
  refine ⟨⟨boxA, boxB, boxC, dataAB, disjBC, posAC⟩, ⟨boxD, boxE, ?_, ?_⟩⟩
  · refine ⟨((1 : ℝ), (1 : ℝ), (1 : ℝ)), ?_, ?_⟩
    · simp only [surface, boxD, Bool.false_eq_true, if_false, sub_zero]
      norm_num
    · simp only [surface, boxE, Bool.false_eq_true, if_false]
      norm_num
  · haveI := MeasureTheory.Measure.nullSingletonClass_hausdorff Point (d := 2) (by norm_num)
    exact MeasureTheory.measure_mono_null interDE (MeasureTheory.measure_singleton _)
