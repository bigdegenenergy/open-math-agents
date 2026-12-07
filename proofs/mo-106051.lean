import OMAStatements.S_mo_106051

open OMA.S_mo_106051

namespace OMA.P_mo_106051

open MeasureTheory ProbabilityTheory
open scoped NNReal

lemma hasLaw_affine (μ c : ℝ) (v : ℝ≥0) (hv : (v : ℝ) = c ^ 2) :
    HasLaw (fun z : ℝ => μ + c * z) (gaussianReal μ v) (gaussianReal 0 1) := by
  have h := gaussianReal_const_add (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) c) μ
  have e : NNReal.mk (c ^ 2) (sq_nonneg c) * 1 = v := NNReal.eq (by simp [hv])
  have e2 : c * 0 + μ = μ := by ring
  rw [e, e2] at h
  exact h

lemma Iio_pos : 0 < (gaussianReal 0 1) (Set.Iio (0 : ℝ)) := by
  rw [pos_iff_ne_zero]
  intro h
  have := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero h
  simp at this

lemma key : (gaussianReal 0 1) (Set.Ioi (0 : ℝ)) < (gaussianReal 0 1) ({0}ᶜ : Set ℝ) := by
  have hu : ({0}ᶜ : Set ℝ) = Set.Ioi 0 ∪ Set.Iio 0 := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · intro h; rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact h.ne'
      · exact h.ne
  rw [hu, measure_union (Set.Ioi_disjoint_Iio_same (a := (0 : ℝ))) measurableSet_Iio]
  exact ENNReal.lt_add_right (measure_ne_top _ _) Iio_pos.ne'

end OMA.P_mo_106051

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_106051.main := by
  intro μ s t hs ht _
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  refine ⟨fun z => μ + (s : ℝ) * z, fun z => μ + (t : ℝ) * z, fun z => μ + (-(t : ℝ)) * z,
    ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_106051.hasLaw_affine μ s (s ^ 2) (NNReal.coe_pow s 2)
  · exact OMA.P_mo_106051.hasLaw_affine μ t (t ^ 2) (NNReal.coe_pow t 2)
  · exact OMA.P_mo_106051.hasLaw_affine μ (-(t : ℝ)) (t ^ 2) (by rw [NNReal.coe_pow, neg_sq])
  · have h1 : {z : ℝ | μ < max (μ + (s : ℝ) * z) (μ + (t : ℝ) * z)} = Set.Ioi 0 := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff, lt_add_iff_pos_right]
      constructor
      · rintro (h | h)
        · exact pos_of_mul_pos_right h hs'.le
        · exact pos_of_mul_pos_right h ht'.le
      · intro h; exact Or.inl (mul_pos hs' h)
    have h2 : {z : ℝ | μ < max (μ + (s : ℝ) * z) (μ + (-(t : ℝ)) * z)} = ({0}ᶜ : Set ℝ) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, lt_max_iff,
        lt_add_iff_pos_right]
      constructor
      · rintro (h | h) rfl <;> simp at h
      · intro h
        rcases lt_or_gt_of_ne h with h | h
        · right; nlinarith
        · left; exact mul_pos hs' h
    rw [h1, h2]
    exact OMA.P_mo_106051.key
