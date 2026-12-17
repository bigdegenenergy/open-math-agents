import OMAStatements.S_mo_478013

open OMA.S_mo_478013

namespace OMA.P_mo_478013

private theorem deriv_update {γ : ℝ → Space} (hg : Differentiable ℝ γ)
    (q : Parameters) (i j : Fin 4) :
    HasDerivAt (fun t => γ (Function.update q i t j))
      (if j = i then deriv γ (q j) else 0) (q i) := by
  by_cases h : j = i
  · subst j
    simpa using (hg (q i)).hasDerivAt
  · simpa [h] using (hasDerivAt_const (q i) (γ (q j)))

private noncomputable def chordPartial (γ : ℝ → Space) (q : Parameters)
    (i j k : Fin 4) : Space :=
  (if i = k then deriv γ (q i) else 0) - (if j = k then deriv γ (q j) else 0)

private theorem deriv_chord {γ : ℝ → Space} (hg : Differentiable ℝ γ)
    (q : Parameters) (i j k : Fin 4) :
    HasDerivAt (fun t => chord γ i j (Function.update q k t))
      (chordPartial γ q i j k) (q k) :=
  (deriv_update hg q k i).sub (deriv_update hg q k j)

private theorem partial_chord {γ : ℝ → Space} (hg : Differentiable ℝ γ)
    (q : Parameters) (i j k : Fin 4) :
    partialDeriv (chord γ i j) q k = chordPartial γ q i j k :=
  (deriv_chord hg q i j k).deriv

private theorem partial_shifted {γ : ℝ → Space} (hg : Differentiable ℝ γ)
    (q : Parameters) (i j k l m : Fin 4) :
    partialDeriv (shiftedChord γ i j k l) q m =
      chordPartial γ q i j m +
        (q 3 • chordPartial γ q k l m + (if 3 = m then 1 else 0 : ℝ) • chord γ k l q) := by
  have hs : HasDerivAt (fun t => Function.update q m t 3)
      (if 3 = m then 1 else 0 : ℝ) (q m) := by
    by_cases h : (3 : Fin 4) = m
    · subst m
      simpa only [Function.update_self, if_pos rfl] using! hasDerivAt_id' (q 3)
    · simpa [h] using hasDerivAt_const (q m) (q 3)
  have he : Function.update q m (q m) = q := Function.update_eq_self m q
  simpa [partialDeriv, shiftedChord, he] using!
    ((deriv_chord hg q i j m).add (hs.smul (deriv_chord hg q k l m))).deriv

private theorem area_zero_first (a v : Space) : area a 0 v = 0 := by simp [area]

private theorem area_zero_second (a u : Space) : area a u 0 = 0 := by simp [area]

private theorem area_neg_first (a u v : Space) : area a (-u) v = -area a u v := by
  simp [area, div_eq_mul_inv]
  ring

private theorem area_neg_second (a u v : Space) : area a u (-v) = -area a u v := by
  simp [area, div_eq_mul_inv]
  ring

private theorem area_swap (a u v : Space) : area a u v = -area a v u := by
  unfold area
  rw [← neg_div]
  congr 1
  ring

private theorem radius_neg (a : Space) : radius (-a) = radius a := by
  simp [radius]

private theorem area_neg_point (a u v : Space) : area (-a) u v = -area a u v := by
  simp [area, radius_neg, div_eq_mul_inv]
  ring

private theorem area_kernel (a u v : Space) : area a u v = kernel a u v := by
  unfold area kernel tripleProduct
  rw [Matrix.det_fin_three]
  congr 1
  simp
  ring

private theorem area_shift (a u b : Space) (t : ℝ) :
    area (a + t • b) u b =
      tripleProduct a u b /
        radius (a + t • b) ^ 3 := by
  unfold area tripleProduct
  rw [Matrix.det_fin_three]
  congr 1
  simp
  ring

private theorem expand4 {γ : ℝ → Space} (hg : Differentiable ℝ γ) (q : Parameters) :
    wedgeCoeff (chord γ 0 2) (chord γ 3 1) q = coordinates4 γ q := by
  norm_num [wedgeCoeff, coeff, partial_chord hg, chordPartial, area_zero_first,
    area_zero_second, chord, coordinates4, area_neg_first, area_neg_second, Fin.ext_iff]
  rw [← neg_sub (γ (q 2)) (γ (q 0)), area_neg_point,
    area_swap (γ (q 2) - γ (q 0)) (deriv γ (q 0)),
    area_swap (γ (q 3) - γ (q 1)) (deriv γ (q 1))]
  simp [area_kernel]

private theorem expand31 {γ : ℝ → Space} (hg : Differentiable ℝ γ) (q : Parameters) :
    wedgeCoeff (chord γ 0 1) (shiftedChord γ 1 2 0 1) q = coordinates31 γ q := by
  norm_num [wedgeCoeff, coeff, partial_chord hg, partial_shifted hg, chordPartial,
    area_zero_first, area_zero_second, chord, shiftedChord, coordinates31,
    area_neg_first, area_neg_second, Fin.ext_iff]
  rw [area_shift]
  simp [area_kernel]

private theorem expand32 {γ : ℝ → Space} (hg : Differentiable ℝ γ) (q : Parameters) :
    wedgeCoeff (chord γ 1 2) (shiftedChord γ 0 1 1 2) q = coordinates32 γ q := by
  norm_num [wedgeCoeff, coeff, partial_chord hg, partial_shifted hg, chordPartial,
    area_zero_first, area_zero_second, chord, shiftedChord, coordinates32,
    area_neg_first, area_neg_second, Fin.ext_iff]
  rw [area_swap (γ (q 1) - γ (q 2)) (deriv γ (q 1))]
  rw [area_shift]
  simp [area_kernel]

private theorem expand33 {γ : ℝ → Space} (hg : Differentiable ℝ γ) (q : Parameters) :
    wedgeCoeff (chord γ 2 0) (shiftedChord γ 0 1 2 0) q = coordinates33 γ q := by
  norm_num [wedgeCoeff, coeff, partial_chord hg, partial_shifted hg, chordPartial,
    area_zero_first, area_zero_second, chord, shiftedChord, coordinates33,
    area_neg_first, area_neg_second, Fin.ext_iff]
  rw [area_swap (γ (q 2) - γ (q 0)) (deriv γ (q 0))]
  rw [area_shift]
  simp [area_kernel]

theorem expand {γ : ℝ → Space} (hγ : SmoothKnot γ) :
    displayedIntegral γ =
      (∫ q in quadruples, coordinates4 γ q) +
      (1 / 2) * tripleIntegral (Set.Ioo 0 1) (coordinates31 γ) +
      (1 / 2) * tripleIntegral (Set.Ioo 0 1) (coordinates32 γ) +
      (1 / 2) * tripleIntegral (Set.Iio 0 ∪ Set.Ioi 1) (coordinates33 γ) := by
  have hg : Differentiable ℝ γ := hγ.1.differentiable (by simp)
  rw [displayedIntegral, funext (expand4 hg), funext (expand31 hg),
    funext (expand32 hg), funext (expand33 hg)]

end OMA.P_mo_478013

theorem OMA.solution : type_of% @OMA.S_mo_478013.main := by
  intro γ hγ
  exact OMA.P_mo_478013.expand hγ
