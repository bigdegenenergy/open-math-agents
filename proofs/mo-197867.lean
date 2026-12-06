import OMAStatements.S_mo_197867

open OMA.S_mo_197867

namespace OMA.P_mo_197867

lemma sqrt_sq : (Real.sqrt 3)^2 = 3 :=
  Real.sq_sqrt (by norm_num)

lemma tri_formula (p q : Site) :
    sqDist (triangular p) (triangular q) =
      4 * (((p.1 - q.1 : ℤ) : ℝ)^2 +
        ((p.1 - q.1 : ℤ) : ℝ) * ((p.2 - q.2 : ℤ) : ℝ) +
        ((p.2 - q.2 : ℤ) : ℝ)^2) := by
  unfold sqDist triangular
  push_cast
  linear_combination ((p.2 : ℝ) - (q.2 : ℝ))^2 * sqrt_sq

lemma tri_far (p q : Site) (h : p ≠ q) :
    4 ≤ sqDist (triangular p) (triangular q) := by
  let a : ℤ := p.1 - q.1
  let b : ℤ := p.2 - q.2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hn
    apply h
    exact Prod.ext (sub_eq_zero.mp hn.1) (sub_eq_zero.mp hn.2)
  have hn : 1 ≤ a^2 + a*b + b^2 := by
    have hp : 0 < a^2 + a*b + b^2 := by
      rcases hab with ha | hb
      · have hs : 0 < a^2 := sq_pos_of_ne_zero ha
        nlinarith [sq_nonneg (a + 2*b)]
      · have hs : 0 < b^2 := sq_pos_of_ne_zero hb
        nlinarith [sq_nonneg (2*a + b)]
    omega
  rw [tri_formula]
  have hr : (1 : ℝ) ≤ ((a^2 + a*b + b^2 : ℤ) : ℝ) := by exact_mod_cast hn
  push_cast at hr
  change 4 ≤ 4 * ((a : ℝ)^2 + (a : ℝ)*(b : ℝ) + (b : ℝ)^2)
  linarith

lemma seam_far (p q : Site) (hp : p.2 < 0) (hq : 0 ≤ q.2) :
    4 < sqDist (center p) (center q) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hp' : (p.2 : ℝ) < 0 := by exact_mod_cast hp
  have hq' : 0 ≤ (q.2 : ℝ) := by exact_mod_cast hq
  have hn := mul_neg_of_pos_of_neg hs hp'
  have hz := mul_nonneg hs.le hq'
  simp only [center, if_pos hp, if_neg (not_lt.mpr hq), triangular, sqDist]
  have hd : Real.sqrt 3 * (p.2 : ℝ) - 2 - Real.sqrt 3 * (q.2 : ℝ) < -2 := by linarith
  nlinarith [sq_nonneg (2 * (p.1 : ℝ) + (p.2 : ℝ) + 1 / 2 -
    (2 * (q.1 : ℝ) + (q.2 : ℝ))),
    mul_pos (show 0 < -2 - (Real.sqrt 3 * (p.2 : ℝ) - 2 - Real.sqrt 3 * (q.2 : ℝ)) by linarith)
      (show 0 < 2 - (Real.sqrt 3 * (p.2 : ℝ) - 2 - Real.sqrt 3 * (q.2 : ℝ)) by linarith)]

lemma dist_sym (x y : Plane) : sqDist x y = sqDist y x := by
  unfold sqDist
  ring

lemma centers_far (p q : Site) (h : p ≠ q) :
    4 ≤ sqDist (center p) (center q) := by
  by_cases hp : p.2 < 0 <;> by_cases hq : q.2 < 0
  · have he : sqDist (center p) (center q) = sqDist (triangular p) (triangular q) := by
      simp only [center, if_pos hp, if_pos hq, sqDist]
      ring
    rw [he]
    exact tri_far p q h
  · exact (seam_far p q hp (not_lt.mp hq)).le
  · rw [dist_sym]
    exact (seam_far q p hq (not_lt.mp hp)).le
  · simp only [center, if_neg hp, if_neg hq]
    exact tri_far p q h

lemma disk_sep (p q : Site) (h : p ≠ q) :
    Disjoint (diskInterior p) (diskInterior q) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  change sqDist x (center p) < 1 at hx
  change sqDist x (center q) < 1 at hy
  have hf := centers_far p q h
  unfold sqDist at *
  nlinarith [sq_nonneg (2*x.1 - (center p).1 - (center q).1),
    sq_nonneg (2*x.2 - (center p).2 - (center q).2)]

lemma contact (p : Site) (hp : 1 ≤ p.2 ∨ p.2 ≤ -2) (d : Site)
    (hd : d ∈ directions) :
    sqDist (center p) (center (p.1 + d.1, p.2 + d.2)) = 4 := by
  simp only [directions, List.mem_cons, List.mem_nil_iff, or_false] at hd
  have hn : p.2 < 0 ↔ p.2 + d.2 < 0 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have he : sqDist (center p) (center (p.1 + d.1, p.2 + d.2)) =
      sqDist (triangular p) (triangular (p.1 + d.1, p.2 + d.2)) := by
    by_cases ht : p.2 < 0
    · have ht' : p.2 + d.2 < 0 := hn.mp ht
      simp only [center, Prod.snd, if_pos ht, if_pos ht', sqDist]
      ring
    · have ht' : ¬ p.2 + d.2 < 0 := fun hh => ht (hn.mpr hh)
      simp only [center, Prod.snd, if_neg ht, if_neg ht']
  rw [he, tri_formula]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> push_cast <;> ring

end OMA.P_mo_197867

open OMA.P_mo_197867

theorem OMA.solution : type_of% @OMA.S_mo_197867.main := by
  refine ⟨?_, disk_sep, seam_far, contact⟩
  intro p q hpq
  by_contra h
  have hf := centers_far p q h
  rw [hpq] at hf
  norm_num [sqDist] at hf
