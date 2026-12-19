import OMAStatements.S_mo_344742

open OMA.S_mo_344742
open scoped ContDiff

namespace OMA.P_mo_344742

private lemma lineCoord {n : ℕ} (x v : E n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
  change HasDerivAt (fun t : ℝ => x i + t • v i) (v i) 0
  apply (hasDerivAt_const_add_iff (x i)).2
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (v i)

private def firstSlope (q h : E 4) : E 3 :=
  ![2 * (q 0 * h 0 + q 1 * h 1 - q 2 * h 2 - q 3 * h 3),
    2 * (h 1 * q 2 + q 1 * h 2 + (h 0 * q 3 + q 0 * h 3)),
    2 * (h 1 * q 3 + q 1 * h 3 - (h 0 * q 2 + q 0 * h 2))]

private def secondSlope (q h : E 4) : E 3 :=
  ![2 * (h 1 * q 2 + q 1 * h 2 - (h 0 * q 3 + q 0 * h 3)),
    2 * (q 0 * h 0 - q 1 * h 1 + q 2 * h 2 - q 3 * h 3),
    2 * (h 2 * q 3 + q 2 * h 3 + (h 0 * q 1 + q 0 * h 1))]

private lemma firstLine (q h : E 4) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => firstColumn (q + t • h) i) (firstSlope q h i) 0 := by
  have a := lineCoord q h 0
  have b := lineCoord q h 1
  have c := lineCoord q h 2
  have d := lineCoord q h 3
  fin_cases i
  · convert (((a.pow 2).add (b.pow 2)).sub (c.pow 2)).sub (d.pow 2) using 1 <;>
      first | rfl | simp [firstSlope] <;> ring
  · convert ((b.mul c).add (a.mul d)).const_mul (2 : ℝ) using 1 <;>
      first | rfl | simp [firstSlope] <;> ring
  · convert ((b.mul d).sub (a.mul c)).const_mul (2 : ℝ) using 1 <;>
      first | rfl | simp [firstSlope] <;> ring

private lemma secondLine (q h : E 4) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => secondColumn (q + t • h) i) (secondSlope q h i) 0 := by
  have a := lineCoord q h 0
  have b := lineCoord q h 1
  have c := lineCoord q h 2
  have d := lineCoord q h 3
  fin_cases i
  · convert ((b.mul c).sub (a.mul d)).const_mul (2 : ℝ) using 1 <;>
      first | rfl | simp [secondSlope] <;> ring
  · convert (((a.pow 2).sub (b.pow 2)).add (c.pow 2)).sub (d.pow 2) using 1 <;>
      first | rfl | simp [secondSlope] <;> ring
  · convert ((c.mul d).add (a.mul b)).const_mul (2 : ℝ) using 1 <;>
      first | rfl | simp [secondSlope] <;> ring

private def whitneyDiff (p a : E 3) : E 4 :=
  ![a 0, a 1, p 2 * a 0 + p 0 * a 2, p 2 * a 1 + p 1 * a 2]

private def rotate (u : E 4) : E 4 := ![-u 2, -u 3, u 0, u 1]

private def whitneyMix (a v : E 3) : E 4 :=
  ![0, 0, a 2 * v 0 + a 0 * v 2, a 2 * v 1 + a 1 * v 2]

private lemma immersion3Line (q h : E 4) :
    let p := firstColumn q
    let v := secondColumn q
    let a := firstSlope q h
    let b := secondSlope q h
    HasDerivAt (fun t : ℝ => immersion3 (q + t • h))
      (whitneyDiff p a + (1 / 100 : ℝ) • rotate (whitneyDiff p b + whitneyMix a v)) 0 := by
  dsimp only
  apply hasDerivAt_pi.mpr
  intro i
  have p0 := firstLine q h 0
  have p1 := firstLine q h 1
  have p2 := firstLine q h 2
  have v0 := secondLine q h 0
  have v1 := secondLine q h 1
  have v2 := secondLine q h 2
  fin_cases i
  · convert p0.sub (((p2.mul v0).add (p0.mul v2)).div_const 100) using 1 <;>
      first | rfl | simp [whitneyDiff, whitneyMix, rotate, div_eq_mul_inv] <;> ring
  · convert p1.sub (((p2.mul v1).add (p1.mul v2)).div_const 100) using 1 <;>
      first | rfl | simp [whitneyDiff, whitneyMix, rotate, div_eq_mul_inv] <;> ring
  · convert (p2.mul p0).add (v0.div_const 100) using 1 <;>
      first | rfl | simp [whitneyDiff, whitneyMix, rotate, div_eq_mul_inv] <;> ring
  · convert (p2.mul p1).add (v1.div_const 100) using 1 <;>
      first | rfl | simp [whitneyDiff, whitneyMix, rotate, div_eq_mul_inv] <;> ring

private def slope4 (x h : E 5) : E 8 :=
  ![2 * (h 0 * x 1 + x 0 * h 1), 2 * (h 0 * x 2 + x 0 * h 2),
    2 * (x 1 * h 1 - x 2 * h 2 + (h 0 * x 3 + x 0 * h 3)),
    2 * (h 1 * x 2 + x 1 * h 2 + (h 0 * x 4 + x 0 * h 4)),
    2 * (h 1 * x 3 + x 1 * h 3 - (h 2 * x 4 + x 2 * h 4)),
    2 * (h 1 * x 4 + x 1 * h 4 + (h 2 * x 3 + x 2 * h 3)),
    2 * (x 3 * h 3 - x 4 * h 4), 2 * (h 3 * x 4 + x 3 * h 4)]

private lemma immersion4Line (x h : E 5) :
    HasDerivAt (fun t : ℝ => immersion4 (x + t • h)) (slope4 x h) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have t := lineCoord x h 0
  have a := lineCoord x h 1
  have b := lineCoord x h 2
  have c := lineCoord x h 3
  have d := lineCoord x h 4
  have two := hasDerivAt_const (0 : ℝ) (2 : ℝ)
  fin_cases i
  · convert (two.mul t).mul a using 1 <;>
      first | rfl | simp [slope4] <;> ring
  · convert (two.mul t).mul b using 1 <;>
      first | rfl | simp [slope4] <;> ring
  · convert ((a.pow 2).sub (b.pow 2)).add ((two.mul t).mul c) using 1 <;>
      first | rfl | simp [slope4] <;> ring
  · convert ((two.mul a).mul b).add ((two.mul t).mul d) using 1 <;>
      first | rfl | simp [slope4] <;> ring
  · convert ((a.mul c).sub (b.mul d)).const_mul (2 : ℝ) using 1 <;>
      first | rfl | simp [slope4] <;> ring
  · convert ((a.mul d).add (b.mul c)).const_mul (2 : ℝ) using 1 <;>
      first | rfl | simp [slope4] <;> ring
  · convert (c.pow 2).sub (d.pow 2) using 1 <;>
      first | rfl | simp [slope4] <;> ring
  · convert (two.mul c).mul d using 1 <;>
      first | rfl | simp [slope4] <;> ring

private lemma pair_cancel {a b u v : ℝ} (hn : a ≠ 0 ∨ b ≠ 0)
    (hre : a * u - b * v = 0) (him : a * v + b * u = 0) : u = 0 ∧ v = 0 := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hn with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  have hu : (a ^ 2 + b ^ 2) * u = 0 := by linear_combination a * hre + b * him
  have hv : (a ^ 2 + b ^ 2) * v = 0 := by linear_combination -b * hre + a * him
  exact ⟨(mul_eq_zero.mp hu).resolve_left hpos.ne', (mul_eq_zero.mp hv).resolve_left hpos.ne'⟩

private lemma immersion4_ok : IsCoverImmersion (n := 4) immersion4 := by
  refine ⟨?_, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [immersion4] <;> fun_prop
  · intro x
    funext i
    fin_cases i <;> simp [immersion4]
  · intro x h hx ht hk
    rw [(immersion4Line x h).deriv] at hk
    have eqn (i : Fin 8) := congrFun hk i
    have hz : h 0 = 0 ∧ h 1 = 0 ∧ h 2 = 0 ∧ h 3 = 0 ∧ h 4 = 0 := by
      by_cases hw : x 3 ≠ 0 ∨ x 4 ≠ 0
      · have ⟨h3, h4⟩ := pair_cancel hw
          (u := h 3) (v := h 4) (by simpa [slope4, sub_eq_add_neg] using eqn 6)
          (by linarith [show 2 * (h 3 * x 4 + x 3 * h 4) = 0 by simpa [slope4] using eqn 7])
        have ⟨h1, h2⟩ := pair_cancel hw (u := h 1) (v := h 2)
          (by simpa [slope4, h3, h4, mul_comm] using eqn 4)
          (by simpa [slope4, h3, h4, mul_comm, add_comm] using eqn 5)
        have h0 : h 0 = 0 := by
          rcases hw with hw | hw
          · exact (mul_eq_zero.mp (by simpa [slope4, h1, h2, h3] using eqn 2 :
                h 0 * x 3 = 0)).resolve_right hw
          · exact (mul_eq_zero.mp (by simpa [slope4, h1, h2, h4] using eqn 3 :
                h 0 * x 4 = 0)).resolve_right hw
        exact ⟨h0, h1, h2, h3, h4⟩
      · push Not at hw
        obtain ⟨hx3, hx4⟩ := hw
        by_cases hz : x 1 ≠ 0 ∨ x 2 ≠ 0
        · have ⟨h3, h4⟩ := pair_cancel hz (u := h 3) (v := h 4)
            (by simpa [slope4, hx3, hx4] using eqn 4)
            (by simpa [slope4, hx3, hx4] using eqn 5)
          have ⟨h1, h2⟩ := pair_cancel hz (u := h 1) (v := h 2)
            (by simpa [slope4, hx3, h3] using eqn 2)
            (by simpa [slope4, hx4, h4, mul_comm, add_comm] using eqn 3)
          have h0 : h 0 = 0 := by
            rcases hz with hz | hz
            · exact (mul_eq_zero.mp (by simpa [slope4, h1] using eqn 0 :
                  h 0 * x 1 = 0)).resolve_right hz
            · exact (mul_eq_zero.mp (by simpa [slope4, h2] using eqn 1 :
                  h 0 * x 2 = 0)).resolve_right hz
          exact ⟨h0, h1, h2, h3, h4⟩
        · push Not at hz
          obtain ⟨hx1, hx2⟩ := hz
          have ht0 : x 0 ≠ 0 := by
            intro h0
            simp [dot, Fin.sum_univ_succ, h0, hx1, hx2, hx3, hx4] at hx
          exact ⟨(mul_eq_zero.mp (by simpa [dot, Fin.sum_univ_succ, hx1, hx2, hx3, hx4]
            using ht)).resolve_left ht0,
            (mul_eq_zero.mp (by simpa [slope4, hx1] using eqn 0)).resolve_left ht0,
            (mul_eq_zero.mp (by simpa [slope4, hx2] using eqn 1)).resolve_left ht0,
            (mul_eq_zero.mp (by simpa [slope4, hx1, hx2, hx3] using eqn 2)).resolve_left ht0,
            (mul_eq_zero.mp (by simpa [slope4, hx1, hx2, hx4] using eqn 3)).resolve_left ht0⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := hz
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4]

private lemma dot_nonneg {n : ℕ} (x : E n) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma dot_eq_zero {n : ℕ} {x : E n} (h : dot x x = 0) : x = 0 := by
  funext i
  have hi := Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  change x i * x i ≤ dot x x at hi
  simp only [h, Pi.zero_apply] at *
  nlinarith

/-- The Whitney map retains at least one quarter of squared tangent length. -/
private lemma whitney_bound (p a : E 3) (hp : dot p p = 1) (ha : dot p a = 0) :
    dot a a / 4 ≤ dot (whitneyDiff p a) (whitneyDiff p a) := by
  let z := p 2
  let t := a 2
  let cross := p 0 * a 1 - p 1 * a 0
  have normFormula :
      dot (whitneyDiff p a) (whitneyDiff p a) =
        (1 + z ^ 2) * dot a a - 4 * z ^ 2 * t ^ 2 := by
    simp [dot, Fin.sum_univ_succ, whitneyDiff, z, t] at hp ha ⊢
    linear_combination a 2 ^ 2 * hp + 2 * p 2 * a 2 * ha
  have crossFormula : (1 - z ^ 2) * dot a a - t ^ 2 = cross ^ 2 := by
    simp [dot, Fin.sum_univ_succ, cross, z, t] at hp ha ⊢
    linear_combination -(a 0 ^ 2 + a 1 ^ 2) * hp +
      (p 0 * a 0 + p 1 * a 1 - p 2 * a 2) * ha
  rw [normFormula]
  nlinarith [mul_nonneg (sq_nonneg (2 * z ^ 2 - 3 / 4)) (dot_nonneg a),
    mul_nonneg (sq_nonneg z) (sq_nonneg cross), dot_nonneg a,
    congrArg (fun x : ℝ => 4 * z ^ 2 * x) crossFormula]

private lemma whitney_orthogonal (p a w : E 3) (ha : dot p a = 0) (hw : dot p w = 0) :
    dot (whitneyDiff p a) (rotate (whitneyDiff p w)) = 0 := by
  simp [dot, Fin.sum_univ_succ, whitneyDiff, rotate] at ha hw ⊢
  linear_combination a 2 * hw - w 2 * ha

private lemma coord_unit {n : ℕ} (p : E n) (hp : dot p p = 1) (i : Fin n) : |p i| ≤ 1 := by
  have hi := Finset.single_le_sum (f := fun j => p j * p j)
    (fun j _ => mul_self_nonneg (p j)) (Finset.mem_univ i)
  change p i * p i ≤ dot p p at hi
  rw [hp] at hi
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  nlinarith

private lemma error_bound (p v a : E 3) (hp : dot p p = 1) (hv : dot v v = 1) :
    let err := whitneyMix a v - dot v a • whitneyDiff p p
    dot err err ≤ 108 * dot a a := by
  dsimp only
  let err := whitneyMix a v - dot v a • whitneyDiff p p
  let s := |a 0| + |a 1| + |a 2|
  change dot err err ≤ 108 * dot a a
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have mul_bound {x y : ℝ} (hy : |y| ≤ 1) : |x * y| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  have hdot : |dot v a| ≤ s := by
    simp only [dot, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.succ_zero_eq_one', Fin.succ_one_eq_two']
    calc
      _ ≤ |v 0 * a 0| + (|v 1 * a 1| + |v 2 * a 2|) := by
        exact (abs_add_le _ _).trans (add_le_add (le_refl _) (abs_add_le _ _))
      _ ≤ s := by
        have h0 := mul_bound (x := a 0) (coord_unit v hv 0)
        have h1 := mul_bound (x := a 1) (coord_unit v hv 1)
        have h2 := mul_bound (x := a 2) (coord_unit v hv 2)
        rw [mul_comm (a 0)] at h0
        rw [mul_comm (a 1)] at h1
        rw [mul_comm (a 2)] at h2
        dsimp [s]
        linarith
  have hw (i : Fin 4) : |whitneyDiff p p i| ≤ 2 := by
    have hmul (i : Fin 3) : |p 2 * p i| ≤ 1 :=
      (mul_bound (coord_unit p hp i)).trans (coord_unit p hp 2)
    fin_cases i
    · simpa [whitneyDiff] using (coord_unit p hp 0).trans (by norm_num : (1 : ℝ) ≤ 2)
    · simpa [whitneyDiff] using (coord_unit p hp 1).trans (by norm_num : (1 : ℝ) ≤ 2)
    · simp [whitneyDiff]
      calc
        _ ≤ |p 2 * p 0| + |p 0 * p 2| := abs_add_le _ _
        _ ≤ 2 := by rw [mul_comm (p 0)]; linarith [hmul 0]
    · simp [whitneyDiff]
      calc
        _ ≤ |p 2 * p 1| + |p 1 * p 2| := abs_add_le _ _
        _ ≤ 2 := by rw [mul_comm (p 1)]; linarith [hmul 1]
  have hm (i : Fin 4) : |whitneyMix a v i| ≤ s := by
    fin_cases i
    · simpa [whitneyMix] using hs
    · simpa [whitneyMix] using hs
    · simp [whitneyMix]
      exact (abs_add_le _ _).trans (by
        dsimp [s]
        linarith [mul_bound (x := a 2) (coord_unit v hv 0),
          mul_bound (x := a 0) (coord_unit v hv 2), abs_nonneg (a 1)])
    · simp [whitneyMix]
      exact (abs_add_le _ _).trans (by
        dsimp [s]
        linarith [mul_bound (x := a 2) (coord_unit v hv 1),
          mul_bound (x := a 1) (coord_unit v hv 2), abs_nonneg (a 0)])
  have he (i : Fin 4) : |err i| ≤ 3 * s := by
    change |whitneyMix a v i - dot v a * whitneyDiff p p i| ≤ _
    calc
      _ ≤ |whitneyMix a v i| + |dot v a * whitneyDiff p p i| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (whitneyMix a v i) (-(dot v a * whitneyDiff p p i))
      _ ≤ 3 * s := by
        rw [abs_mul]
        have hprod := mul_le_mul hdot (hw i) (abs_nonneg (whitneyDiff p p i)) hs
        linarith [hm i]
  have heSq (i : Fin 4) : (err i) ^ 2 ≤ 9 * s ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (err i)) (by positivity : 0 ≤ 3 * s)).mpr (he i)
    rw [sq_abs] at hh
    nlinarith
  have hS : s ^ 2 ≤ 3 * dot a a := by
    have hA : dot a a = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
      simp [dot, Fin.sum_univ_succ]
      ring
    rw [hA]
    dsimp [s]
    nlinarith [sq_nonneg (|a 0| - |a 1|), sq_nonneg (|a 0| - |a 2|),
      sq_nonneg (|a 1| - |a 2|), sq_abs (a 0), sq_abs (a 1), sq_abs (a 2)]
  have hsum : dot err err = err 0 ^ 2 + err 1 ^ 2 + err 2 ^ 2 + err 3 ^ 2 := by
    simp [dot, Fin.sum_univ_succ]
    ring
  rw [hsum]
  linarith [heSq 0, heSq 1, heSq 2, heSq 3]

private lemma offset_kernel (p v a b : E 3) (hp : dot p p = 1) (hv : dot v v = 1)
    (ha : dot p a = 0) (hb : dot p b + dot v a = 0)
    (hk : whitneyDiff p a + (1 / 100 : ℝ) • rotate (whitneyDiff p b + whitneyMix a v) = 0) :
    a = 0 ∧ b = 0 := by
  -- Project the variation of the second column onto the tangent plane at p.
  let w := b + dot v a • p
  let err := whitneyMix a v - dot v a • whitneyDiff p p
  let u := (100 : ℝ) • whitneyDiff p a + rotate (whitneyDiff p w)
  have hw : dot p w = 0 := by
    simp [dot, Fin.sum_univ_succ, w] at hp hb ⊢
    linear_combination hb + (v 0 * a 0 + v 1 * a 1 + v 2 * a 2) * hp
  have heq : u = -rotate err := by
    funext i
    have hi := congrFun hk i
    fin_cases i <;>
      simp [u, w, err, whitneyDiff, whitneyMix, rotate] at hi ⊢ <;> linarith
  have horth := whitney_orthogonal p a w ha hw
  have hnorm :
      dot u u = 10000 * dot (whitneyDiff p a) (whitneyDiff p a) +
        dot (whitneyDiff p w) (whitneyDiff p w) := by
    simp [u, dot, Fin.sum_univ_succ, rotate, Matrix.vecHead, Matrix.vecTail] at horth ⊢
    linear_combination 200 * horth
  have herr : dot u u = dot err err := by
    rw [heq]
    simp [dot, Fin.sum_univ_succ, rotate]
    ring
  -- The tangential term dominates the error unless the first variation vanishes.
  have haz : dot a a = 0 := by
    linarith [whitney_bound p a hp ha, dot_nonneg a, dot_nonneg (whitneyDiff p w),
      error_bound p v a hp hv]
  have ha0 := dot_eq_zero haz
  have hwz : dot w w = 0 := by
    have hu0 : dot u u = 0 := by
      rw [herr]
      simp [err, ha0, dot, whitneyMix, Fin.sum_univ_succ]
    linarith [whitney_bound p w hp hw, dot_nonneg w, dot_nonneg (whitneyDiff p a)]
  exact ⟨ha0, by simpa [w, ha0, dot] using dot_eq_zero hwz⟩

private lemma column_unit₁ (q : E 4) (hq : dot q q = 1) :
    dot (firstColumn q) (firstColumn q) = 1 := by
  calc
    _ = dot q q ^ 2 := by simp [dot, firstColumn, Fin.sum_univ_succ]; ring
    _ = 1 := by rw [hq]; norm_num

private lemma column_unit₂ (q : E 4) (hq : dot q q = 1) :
    dot (secondColumn q) (secondColumn q) = 1 := by
  calc
    _ = dot q q ^ 2 := by simp [dot, secondColumn, Fin.sum_univ_succ]; ring
    _ = 1 := by rw [hq]; norm_num

private lemma column_tangent (q h : E 4) (ht : dot q h = 0) :
    dot (firstColumn q) (firstSlope q h) = 0 := by
  calc
    _ = 2 * dot q q * dot q h := by
      simp [dot, firstColumn, firstSlope, Fin.sum_univ_succ]
      ring
    _ = 0 := by rw [ht, mul_zero]

private lemma column_cross (q h : E 4) :
    dot (firstColumn q) (secondSlope q h) + dot (secondColumn q) (firstSlope q h) = 0 := by
  simp [dot, firstColumn, secondColumn, firstSlope, secondSlope, Fin.sum_univ_succ]
  ring

private lemma slopes_injective (q h : E 4) (hq : dot q q = 1)
    (h₁ : firstSlope q h = 0) (h₂ : secondSlope q h = 0) : h = 0 := by
  let r := q 0 * h 3 - q 1 * h 2 + q 2 * h 1 - q 3 * h 0
  have ident :
      dot (firstSlope q h) (firstSlope q h) + dot (secondSlope q h) (secondSlope q h) =
        4 * dot q q * dot h h + 4 * dot q h ^ 2 + 4 * r ^ 2 := by
    simp [dot, firstSlope, secondSlope, Fin.sum_univ_succ, r]
    ring
  simp [h₁, h₂, hq, show dot (0 : E 3) 0 = 0 by simp [dot]] at ident
  apply dot_eq_zero
  linarith [dot_nonneg h, sq_nonneg (dot q h), sq_nonneg r]

private lemma immersion3_ok : IsCoverImmersion (n := 3) immersion3 := by
  refine ⟨?_, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [immersion3, firstColumn, secondColumn, div_eq_mul_inv] <;> fun_prop
  · intro x
    funext i
    fin_cases i <;> simp [immersion3, firstColumn, secondColumn]
  · intro q h hq ht hk
    rw [(immersion3Line q h).deriv] at hk
    obtain ⟨h₁, h₂⟩ := offset_kernel _ _ _ _ (column_unit₁ q hq) (column_unit₂ q hq)
      (column_tangent q h ht) (column_cross q h) hk
    exact slopes_injective q h hq h₁ h₂

end OMA.P_mo_344742

theorem OMA.solution : type_of% @OMA.S_mo_344742.main :=
  ⟨OMA.P_mo_344742.immersion3_ok, OMA.P_mo_344742.immersion4_ok⟩
