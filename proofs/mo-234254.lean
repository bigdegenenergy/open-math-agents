import OMAStatements.S_mo_234254

open MvPolynomial OMA.S_mo_234254

namespace OMA.P_mo_234254

noncomputable def polys : System
  | .linear => X 0 + X 1 + C (-1)
  | .quadratic i => X (Fin.natAdd 2 i) ^ 2
  | .cubic i => X 0 ^ 2 * X 1 + C (i.val : ℂ) * X 2
  | .quartic i => X 2 ^ 4 + C (i.val : ℂ) * X 3

lemma degree_profile (e : Equation) : (polys e).totalDegree = degree e := by
  cases e with
  | linear =>
    let L : MvPolynomial (Fin 9) ℂ := X 0 + X 1
    have hL : L.totalDegree = 1 := by
      apply ((isHomogeneous_X ℂ (0 : Fin 9)).add (isHomogeneous_X ℂ 1)).totalDegree
      intro h
      have he := congrArg (eval (fun _ : Fin 9 => (1 : ℂ))) h
      norm_num at he
    change (L + C (-1)).totalDegree = 1
    rw [totalDegree_add_eq_left_of_totalDegree_lt, hL]
    simp [hL]
  | quadratic i =>
    exact totalDegree_X_pow _ _
  | cubic i =>
    let M : MvPolynomial (Fin 9) ℂ := X 0 ^ 2 * X 1
    have hM : M.totalDegree = 3 := by
      apply ((isHomogeneous_X_pow (R := ℂ) (0 : Fin 9) 2).mul
        (isHomogeneous_X ℂ 1)).totalDegree
      intro h
      have he := congrArg (eval (fun _ : Fin 9 => (1 : ℂ))) h
      norm_num at he
    change (M + C (i.val : ℂ) * X 2).totalDegree = 3
    have hlow : (C (i.val : ℂ) * X (2 : Fin 9)).totalDegree < M.totalDegree := by
      rw [hM]
      exact lt_of_le_of_lt (isHomogeneous_C_mul_X _ _).totalDegree_le (by decide)
    exact (totalDegree_add_eq_left_of_totalDegree_lt hlow).trans hM
  | quartic i =>
    change (X (2 : Fin 9) ^ 4 + C (i.val : ℂ) * X 3).totalDegree = 4
    have htop : (X (R := ℂ) (2 : Fin 9) ^ 4).totalDegree = 4 := totalDegree_X_pow _ _
    have hlow : (C (i.val : ℂ) * X (3 : Fin 9)).totalDegree <
        (X (R := ℂ) (2 : Fin 9) ^ 4).totalDegree := by
      rw [htop]
      exact lt_of_le_of_lt (isHomogeneous_C_mul_X _ _).totalDegree_le (by decide)
    exact (totalDegree_add_eq_left_of_totalDegree_lt hlow).trans htop

def unitPoint (i : Fin 9) : Point := fun j => if j = i then 1 else 0

lemma unitPoint_tail {i : Fin 9} (hi : i.val < 2) (j : Fin 7) :
    unitPoint i (Fin.natAdd 2 j) = 0 := by
  apply if_neg
  intro h
  have hv := congrArg Fin.val h
  change 2 + j.val = i.val at hv
  omega

lemma unitPoint_swap : unitPoint 0 ∘ Equiv.swap (0 : Fin 9) 1 = unitPoint 1 := by
  funext j
  simp only [Function.comp_apply, unitPoint]
  have h : Equiv.swap (0 : Fin 9) 1 j = 0 ↔ j = 1 := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  simp only [h]

lemma eq_point_of_coords {x y : Point} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (htail : ∀ j : Fin 7, x (Fin.natAdd 2 j) = y (Fin.natAdd 2 j)) : x = y := by
  funext j
  refine Fin.addCases (m := 2) (n := 7) (motive := fun i => x i = y i) ?_ htail j
  intro i
  fin_cases i
  · exact h0
  · exact h1

lemma satisfies {x : Point} (hlin : x 0 + x 1 = 1) (hcub : x 0 ^ 2 * x 1 = 0)
    (hz : ∀ j : Fin 7, x (Fin.natAdd 2 j) = 0) : x ∈ zeros polys := by
  have hx2 : x 2 = 0 := hz 0
  have hx3 : x 3 = 0 := hz 1
  show ∀ e, eval x (polys e) = 0
  intro e
  cases e with
  | linear => simp [polys, hlin]
  | quadratic i => simp [polys, hz]
  | cubic i => simp [polys, hcub, hx2]
  | quartic i => simp [polys, hx2, hx3]

lemma zeros_polys : zeros polys = {unitPoint 0, unitPoint 1} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hz (j : Fin 7) : x (Fin.natAdd 2 j) = 0 := by
      have h : x (Fin.natAdd 2 j) ^ 2 = 0 := by
        simpa [polys] using hx (.quadratic j)
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h
    have hx2 : x 2 = 0 := hz 0
    have hlin0 : x 0 + x 1 + (-1 : ℂ) = 0 := by
      simpa [polys] using hx .linear
    have hlin : x 0 + x 1 = 1 := by linear_combination hlin0
    have hcub : x 0 ^ 2 * x 1 = 0 := by
      simpa [polys, hx2] using hx (.cubic 0)
    rcases mul_eq_zero.mp hcub with h0 | h1
    · have hx0 : x 0 = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp h0
      have hx1 : x 1 = 1 := by simpa [hx0] using hlin
      right
      apply eq_point_of_coords
      · simpa [unitPoint] using hx0
      · simpa [unitPoint] using hx1
      · intro j
        rw [hz, unitPoint_tail (by decide)]
    · have hx0 : x 0 = 1 := by simpa [h1] using hlin
      left
      apply eq_point_of_coords
      · simpa [unitPoint] using hx0
      · simpa [unitPoint] using h1
      · intro j
        rw [hz, unitPoint_tail (by decide)]
  · rintro (rfl | rfl)
    · exact satisfies (by norm_num [unitPoint]) (by norm_num [unitPoint])
        (unitPoint_tail (by decide))
    · exact satisfies (by norm_num [unitPoint]) (by norm_num [unitPoint])
        (unitPoint_tail (by decide))

lemma empty_fiber (a : Point) (ha : a 2 ≠ 0) (t : ℂ) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    fiber polys a t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let r : ℂ := 1 - t
  have hr : r ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  have hr1 : r - 1 ≠ 0 := by
    change 1 - t - 1 ≠ 0
    rw [show 1 - t - 1 = -t by ring]
    exact neg_ne_zero.mpr ht0
  have h2 : x 2 ^ 2 = r * a 2 ^ 2 := by
    simpa [polys, r] using hx (.quadratic 0)
  have h4 : x 2 ^ 4 = r * a 2 ^ 4 := by
    simpa [polys, r] using hx (.quartic 0)
  have hbad : r * (r - 1) * a 2 ^ 4 = 0 := by
    calc
      r * (r - 1) * a 2 ^ 4 = (r * a 2 ^ 2) ^ 2 - r * a 2 ^ 4 := by ring
      _ = 0 := by rw [← h2, ← h4]; ring
  exact (mul_ne_zero (mul_ne_zero hr hr1) (pow_ne_zero _ ha)) hbad

end OMA.P_mo_234254

open OMA.P_mo_234254

theorem OMA.solution : type_of% @OMA.S_mo_234254.main := by
  refine ⟨polys, unitPoint 0, degree_profile, ?_, ?_, ?_⟩
  · rw [unitPoint_swap]
    intro h
    have he := congrFun h 0
    norm_num [unitPoint] at he
  · rw [unitPoint_swap]
    exact zeros_polys
  · intro a
    refine ⟨?_, empty_fiber a⟩
    show ∀ e, eval a (polys e) = (1 - (0 : ℂ)) * eval a (polys e)
    simp
