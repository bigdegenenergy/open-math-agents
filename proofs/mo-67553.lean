import OMAStatements.S_mo_67553

open OMA.S_mo_67553

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  constructor
  · intro R _ fx gx a b
    ring
  · intro n hn f g
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    let a : ℝ := (∑ j, f j) / n
    let b : ℝ := (∑ j, g j) / n
    change (∑ i, (f i - a) * (g i - b)) / n = (∑ i, f i * g i) / n - a * b
    have expand (i : Fin n) :
        (f i - a) * (g i - b) = f i * g i - f i * b - a * g i + a * b := by
      ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp [a, b]
    field_simp [hn'] <;> ring
