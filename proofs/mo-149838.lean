import OMAStatements.S_mo_149838

open OMA.S_mo_149838

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149838.main) := by
  rintro ⟨x, hx, _, hd⟩
  let P : ℂ := ∏ i, x i
  have h (i : Fin 5) : x i ^ 5 = -P := by
    have he : (∏ j ∈ Finset.univ.erase i, x j) * x i = P :=
      Finset.prod_erase_mul Finset.univ x (Finset.mem_univ i)
    linear_combination (x i / 5) * hd i - he
  have hp : P ^ 5 = (-P) ^ 5 := by
    calc
      P ^ 5 = ∏ i, x i ^ 5 := (Finset.prod_pow Finset.univ 5 x).symm
      _ = (-P) ^ 5 := by simp [h]
  have hp' : (2 : ℂ) * P ^ 5 = 0 := by linear_combination hp
  have hp0 : P ^ 5 = 0 := (mul_eq_zero.mp hp').resolve_left (by norm_num)
  have hz : P = 0 := by
    by_contra hn
    exact (pow_ne_zero 5 hn) hp0
  apply hx
  funext i
  have hi := h i
  rw [hz, neg_zero] at hi
  by_contra hn
  exact (pow_ne_zero 5 hn) hi
