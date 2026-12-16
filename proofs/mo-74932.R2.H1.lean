import OMAReductions.R_mo_74932_R2

/- Credit: @bigdegenenergy. -/

open scoped BigOperators

private lemma digit_block (d : Fin 5) (a : ℤ) :
    (∑ i : Fin 4, (if i.val < d.val then a else 0) ^ 4) = (d.val : ℤ) * a ^ 4 := by
  have hd : d.val ≤ 4 := Nat.le_of_lt_succ d.isLt
  generalize d.val = k at hd ⊢
  interval_cases k <;> norm_num [Fin.sum_univ_four] <;> ring

theorem OMA.solution : OMA.R_mo_74932_R2.H1 := by
  intro d q
  let u (r i : Fin 4) : ℤ := if i.val < (d r).val then 5 ^ q r else 0
  have h (r : Fin 4) :
      ((d r).val : ℤ) * (5 : ℤ) ^ (4 * q r + r.val) =
        (5 : ℤ) ^ r.val * (∑ i, u r i ^ 4) := by
    have hs : (∑ i, u r i ^ 4) = ((d r).val : ℤ) * ((5 : ℤ) ^ q r) ^ 4 :=
      digit_block (d r) (5 ^ q r)
    rw [hs, pow_add, Nat.mul_comm 4 (q r), pow_mul]
    ring
  refine ⟨u 0, u 1, u 2, u 3, ?_⟩
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h]
  rw [Fin.sum_univ_four]
  norm_num
