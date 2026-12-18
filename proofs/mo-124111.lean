import OMAStatements.S_mo_124111

open OMA.S_mo_124111

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hp hd
  have htop := hp.coeff_natDegree
  rw [hd] at htop
  have he (x : ℝ) := Polynomial.eval_eq_sum_range (p := p) x
  simp only [hd] at he
  by_contra! h
  have left := (abs_lt.mp (h (-1) (by constructor <;> norm_num))).1
  have left' := (abs_lt.mp (h (-1) (by constructor <;> norm_num))).2
  have right := (abs_lt.mp (h 1 (by constructor <;> norm_num))).2
  simp at hn
  rcases hn with rfl | rfl | rfl
  · have hm := he (-1)
    have hr := he 1
    norm_num [Finset.sum_range_succ, htop] at hm hr left right
    linarith only [hm, hr, left, right]
  · have hm := he (-1)
    have hz := he 0
    have hr := he 1
    have lo := (abs_lt.mp (h 0 (by constructor <;> norm_num))).1
    norm_num [Finset.sum_range_succ, htop] at hm hz hr lo left' right
    linarith only [hm, hz, hr, lo, left', right]
  · have hm := he (-1)
    have ha := he (-(1 / 2))
    have hb := he (1 / 2)
    have hr := he 1
    have a := (abs_lt.mp (h (-(1 / 2)) (by constructor <;> norm_num))).2
    have b := (abs_lt.mp (h (1 / 2) (by constructor <;> norm_num))).1
    norm_num [Finset.sum_range_succ, htop] at hm ha hb hr a b left right
    linarith only [hm, ha, hb, hr, a, b, left, right]
