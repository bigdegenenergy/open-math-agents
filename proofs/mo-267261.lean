import OMAStatements.S_mo_267261

open OMA.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hgeom : HasSum (fun n : ℕ => Real.exp (-t) ^ n) (1 / (1 - Real.exp (-t))) := by
    simpa [one_div] using hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le hlt
  have hprod : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : Real.exp (t / 2) - Real.exp (-(t / 2)) =
      Real.exp (t / 2) * (1 - Real.exp (-t)) := by
    rw [mul_sub, mul_one, hprod]
  have hfraction : 1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [hden]
    field_simp [ne_of_gt (Real.exp_pos (t / 2)), ne_of_gt (sub_pos.mpr hlt)]
  refine ⟨?_, hfraction, ?_⟩
  · simpa only [← mul_neg, Real.exp_nat_mul] using hgeom
  · rw [hfraction, Real.sinh_eq]
    congr 1
    ring
