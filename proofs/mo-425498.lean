import OMAStatements.S_mo_425498

open OMA.S_mo_425498

namespace OMA.P_mo_425498

lemma interpolate (a b z p q r s : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hd : (p = q ∧ r = s) ∨ (p + q = 1 ∧ r + s = 1))
    (hl : a*p+b*q ≤ z) (hu : z ≤ a*r+b*s) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      (u = v ∨ u+v = 1) ∧ a*u+b*v = z := by
  rcases lt_or_eq_of_le (hl.trans hu) with h | h
  · let t := (z - (a*p+b*q)) / ((a*r+b*s) - (a*p+b*q))
    have hdpos : 0 < (a*r+b*s) - (a*p+b*q) := sub_pos.mpr h
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hdpos.le
    have ht1 : t ≤ 1 := (div_le_one hdpos).mpr (sub_le_sub_right hu _)
    have hb : ∀ i j : ℝ, i ∈ Set.Icc (0 : ℝ) 1 → j ∈ Set.Icc (0 : ℝ) 1 →
        (1-t)*i+t*j ∈ Set.Icc (0 : ℝ) 1 := by
      intro i j hi hj
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hi.1) (mul_nonneg ht0 hj.1)
      · calc
          (1-t)*i+t*j ≤ (1-t)*1+t*1 :=
            add_le_add (mul_le_mul_of_nonneg_left hi.2 (sub_nonneg.mpr ht1))
              (mul_le_mul_of_nonneg_left hj.2 ht0)
          _ = 1 := by ring
    have hU := hb p r hp hr
    have hV := hb q s hq hs
    refine ⟨_, _, hU.1, hU.2, hV.1, hV.2, ?_, ?_⟩
    · rcases hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl (by rw [h₁, h₂])
      · right
        calc
          (1-t)*p+t*r + ((1-t)*q+t*s) = (1-t)*(p+q)+t*(r+s) := by ring
          _ = 1 := by rw [h₁, h₂]; ring
    · have he : t * ((a*r+b*s) - (a*p+b*q)) = z - (a*p+b*q) :=
        div_mul_cancel₀ _ hdpos.ne'
      linear_combination he
  · refine ⟨p, q, hp.1, hp.2, hq.1, hq.2, hd.elim (fun x => Or.inl x.1)
      (fun x => Or.inr x.1), le_antisymm hl (hu.trans_eq h.symm)⟩

end OMA.P_mo_425498

open OMA.P_mo_425498

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx0 hx1 hy0 hy1
    have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · apply interpolate a b _ 0 0 1 1 h0 h0 h1 h1 (Or.inl ⟨rfl, rfl⟩)
      · simpa using add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
      · exact add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
    · have hb' := (lt_of_not_ge hb).le
      apply interpolate a b _ 0 1 1 0 h0 h1 h1 h0 (Or.inr (by norm_num))
      · exact add_le_add (mul_le_mul_of_nonneg_left hx0 ha) (mul_le_mul_of_nonpos_left hy1 hb')
      · exact add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonpos_left hy0 hb')
    · have ha' := (lt_of_not_ge ha).le
      apply interpolate a b _ 1 0 0 1 h1 h0 h0 h1 (Or.inr (by norm_num))
      · exact add_le_add (mul_le_mul_of_nonpos_left hx1 ha') (mul_le_mul_of_nonneg_left hy0 hb)
      · exact add_le_add (mul_le_mul_of_nonpos_left hx0 ha') (mul_le_mul_of_nonneg_left hy1 hb)
    · have ha' := (lt_of_not_ge ha).le
      have hb' := (lt_of_not_ge hb).le
      apply interpolate a b _ 1 1 0 0 h1 h1 h0 h0 (Or.inl ⟨rfl, rfl⟩)
      · exact add_le_add (mul_le_mul_of_nonpos_left hx1 ha') (mul_le_mul_of_nonpos_left hy1 hb')
      · exact add_le_add (mul_le_mul_of_nonpos_left hx0 ha') (mul_le_mul_of_nonpos_left hy0 hb')
  · have h : Real.sqrt 2 < 2 := by
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      by_contra! hn
      nlinarith
    linarith
