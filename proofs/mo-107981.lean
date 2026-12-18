import OMAStatements.S_mo_107981

namespace OMA.P_mo_107981

theorem root (a b x : ℝ) (ha : 0 < a) (hx : x ^ 2 = 1 - 4 * a * b) :
    (1 + x) / (2 * a) = b + a * ((1 + x) / (2 * a)) ^ 2 := by
  have h : (1 + x) * (2 * a) = b * (2 * a) ^ 2 + a * (1 + x) ^ 2 := by
    linear_combination -a * hx
  calc
    (1 + x) / (2 * a) = ((1 + x) * (2 * a)) / (2 * a) ^ 2 := by
      field_simp [ha.ne'] <;> ring
    _ = (b * (2 * a) ^ 2 + a * (1 + x) ^ 2) / (2 * a) ^ 2 := by rw [h]
    _ = b + a * ((1 + x) / (2 * a)) ^ 2 := by
      field_simp [ha.ne'] <;> ring

end OMA.P_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hdisc
  let d := Real.sqrt (1 - 4 * p * q * s ^ 2)
  have hd : d ^ 2 = 1 - 4 * (q * s) * (p * s) := by
    change Real.sqrt (1 - 4 * p * q * s ^ 2) ^ 2 = _
    rw [Real.sq_sqrt hdisc]
    ring
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hn : (-d) ^ 2 = 1 - 4 * (q * s) * (p * s) := by
    simpa only [neg_sq] using hd
  change (1 - d) / (2 * q * s) = _ ∧ (1 + d) / (2 * q * s) = _ ∧ _
  rw [show 2 * q * s = 2 * (q * s) by ring, sub_eq_add_neg]
  refine ⟨OMA.P_mo_107981.root _ _ _ hqs hn, OMA.P_mo_107981.root _ _ _ hqs hd, ?_⟩
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
