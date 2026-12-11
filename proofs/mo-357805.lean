import OMAStatements.S_mo_357805

open OMA.S_mo_357805 Set

namespace OMA.P_mo_357805

lemma constant_on_unit {f : ℝ → ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 s) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = f 0 :=
  constant_of_has_deriv_right_zero
    (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)

lemma domain_iff (p v : ℝ × ℝ) (hp : 0 < p.2) :
    InExpDomain p v ↔ 0 < p.2 + v.2 := by
  constructor
  · rintro ⟨x, t, vx, vt, hx, ht, hvx, hvt, h⟩
    have hvel := constant_on_unit (fun s hs => (h s hs).2.2.2.2)
    have hpos : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun u => t u - u * v.2) 0 s := by
      intro s hs
      have hd := (h s hs).2.2.1
      rw [hvel s hs, hvt] at hd
      simpa only [sub_self] using hd.fun_sub (hasDerivAt_mul_const v.2)
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have he := constant_on_unit hpos 1 h1
    have hp1 := (h 1 h1).1
    simp only [one_mul, zero_mul, sub_zero, ht] at he
    linarith
  · intro hend
    refine ⟨fun s => p.1 + s * v.1, fun s => p.2 + s * v.2,
      fun _ => v.1, fun _ => v.2, by simp, by simp, rfl, rfl, ?_⟩
    intro s hs
    refine ⟨?_, (hasDerivAt_mul_const v.1).const_add p.1,
      (hasDerivAt_mul_const v.2).const_add p.2,
      hasDerivAt_const s v.1, hasDerivAt_const s v.2⟩
    by_cases hv : 0 ≤ v.2
    · exact add_pos_of_pos_of_nonneg hp (mul_nonneg hs.1 hv)
    · have hmul := mul_nonneg (sub_nonneg.mpr hs.2) (neg_nonneg.mpr (le_of_not_ge hv))
      nlinarith only [hmul, hend]

lemma vertical_small {a r : ℝ} (ha : 0 < a) (har : a < r) :
    ((0, -a) : ℝ × ℝ).1 ^ 2 + ((0, -a) : ℝ × ℝ).2 ^ 2 < r ^ 2 := by
  change (0 : ℝ) ^ 2 + (-a) ^ 2 < r ^ 2
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
    (sq_lt_sq' (a := -a) (b := r) (by linarith) (by linarith))

end OMA.P_mo_357805

theorem OMA.solution : type_of% @OMA.S_mo_357805.main := by
  open OMA.P_mo_357805 in
  refine ⟨domain_iff, ?_, ?_⟩
  · intro p hp r hr
    constructor
    · intro h
      by_contra! hpr
      have hd := (domain_iff p (0, -p.2) hp).mp (h _ (vertical_small hp hpr))
      change 0 < p.2 + -p.2 at hd
      linarith
    · intro hrp v hv
      have hsq : v.2 ^ 2 < r ^ 2 := by linarith [sq_nonneg v.1]
      have hlo := (abs_lt_of_sq_lt_sq' hsq hr).1
      exact (domain_iff p v hp).mpr (by linarith)
  · intro r hr
    have ha : 0 < r / 2 := by linarith
    refine ⟨(0, r / 2), (0, -(r / 2)), ha, vertical_small ha (by linarith), ?_⟩
    intro hd
    have hx := (domain_iff (0, r / 2) (0, -(r / 2)) ha).mp hd
    change 0 < r / 2 + -(r / 2) at hx
    linarith
