import OMAStatements.S_mo_171803

open OMA.S_mo_171803

namespace OMA.P_mo_171803

lemma height_sq (i : Fin 3) (b : Bool) (x : Point) :
    height i b x ^ 2 = (x i) ^ 2 := by
  cases b <;> simp [height]

lemma coord_sq_lt {i j : Fin 3} {b : Bool} {x : Point}
    (h : cone i b x) (hj : j ≠ i) : (x j)^2 < (x i)^2 := by
  rw [← height_sq i b x]
  exact lt_of_le_of_lt
    (Finset.single_le_sum (f := fun k => (x k)^2) (fun k _ => sq_nonneg (x k))
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
    h.2.2

lemma coord_abs_lt_one {i : Fin 3} {b : Bool} {x : Point}
    (h : cone i b x) (j : Fin 3) : |x j| < 1 := by
  have hi : |x i| < 1 := by
    have he : |x i| = height i b x := by
      cases b
      · have hp : 0 < -x i := h.1
        rw [abs_of_neg (neg_pos.mp hp)]
        rfl
      · have hp : 0 < x i := h.1
        rw [abs_of_pos hp]
        rfl
    rw [he]
    exact h.2.1
  by_cases hj : j = i
  · simpa only [hj] using hi
  · exact (sq_lt_sq.mp (coord_sq_lt h hj)).trans hi

end OMA.P_mo_171803

open OMA.P_mo_171803

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  constructor
  · rintro ⟨c, i, b⟩ ⟨d, j, e⟩ hne x ⟨hc, hd⟩
    change cone i b (fun k => x k - 2 * (c k : ℝ)) at hc
    change cone j e (fun k => x k - 2 * (d k : ℝ)) at hd
    have hcd : c = d := by
      funext k
      have hc' := abs_lt.mp (coord_abs_lt_one hc k)
      have hd' := abs_lt.mp (coord_abs_lt_one hd k)
      have h₁ : (c k : ℝ) < (d k : ℝ) + 1 := by
        linarith [hc'.1, hd'.2]
      have h₂ : (d k : ℝ) < (c k : ℝ) + 1 := by
        linarith [hd'.1, hc'.2]
      have h₁' : c k < d k + 1 := by exact_mod_cast h₁
      have h₂' : d k < c k + 1 := by exact_mod_cast h₂
      omega
    subst d
    have hij : i = j := by
      by_contra h
      exact (lt_asymm (coord_sq_lt hc (Ne.symm h))) (coord_sq_lt hd h)
    subst j
    apply hne
    have hbe : b = e := by
      have hb := hc.1
      have he := hd.1
      cases b <;> cases e <;> simp [height] at hb he ⊢ <;> linarith
    subst e
    rfl
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num <;> ring
