import OMAStatements.S_mo_397275

open OMA.S_mo_397275

namespace OMA.P_mo_397275

lemma pos_zero' {d n : ℕ} (x : Fin d → ℤ) (s : Fin n → Dir d) :
    pos x s 0 = x := by
  simp [pos]

lemma pos_cons' {d n : ℕ} (x : Fin d → ℤ) (e : Dir d) (s : Fin n → Dir d)
    (k : ℕ) : pos x (Fin.cons e s) (k + 1) = pos (x + step e) s k := by
  unfold pos
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, if_true, Fin.cons_zero, Fin.val_succ,
    Nat.add_lt_add_iff_right, Fin.cons_succ, add_assoc]

lemma sum_cons' {d n : ℕ} (G : (Fin (n + 1) → Dir d) → ℝ) :
    (∑ s : Fin (n + 1) → Dir d, G s) =
      ∑ e : Dir d, ∑ s : Fin n → Dir d, G (Fin.cons e s) := by
  calc
    _ = ∑ p : Dir d × (Fin n → Dir d), G (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Dir d))
        _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

end OMA.P_mo_397275

open OMA.P_mo_397275

theorem OMA.solution : type_of% @OMA.S_mo_397275.main := by
  classical
  intro d V f n
  induction n with
  | zero =>
    intro x
    simp [pos]
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', T]
    simp_rw [ih]
    rw [sum_cons']
    simp_rw [Fin.prod_univ_succ, Fin.val_zero, pos_zero', Fin.val_succ, pos_cons']
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [pow_succ, ← one_div_mul_one_div]
    ring
