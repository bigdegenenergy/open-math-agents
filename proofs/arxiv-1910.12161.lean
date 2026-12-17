import OMAStatements.S_arxiv_1910_12161

open OMA.S_arxiv_1910_12161

namespace OMA.P_arxiv_1910_12161

open Polynomial

theorem aux (c z : ℂ) (s : Multiset ℂ) :
    (C c * (s.map fun a => X - C a).prod).eval z ≠ 0 →
    (C c * (s.map fun a => X - C a).prod).derivative.eval z /
      (C c * (s.map fun a => X - C a).prod).eval z = (s.map fun w ↦ 1 / (z - w)).sum := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    have e : C c * ((a ::ₘ s).map fun a => X - C a).prod
        = (X - C a) * (C c * (s.map fun a => X - C a).prod) := by
      rw [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [e] at h ⊢
    set Q := C c * (s.map fun a => X - C a).prod with hQ
    rw [eval_mul] at h
    have h1 : eval z (X - C a) ≠ 0 := left_ne_zero_of_mul h
    have h2 : eval z Q ≠ 0 := right_ne_zero_of_mul h
    have hza : z - a ≠ 0 := by simpa using h1
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih h2, derivative_mul]
    simp only [eval_add, eval_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      eval_sub, eval_X, eval_C, one_mul]
    field_simp

end OMA.P_arxiv_1910_12161

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12161.main := by
  intro p z hp
  have hc := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have := OMA.P_arxiv_1910_12161.aux p.leadingCoeff z p.roots (by rw [hc]; exact hp)
  rw [hc] at this
  exact this
