import OMAStatements.S_mo_307791
import Mathlib.Tactic

open OMA.S_mo_307791
open Polynomial

namespace OMA.P_mo_307791

lemma multiplicity_cube (f : Polynomial ℂ) (hf : f ≠ 0) :
    rootMultiplicity 0 (f ^ 3) = 3 * rootMultiplicity 0 f := by
  rw [show f ^ 3 = f * f * f by simp only [pow_succ, pow_zero, one_mul],
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hf hf) hf),
    rootMultiplicity_mul (mul_ne_zero hf hf)]
  omega

end OMA.P_mo_307791

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307791.main) := by
  rintro ⟨p, q, hq, heq⟩
  have ha : (X + 3 : Polynomial ℂ).eval 0 ≠ 0 := by
    norm_num [eval_add, eval_X, eval_natCast]
  have hb : (X + 27 : Polynomial ℂ).eval 0 ≠ 0 := by
    norm_num [eval_add, eval_X, eval_natCast]
  have ha0 : (X + 3 : Polynomial ℂ) ≠ 0 := by
    intro h
    exact ha (by simp [h])
  have hb0 : (X + 27 : Polynomial ℂ) ≠ 0 := by
    intro h
    exact hb (by simp [h])
  have hleft := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ha0) hb0) (pow_ne_zero 3 hq)
  have hp : p ≠ 0 := by
    intro h
    apply hleft
    rw [heq, h]
    simp
  have haM : rootMultiplicity (0 : ℂ) (X + 3) = 0 :=
    rootMultiplicity_eq_zero ha
  have hbM : rootMultiplicity (0 : ℂ) (X + 27) = 0 :=
    rootMultiplicity_eq_zero hb
  have hXM : rootMultiplicity (0 : ℂ) X = 1 := by
    simpa using (rootMultiplicity_X_sub_C_self (x := (0 : ℂ)))
  have hm := congrArg (rootMultiplicity (0 : ℂ)) heq
  rw [rootMultiplicity_mul hleft,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 ha0) hb0),
    rootMultiplicity_mul (mul_ne_zero X_ne_zero (pow_ne_zero 3 hp)),
    OMA.P_mo_307791.multiplicity_cube _ ha0,
    OMA.P_mo_307791.multiplicity_cube _ hq,
    OMA.P_mo_307791.multiplicity_cube _ hp, haM, hbM, hXM] at hm
  omega
