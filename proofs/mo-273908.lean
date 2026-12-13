import OMAStatements.S_mo_273908
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open OMA.S_mo_273908

theorem OMA.solution : type_of% @OMA.S_mo_273908.main := by
  constructor
  · intro E _ _ n p A B hn hp
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    let f := fun t : ℝ => (n : ℝ) + ‖A + t • B‖ ^ 2
    have hzero : f 0 = (n : ℝ) + ‖A‖ ^ 2 := by simp [f]
    have hpos : 0 < f 0 := by
      rw [hzero]
      positivity
    have hlinear := (hasDerivAt_id' (x := (0 : ℝ))).const_mul (2 * inner ℝ A B)
    have hquad := ((hasDerivAt_id' (x := (0 : ℝ))).pow 2).mul_const (‖B‖ ^ 2)
    have hpoly : HasDerivAt
        (fun t : ℝ => (n : ℝ) + (‖A‖ ^ 2 + (2 * inner ℝ A B) * t + t ^ 2 * ‖B‖ ^ 2))
        (2 * inner ℝ A B) 0 := by
      simpa using ((hlinear.const_add (‖A‖ ^ 2)).add hquad).const_add (n : ℝ)
    have hf : HasDerivAt f (2 * inner ℝ A B) 0 := by
      have heq : f = fun t : ℝ =>
          (n : ℝ) + (‖A‖ ^ 2 + (2 * inner ℝ A B) * t + t ^ 2 * ‖B‖ ^ 2) := by
        funext t
        dsimp [f]
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      rw [heq]
      exact hpoly
    have hd := (hf.rpow_const (p := p / 2) (Or.inl hpos.ne')).const_mul (1 / p)
    change HasDerivAt (fun t : ℝ => (1 / p) * f t ^ (p / 2)) _ 0
    have hcoeff : (1 / p) * ((2 * inner ℝ A B) * (p / 2) * f 0 ^ (p / 2 - 1)) =
        ((n : ℝ) + ‖A‖ ^ 2) ^ (p / 2 - 1) * inner ℝ A B := by
      rw [hzero]
      field_simp [hp.ne'] <;> ring
    rw [hcoeff] at hd
    exact hd
  · intro E _ _ x w hx
    have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    constructor
    · intro hw
      let v := w - (inner ℝ w x) • x
      have hxv : inner ℝ x v = 0 := by
        dsimp [v]
        rw [inner_sub_right, real_inner_smul_right, hxx, mul_one, real_inner_comm x w, sub_self]
      have hv : v = 0 := inner_self_eq_zero.mp (by
        change inner ℝ (w - (inner ℝ w x) • x) v = 0
        rw [inner_sub_left, real_inner_smul_left, hxv, hw v hxv, mul_zero, sub_zero])
      exact sub_eq_zero.mp hv
    · intro hw v hxv
      calc
        inner ℝ w v = inner ℝ ((inner ℝ w x) • x) v :=
          congrArg (fun u => inner ℝ u v) hw
        _ = 0 := by rw [real_inner_smul_left, hxv, mul_zero]
