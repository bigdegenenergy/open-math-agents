import OMAStatements.S_mo_489671
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Tactic

open OMA.S_mo_489671

namespace OMA.P_mo_489671

open MvPolynomial TrivSqZeroExt

abbrev R := MvPolynomial (Fin 3) ℚ
abbrev A := TrivSqZeroExt R R

noncomputable def determinant (i j : Fin 3) (a b : R) : R :=
  pderiv i a * pderiv j b - pderiv j a * pderiv i b

noncomputable def baseBracket (a b : R) : R :=
  determinant 0 1 a b - determinant 0 2 a b + determinant 1 2 a b

noncomputable def bracket (a b : A) : A := inr (baseBracket a.fst b.fst)

theorem bracket_skew (a b : A) : bracket a b = -bracket b a := by
  apply TrivSqZeroExt.ext <;> simp [bracket]
  unfold baseBracket determinant
  ring

theorem bracket_mul (a b c : A) :
    bracket a (b * c) = b * bracket a c + c * bracket a b := by
  apply TrivSqZeroExt.ext <;> simp [bracket, smul_eq_mul]
  unfold baseBracket determinant
  simp only [pderiv_mul]
  ring

theorem bracket_jacobi (a b c : A) :
    bracket a (bracket b c) + bracket b (bracket c a) + bracket c (bracket a b) = 0 := by
  apply TrivSqZeroExt.ext <;> simp [bracket, baseBracket, determinant]

noncomputable def coord (i : Fin 3) : A := inl (X i)

theorem bracket_xy : bracket (coord 0) (coord 1) = inr (1 : R) := by
  norm_num [bracket, coord, baseBracket, determinant, Pi.single_apply, Fin.ext_iff]

theorem bracket_xz : bracket (coord 0) (coord 2) = inr (-1 : R) := by
  norm_num [bracket, coord, baseBracket, determinant, Pi.single_apply, Fin.ext_iff]

theorem bracket_yz : bracket (coord 1) (coord 2) = inr (1 : R) := by
  norm_num [bracket, coord, baseBracket, determinant, Pi.single_apply, Fin.ext_iff]

theorem bracket_mul_left (a b c : A) :
    bracket (a * b) c = a * bracket b c + b * bracket a c := by
  rw [bracket_skew (a * b) c, bracket_mul, bracket_skew c b, bracket_skew c a]
  simp [add_comm]

theorem witness (c₁ c₂ c₃ : ℚ) :
    bracket (coord 0) (coord 1) * coord 2 ≠
      c₁ • bracket (coord 0 * coord 1) (coord 2) +
      c₂ • bracket (coord 0 * coord 2) (coord 1) +
      c₃ • bracket (coord 1 * coord 2) (coord 0) := by
  intro h
  have he := congrArg (fun a : A => MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ)) a.snd) h
  simp only [bracket_mul_left, bracket_skew (coord 2) (coord 1),
    bracket_skew (coord 1) (coord 0), bracket_skew (coord 2) (coord 0),
    bracket_xy, bracket_xz, bracket_yz] at he
  norm_num [coord, TrivSqZeroExt.snd_smul, smul_eq_mul, Algebra.smul_def,
    MvPolynomial.algebraMap_eq] at he

end OMA.P_mo_489671

open OMA.P_mo_489671

theorem OMA.solution : type_of% @OMA.S_mo_489671.main := by
  constructor
  · intro B _ _ br hs hl
    have hleft (a b c : B) : br (a * b) c = a * br b c + b * br a c := by
      rw [hs (a * b) c, hl, hs c b, hs c a]
    constructor
    · intro x y z
      simp only [hleft, hs z y, hs z x, hs y x, Algebra.smul_def, map_neg]
      have hh : algebraMap ℚ B (1 / 2 : ℚ) + algebraMap ℚ B (1 / 2 : ℚ) = 1 := by
        rw [← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
      linear_combination -(z * br x y) * hh
    · intro a b c d
      simp only [hleft, hl, hs b a, hs c a, hs d a, hs c b, hs d b, hs d c]
      ring
  · exact ⟨A, inferInstance, inferInstance, bracket, bracket_skew, bracket_mul,
      bracket_jacobi, coord 0, coord 1, coord 2, witness⟩
