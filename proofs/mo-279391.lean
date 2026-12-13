import OMAStatements.S_mo_279391
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

open OMA.S_mo_279391

namespace OMA.P_mo_279391

private theorem matrix_involution (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : A.det = 1) (hs : A * A = 1) : A = 1 ∨ A = -1 := by
  have hmul : A * A.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hd, one_smul]
  have hadj : A = A.adjugate := calc
    A = A * (A * A.adjugate) := by rw [hmul, mul_one]
    _ = A.adjugate := by rw [← mul_assoc, hs, one_mul]
  rw [Matrix.adjugate_fin_two] at hadj
  have hdiag : A 0 0 = A 1 1 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hadj
  have h01 : A 0 1 = 0 := by
    have h : A 0 1 = -(A 0 1) := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hadj
    linear_combination (1 / 2 : ℂ) * h
  have h10 : A 1 0 = 0 := by
    have h : A 1 0 = -(A 1 0) := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hadj
    linear_combination (1 / 2 : ℂ) * h
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero, ← hdiag] at hd
  have hroot : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by
    linear_combination hd
  rcases mul_eq_zero.mp hroot with hp | hn
  · have ha : A 0 0 = 1 := sub_eq_zero.mp hp
    left
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, ha, ← hdiag, h01, h10]
  · have ha : A 0 0 = -1 := by linear_combination hn
    right
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, ha, ← hdiag, h01, h10]

private def suMatrix (x : SU2) : Matrix (Fin 2) (Fin 2) ℂ := x.val.val

private theorem su_involution (x : SU2) (h : x * x = 1) :
    suMatrix x = 1 ∨ suMatrix x = -1 :=
  matrix_involution (suMatrix x) x.property (congrArg suMatrix h)

private def soMatrix (x : SO3) : Matrix (Fin 3) (Fin 3) ℝ := x.val.val

private def soDiagonal (d : Fin 3 → ℝ) (hs : ∀ i, d i * d i = 1)
    (hd : d 0 * d 1 * d 2 = 1) : SO3 :=
  ⟨⟨Matrix.diagonal d, Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      simp only [star_trivial]
      rw [Matrix.diagonal_mul_diagonal]
      exact (congrArg Matrix.diagonal (funext hs)).trans Matrix.diagonal_one)⟩,
    by
      change (Matrix.diagonal d).det = 1
      rwa [Matrix.det_diagonal, Fin.prod_univ_three]⟩

private theorem soDiagonal_sq (d : Fin 3 → ℝ) (hs : ∀ i, d i * d i = 1)
    (hd : d 0 * d 1 * d 2 = 1) : soDiagonal d hs hd * soDiagonal d hs hd = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change Matrix.diagonal d * Matrix.diagonal d = 1
  rw [Matrix.diagonal_mul_diagonal]
  exact (congrArg Matrix.diagonal (funext hs)).trans Matrix.diagonal_one

end OMA.P_mo_279391

open OMA.P_mo_279391

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279391.main) := by
  rintro ⟨e⟩
  let a := soDiagonal ![1, -1, -1] (by intro i; fin_cases i <;> norm_num) (by
    change (1 : ℝ) * (-1) * (-1) = 1
    norm_num)
  let b := soDiagonal ![-1, 1, -1] (by intro i; fin_cases i <;> norm_num) (by
    change (-1 : ℝ) * 1 * (-1) = 1
    norm_num)
  have ha : a * a = 1 := soDiagonal_sq _ _ _
  have hb : b * b = 1 := soDiagonal_sq _ _ _
  have ha1 : a ≠ 1 := by
    intro h
    have he := congrArg (fun x => soMatrix x 1 1) h
    change (-1 : ℝ) = 1 at he
    norm_num at he
  have hb1 : b ≠ 1 := by
    intro h
    have he := congrArg (fun x => soMatrix x 0 0) h
    change (-1 : ℝ) = 1 at he
    norm_num at he
  have hab : a ≠ b := by
    intro h
    have he := congrArg (fun x => soMatrix x 0 0) h
    change (1 : ℝ) = -1 at he
    norm_num at he
  have hneg (y : SO3) (hy : y * y = 1) (hy1 : y ≠ 1) :
      suMatrix (e.symm y) = -1 := by
    have hx : e.symm y * e.symm y = 1 := by rw [← map_mul, hy, map_one]
    rcases su_involution _ hx with h | h
    · exfalso
      apply hy1
      have he : e.symm y = 1 := Subtype.ext (Subtype.ext h)
      simpa using congrArg e he
    · exact h
  apply hab
  have he : e.symm a = e.symm b :=
    Subtype.ext (Subtype.ext ((hneg a ha ha1).trans (hneg b hb hb1).symm))
  exact e.symm.injective he
