import OMAStatements.S_mo_393719
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

open OMA.S_mo_393719

namespace OMA.P_mo_393719

theorem eis_ext {x y : Eisenstein} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

theorem mat_ext {A B : Mat3} (h : ∀ i j, A i j = B i j) : A = B := funext fun i => funext fun j => h i j

theorem cubeE (a b : Eisenstein) : Mat3.cube (Emat a b) =
    Mat3.scalar (Eis.mul (Eis.mul (Eis.mul a a) b) (Eis.add (Eis.mul a b) Eis.one)) := by
  apply mat_ext; intro i j
  fin_cases i <;> fin_cases j <;>
    (apply eis_ext <;>
      simp [Mat3.cube, Mat3.mul, Mat3.scalar, Emat, Eis.mul, Eis.add, Eis.zero, Eis.one] <;> ring)

theorem cubeF (b : Eisenstein) : Mat3.cube (Fmat b) = Mat3.scalar b := by
  apply mat_ext; intro i j
  fin_cases i <;> fin_cases j <;>
    (apply eis_ext <;>
      simp [Mat3.cube, Mat3.mul, Mat3.scalar, Fmat, Eis.mul, Eis.add, Eis.zero, Eis.one] <;> ring)

theorem cubeK : Mat3.cube Kmat = Mat3.id := by
  apply mat_ext; intro i j
  fin_cases i <;> fin_cases j <;>
    (apply eis_ext <;>
      simp [Mat3.cube, Mat3.mul, Mat3.id, Mat3.scalar, Kmat, Eis.mul, Eis.add, Eis.zero, Eis.one,
        Eis.omega, Eis.omega2])

theorem scalar_comm (c : Eisenstein) (M : Mat3) :
    Mat3.mul (Mat3.scalar c) M = Mat3.mul M (Mat3.scalar c) := by
  apply mat_ext; intro i j
  fin_cases i <;> fin_cases j <;>
    (apply eis_ext <;>
      simp [Mat3.mul, Mat3.scalar, Eis.mul, Eis.add, Eis.zero] <;> ring)

end OMA.P_mo_393719

open OMA.P_mo_393719 in
theorem OMA.solution : type_of% @OMA.S_mo_393719.main := by
  refine ⟨⟨?_, ?_, ?_⟩, fun a b => ⟨?_, ?_, ?_, ?_, ?_⟩, fun a b => ⟨cubeE a b, cubeF b, cubeK, ?_⟩, ?_⟩
  · apply eis_ext <;> simp [Eis.mul, Eis.omega, Eis.one]
  · intro h; have := congrArg Eisenstein.im h; simp [Eis.omega, Eis.one] at this
  · intro h; have := congrArg Eisenstein.im h; simp [Eis.sub, Eis.omega, Eis.omega2, Eis.zero] at this
  · apply mat_ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (apply eis_ext <;>
        simp [Mat3.mul, Mat3.id, Mat3.scalar, Kmat, KinvMat, Eis.mul, Eis.add, Eis.zero, Eis.one,
          Eis.omega, Eis.omega2])
  · apply mat_ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (apply eis_ext <;>
        simp [Mat3.mul, Mat3.id, Mat3.scalar, Kmat, KinvMat, Eis.mul, Eis.add, Eis.zero, Eis.one,
          Eis.omega, Eis.omega2])
  · apply mat_ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (apply eis_ext <;>
        simp [Mat3.mul, Mat3.smul, Kmat, Emat, Eis.mul, Eis.add, Eis.zero, Eis.one,
          Eis.omega, Eis.omega2] <;> ring)
  · apply mat_ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (apply eis_ext <;>
        simp [Mat3.mul, Mat3.smul, Kmat, Fmat, Eis.mul, Eis.add, Eis.zero, Eis.one,
          Eis.omega, Eis.omega2] <;> ring)
  · apply mat_ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (apply eis_ext <;>
        simp [Mat3.mul, Mat3.smul, Mat3.sub, Kmat, KinvMat, Emat, Fmat, Eis.mul, Eis.add, Eis.sub,
          Eis.zero, Eis.one, Eis.omega, Eis.omega2] <;> ring)
  · intro M
    rw [cubeE, cubeF, cubeK, Mat3.id]
    exact ⟨scalar_comm _ M, scalar_comm _ M, scalar_comm _ M⟩
  · intro b h
    have := congrArg (fun A : Mat3 => (A ⟨1, by decide⟩ ⟨0, by decide⟩).re) h
    simp [Mat3.mul, Kmat, Fmat, Eis.mul, Eis.add, Eis.zero, Eis.one, Eis.omega, Eis.omega2] at this
