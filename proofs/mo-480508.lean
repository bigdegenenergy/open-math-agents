import OMAStatements.S_mo_480508
import Mathlib.Tactic.Linarith

open OMA.S_mo_480508
open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_480508.main := by
  intro X K L _ _ ι O hzero hone deg hdeg n hn g
  constructor
  · intro hs
    by_contra hne
    have hn' : 1 < n := by omega
    have hr : 1 < Fintype.card (Fin n × Fin n) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      nlinarith
    let z : Fin n := ⟨0, hn⟩
    let B : Matrix (Fin n × Fin n) (Fin 1) K :=
      fun i _ => vec (1 : Matrix (Fin n) (Fin n) K) i
    have hdet (x : X) : (adjoint (g x)).det = 1 := by
      have h := congrArg Matrix.det (g x).inv_mul
      rw [Matrix.det_mul, Matrix.det_one] at h
      rw [adjoint, Matrix.det_kronecker, Matrix.det_transpose, ← mul_pow, h, one_pow]
    have hlocal (x : X) :
        ∃ (C : Matrix (Fin n × Fin n) (Fin 1) (L x))
          (D : Matrix (Fin 1) (Fin n × Fin n) (L x)),
          (∀ i j, O x (C i j)) ∧ (∀ i j, O x (D i j)) ∧ D * C = 1 ∧
          adjoint (g x) * C = B.map (ι x) * (1 : Matrix (Fin 1) (Fin 1) (L x)) := by
      let C : Matrix (Fin n × Fin n) (Fin 1) (L x) :=
        fun i _ => vec (1 : Matrix (Fin n) (Fin n) (L x)) i
      let D : Matrix (Fin 1) (Fin n × Fin n) (L x) :=
        fun _ i => if i = (z, z) then 1 else 0
      refine ⟨C, D, ?_, ?_, ?_, ?_⟩
      · intro i j
        change O x ((1 : Matrix (Fin n) (Fin n) (L x)) i.2 i.1)
        rw [Matrix.one_apply]
        split <;> first | exact hone x | exact hzero x
      · intro i j
        change O x (if j = (z, z) then 1 else 0)
        split <;> first | exact hone x | exact hzero x
      · ext i j
        have hij : i = j := Subsingleton.elim _ _
        subst j
        rw [Matrix.mul_apply]
        simp [D, C, Matrix.one_apply_eq, ite_mul]
      · have hv : adjoint (g x) *ᵥ vec (1 : Matrix (Fin n) (Fin n) (L x)) =
            vec (1 : Matrix (Fin n) (Fin n) (L x)) := by
          rw [adjoint, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose,
            Matrix.mul_one, (g x).mul_inv]
        calc
          adjoint (g x) * C = C := by
            ext i j
            exact congrFun hv i
          C = B.map (ι x) * (1 : Matrix (Fin 1) (Fin 1) (L x)) := by
            rw [Matrix.mul_one]
            ext i j
            change (1 : Matrix (Fin n) (Fin n) (L x)) i.2 i.1 =
              ι x ((1 : Matrix (Fin n) (Fin n) K) i.2 i.1)
            by_cases hi : i.2 = i.1 <;> simp [Matrix.one_apply, hi]
    have h := hs 1 (by decide) hr B (fun _ => 1) hlocal
    have hu : (fun x => ((1 : (Matrix (Fin 1) (Fin 1) (L x))ˣ).val).det) =
        (fun _ => 1) := by
      funext x
      exact Matrix.det_one
    rw [hu, show (fun x => (adjoint (g x)).det) = (fun _ => 1) from funext hdet, hdeg] at h
    simpa using h
  · rintro rfl
    intro r hr hcard
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.one_mul] at hcard
    omega
