import OMAStatements.S_mo_375573
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_375573

namespace OMA.P_mo_375573

open Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

lemma lastRow_mul (A B : Matrix.SpecialLinearGroup (Fin 3) R)
    (h0 : A.val 2 0 = 0) (h1 : A.val 2 1 = 0) (j : Fin 3) :
    (A * B).val 2 j = A.val 2 2 * B.val 2 j := by
  change ((↑(A * B) : Matrix (Fin 3) (Fin 3) R) 2 j) = _
  rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  simp [h0, h1]

def lastRow : Subgroup (Matrix.SpecialLinearGroup (Fin 3) R) where
  carrier := {A | A.val 2 0 = 0 ∧ A.val 2 1 = 0}
  one_mem' := by
    change (↑(1 : Matrix.SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 2 0 = 0 ∧
      (↑(1 : Matrix.SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) 2 1 = 0
    rw [coe_one]
    exact ⟨Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide)⟩
  mul_mem' := by
    rintro A B ⟨h0, h1⟩ ⟨k0, k1⟩
    exact ⟨by rw [lastRow_mul A B h0 h1, k0, mul_zero],
      by rw [lastRow_mul A B h0 h1, k1, mul_zero]⟩
  inv_mem' := by
    rintro A ⟨h0, h1⟩
    have row (j : Fin 3) :
        A.val 2 2 * (A⁻¹).val 2 j = (1 : Matrix (Fin 3) (Fin 3) R) 2 j := by
      rw [← lastRow_mul A A⁻¹ h0 h1, mul_inv_cancel]
      exact congrFun (congrFun coe_one 2) j
    have diagonal : (A⁻¹).val 2 2 * A.val 2 2 = 1 := by
      rw [mul_comm, row, Matrix.one_apply_eq]
    have entry (j : Fin 3) (hj : (2 : Fin 3) ≠ j) : (A⁻¹).val 2 j = 0 := by
      calc
        (A⁻¹).val 2 j = ((A⁻¹).val 2 2 * A.val 2 2) * (A⁻¹).val 2 j := by
          rw [diagonal, one_mul]
        _ = 0 := by rw [mul_assoc, row, Matrix.one_apply_ne hj, mul_zero]
    exact ⟨entry 0 (by decide), entry 1 (by decide)⟩

end OMA.P_mo_375573

open OMA.P_mo_375573

theorem OMA.solution : type_of% @OMA.S_mo_375573.main := by
  intro N hN
  letI : NeZero N := ⟨by omega⟩
  let reduction := Matrix.SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod N))
  let Γ := (lastRow (R := ZMod N)).comap reduction
  have membership (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      M ∈ Γ ↔ (N : ℤ) ∣ M.val 2 0 ∧ (N : ℤ) ∣ M.val 2 1 := by
    change ((M.val 2 0 : ZMod N) = 0 ∧ (M.val 2 1 : ZMod N) = 0) ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have kernel_le : reduction.ker ≤ Γ := by
    intro M hM
    rw [MonoidHom.mem_ker] at hM
    change reduction M ∈ lastRow
    rw [hM]
    exact Subgroup.one_mem _
  exact ⟨Γ, membership, Subgroup.finiteIndex_of_le kernel_le⟩
