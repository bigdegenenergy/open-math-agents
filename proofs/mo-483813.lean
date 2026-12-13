import OMAStatements.S_mo_483813
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_483813

namespace OMA.P_mo_483813

abbrev IntGLThree := Matrix.GeneralLinearGroup (Fin 3) ℤ

theorem bottom_mul (g h : IntGLThree) (j : Fin 3) :
    (g * h).1 2 j = g.1 2 0 * h.1 0 j + g.1 2 1 * h.1 1 j + g.1 2 2 * h.1 2 j := by
  change (g.1 * h.1) 2 j = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]

theorem bottom_inv (p : ℤ) (g : IntGLThree)
    (h0 : p ∣ g.1 2 0) (h1 : p ∣ g.1 2 1) (j : Fin 3) (hj : 2 ≠ j) :
    p ∣ (g⁻¹).val 2 j := by
  let s (k : Fin 3) := g.1 2 0 * (g⁻¹).val 0 k + g.1 2 1 * (g⁻¹).val 1 k
  have hs (k : Fin 3) : p ∣ s k :=
    dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)
  have hrow (k : Fin 3) :
      s k + g.1 2 2 * (g⁻¹).val 2 k = (1 : Matrix (Fin 3) (Fin 3) ℤ) 2 k := by
    rw [← bottom_mul g g⁻¹ k, mul_inv_cancel]
    rfl
  have hz : g.1 2 2 * (g⁻¹).val 2 j = 0 - s j := by
    apply eq_sub_of_add_eq
    rw [add_comm, hrow j, Matrix.one_apply_ne hj]
  have hd : p ∣ g.1 2 2 * (g⁻¹).val 2 j := by
    rw [hz]
    exact dvd_sub (dvd_zero p) (hs j)
  have hdiag := hrow 2
  rw [Matrix.one_apply_eq] at hdiag
  have heq :
      s 2 * (g⁻¹).val 2 j + (g.1 2 2 * (g⁻¹).val 2 j) * (g⁻¹).val 2 2 = (g⁻¹).val 2 j := by
    calc
      _ = (s 2 + g.1 2 2 * (g⁻¹).val 2 2) * (g⁻¹).val 2 j := by
        simp only [s, add_mul]
        ac_rfl
      _ = _ := by rw [hdiag, one_mul]
  rw [← heq]
  exact dvd_add (dvd_mul_of_dvd_left (hs 2) _) (dvd_mul_of_dvd_left hd _)

end OMA.P_mo_483813

open OMA.P_mo_483813

theorem OMA.solution : type_of% @OMA.S_mo_483813.main := by
  intro p
  let H : Subgroup IntGLThree :=
    { carrier := {g | p ∣ g.1 2 0 ∧ p ∣ g.1 2 1}
      one_mem' := by
        change p ∣ (1 : Matrix (Fin 3) (Fin 3) ℤ) 2 0 ∧
          p ∣ (1 : Matrix (Fin 3) (Fin 3) ℤ) 2 1
        rw [Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
          Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1)]
        exact ⟨dvd_zero p, dvd_zero p⟩
      mul_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨hh0, hh1⟩
        have hcol (j : Fin 3) (hj : p ∣ h.1 2 j) : p ∣ (g * h).1 2 j := by
          rw [bottom_mul]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_left hg0 _) (dvd_mul_of_dvd_left hg1 _))
            (dvd_mul_of_dvd_right hj _)
        exact ⟨hcol 0 hh0, hcol 1 hh1⟩
      inv_mem' := by
        rintro g ⟨hg0, hg1⟩
        exact ⟨bottom_inv p g hg0 hg1 0 (by decide), bottom_inv p g hg0 hg1 1 (by decide)⟩ }
  exact ⟨H, fun _ => Iff.rfl⟩
