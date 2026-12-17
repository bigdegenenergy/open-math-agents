import OMAReductions.R_mo_499644_R1
import Mathlib

-- Credit: @bigdegenenergy.

open OMA.S_mo_499644 (WedgeIndex indices act orbit)
open scoped BigOperators Matrix

private theorem singleton_indices {n : ℕ} (I : WedgeIndex n 1) :
    I.val = {indices I 0} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.singleton_subset_iff.mpr ((I.val.orderIsoOfFin I.property 0).property)
  · simp [I.property]

private def singletonEquiv (n : ℕ) : Fin n ≃ WedgeIndex n 1 where
  toFun i := ⟨{i}, Finset.card_singleton i⟩
  invFun I := indices I 0
  left_inv i := by
    have h := singleton_indices (⟨{i}, Finset.card_singleton i⟩ : WedgeIndex n 1)
    exact (Finset.singleton_inj.mp h).symm
  right_inv I := Subtype.ext (singleton_indices I).symm

private def coord {n : ℕ} (x : WedgeIndex n 1 → ℝ) : Fin n → ℝ :=
  fun i => x (singletonEquiv n i)

private theorem coord_injective (n : ℕ) : Function.Injective (@coord n) := by
  intro x y h
  funext I
  obtain ⟨i, rfl⟩ := (singletonEquiv n).surjective I
  exact congrFun h i

private theorem coord_act {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : WedgeIndex n 1 → ℝ) :
    coord (act g x) = (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv (coord x) := by
  rw [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Matrix.GeneralLinearGroup.toLin_apply,
    Matrix.mulVecLin_apply]
  funext i
  simp only [coord, act, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.mulVec,
    dotProduct]
  change (∑ J : WedgeIndex n 1,
      (g : Matrix (Fin n) (Fin n) ℝ) ((singletonEquiv n).symm ((singletonEquiv n) i))
        ((singletonEquiv n).symm J) * x J) = _
  rw [Equiv.symm_apply_apply]
  simpa only [Equiv.apply_symm_apply] using
    (singletonEquiv n).symm.sum_comp
      (fun j => (g : Matrix (Fin n) (Fin n) ℝ) i j * x (singletonEquiv n j))

theorem OMA.solution : OMA.R_mo_499644_R1.H1 := by
  classical
  intro n _
  have act_zero (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      act g (0 : WedgeIndex n 1 → ℝ) = 0 := by
    funext I
    simp [act]
  constructor
  · ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact Set.mem_singleton_iff.mpr (act_zero g)
    · intro hy
      exact ⟨1, (Set.mem_singleton_iff.mp hy).trans (act_zero 1).symm⟩
  · intro x hx
    ext y
    change (∃ g : Matrix.GeneralLinearGroup (Fin n) ℝ, y = act g x) ↔ y ≠ 0
    have hcx : coord x ≠ 0 := fun h => hx (coord_injective n h)
    constructor
    · rintro ⟨g, rfl⟩ h
      apply hcx
      have hg := coord_act g x
      rw [h] at hg
      exact (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective
        (hg.symm.trans (map_zero _).symm)
    · intro hy
      have hcy : coord y ≠ 0 := fun h => hy (coord_injective n h)
      obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hcx hcy
      let u := LinearMap.GeneralLinearGroup.ofLinearEquiv A.toLinearEquiv
      obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.toLin.surjective u
      refine ⟨g, coord_injective n ?_⟩
      rw [coord_act, hg]
      exact hA.symm
