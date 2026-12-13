import OMAStatements.S_mo_307174
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Block

-- Credit: @bigdegenenergy

private abbrev Mat307174 := Matrix (Fin 3) (Fin 3) ℂ

private def E307174 (i j : Fin 3) : Mat307174 := Matrix.single i j 1

private theorem E307174_zero_of_le {a b : Fin 3} (hab : a < b) {i j : Fin 3}
    (hji : j ≤ i) : E307174 a b i j = 0 := by
  apply Matrix.single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact (not_le_of_gt hab) hji

private theorem E307174_mul_zero (i j k l : Fin 3) (h : j ≠ k) :
    E307174 i j * E307174 k l = 0 :=
  Matrix.single_mul_single_of_ne (1 : ℂ) i j k h 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307174.main) := by
  rintro ⟨n, Q, _, hadd, _, heigen, hspan⟩
  let T : Mat307174 := E307174 0 1
  let U : Mat307174 := E307174 0 2
  let V : Mat307174 := E307174 1 2
  let g : Mat307174 := 1 - T
  let gi : Mat307174 := 1 + T
  have hT : ∀ i j : Fin 3, j ≤ i → T i j = 0 :=
    fun _ _ h => E307174_zero_of_le (by decide) h
  have hU : ∀ i j : Fin 3, j ≤ i → U i j = 0 :=
    fun _ _ h => E307174_zero_of_le (by decide) h
  have hV : ∀ i j : Fin 3, j ≤ i → V i j = 0 :=
    fun _ _ h => E307174_zero_of_le (by decide) h
  have hg : ∀ i j : Fin 3, j < i → g i j = 0 := by
    intro i j h
    simp [g, Matrix.sub_apply, Matrix.one_apply_ne h.ne', hT i j h.le]
  have hdet : g.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hg]
    simp [g, Matrix.sub_apply, hT]
  have hTT : T * T = 0 := E307174_mul_zero 0 1 0 1 (by decide)
  have hTU : T * U = 0 := E307174_mul_zero 0 1 0 2 (by decide)
  have hUT : U * T = 0 := E307174_mul_zero 0 2 0 1 (by decide)
  have hVT : V * T = 0 := E307174_mul_zero 1 2 0 1 (by decide)
  have hTV : T * V = U := by
    simp [T, V, U, E307174, Matrix.single_mul_single_same]
  have hggi : g * gi = 1 := by
    simp [g, gi, sub_mul, mul_add, hTT]
  have hgig : gi * g = 1 := by
    simp [g, gi, add_mul, mul_sub, hTT]
  -- This conjugation fixes U and adds U to V.
  have hconjU : gi * U * g = U := by
    simp [gi, g, add_mul, mul_sub, hTU, hUT]
  have hconjV : gi * V * g = V + U := by
    simp [gi, g, add_mul, mul_sub, hTV, hVT, hUT]
  have hzero (k : Fin n) : Q k U U = 0 := by
    obtain ⟨lam, hlam⟩ := heigen k g gi hdet hg hggi hgig
    by_contra hne
    have huu := hlam U U hU hU
    rw [hconjU] at huu
    have hl : 1 = lam := mul_right_cancel₀ hne ((one_mul _).trans huu)
    have hvu := hlam V U hV hU
    rw [hconjV, hconjU, hadd, ← hl, one_mul] at hvu
    exact hne (add_left_cancel (hvu.trans (add_zero _).symm))
  let R : Mat307174 → Mat307174 → ℂ := fun X Y => X 0 2 * Y 0 2
  have hsym (X Y : Mat307174) : R X Y = R Y X := mul_comm _ _
  have hRadd (X₁ X₂ Y : Mat307174) : R (X₁ + X₂) Y = R X₁ Y + R X₂ Y := by
    simp [R, Matrix.add_apply, add_mul]
  have hRsmul (c : ℂ) (X Y : Mat307174) : R (c • X) Y = c * R X Y := by
    simp [R, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  obtain ⟨c, hc⟩ := hspan R hsym hRadd hRsmul
  have h := hc U U hU hU
  have hu : U 0 2 = 1 := Matrix.single_apply_same 0 2 1
  have hone : (1 : ℂ) = 0 := by
    simpa only [R, hu, one_mul, hzero, mul_zero, Finset.sum_const_zero] using h
  exact one_ne_zero hone
