import OMAReductions.R_mo_247767_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Geometry.Euclidean.Triangle

open scoped BigOperators ENNReal

-- Credit: @bigdegenenergy

private abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem turn_sum (a b c : E) (hab : b ≠ a) :
    InnerProductGeometry.angle (b - a) (c - b) +
    InnerProductGeometry.angle (c - b) (a - c) +
    InnerProductGeometry.angle (a - c) (b - a) = 2 * Real.pi := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab
  change InnerProductGeometry.angle (a - b) (c - b) +
    InnerProductGeometry.angle (b - c) (a - c) +
    InnerProductGeometry.angle (c - a) (b - a) = Real.pi at h
  have turn_eq (x y z : E) :
      InnerProductGeometry.angle (y - x) (z - y) =
        Real.pi - InnerProductGeometry.angle (x - y) (z - y) := by
    simpa only [neg_sub] using InnerProductGeometry.angle_neg_left (x - y) (z - y)
  rw [turn_eq a b c, turn_eq b c a, turn_eq c a b]
  linarith

theorem OMA.solution : OMA.R_mo_247767_R1.H1 := by
  intro γ hγ
  let t : Fin 3 → ℝ := fun i => (i.val : ℝ) / 3
  have ht : StrictMono t := by
    intro i j hij
    have h : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    exact div_lt_div_of_pos_right h (by norm_num)
  have hm (i : Fin 3) : t i ∈ Set.Ico (0 : ℝ) 1 := by
    have h : (i.val : ℝ) < 3 := by exact_mod_cast i.isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), (div_lt_iff₀ (by norm_num)).2 (by linarith)⟩
  have hd : γ (t 1) ≠ γ (t 0) := by
    intro he
    exact (ne_of_gt (ht (show (0 : Fin 3) < 1 by decide))) (hγ (hm 1) (hm 0) he)
  have s : (∑ i : Fin 3, InnerProductGeometry.angle
      (γ (t i) - γ (t ((finRotate 3).symm i)))
      (γ (t (finRotate 3 i)) - γ (t i))) = 2 * Real.pi := by
    rw [Fin.sum_univ_three]
    have r0 : finRotate 3 0 = 1 := by decide
    have r1 : finRotate 3 1 = 2 := by decide
    have r2 : finRotate 3 2 = 0 := by decide
    have q0 : (finRotate 3).symm 0 = 2 := by decide
    have q1 : (finRotate 3).symm 1 = 0 := by decide
    have q2 : (finRotate 3).symm 2 = 1 := by decide
    simp only [r0, r1, r2, q0, q1, q2]
    rw [add_rotate]
    exact turn_sum (γ (t 0)) (γ (t 1)) (γ (t 2)) hd
  rw [← s]
  exact le_iSup_of_le 3 (le_iSup_of_le t (le_iSup_of_le (show 3 ≤ 3 by decide)
    (le_iSup_of_le ht (le_iSup_of_le hm le_rfl))))
