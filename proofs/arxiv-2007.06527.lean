import OMAStatements.S_arxiv_2007_06527
import Mathlib.Tactic

open OMA.S_arxiv_2007_06527

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06527.main := by
  intro m₁ m₂ h₁ h₂
  let x : ℝ := m₁
  let y : ℝ := m₂
  let m : ℝ := x + y
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast h₁
  have hxy : x < y := by dsimp [x, y]; exact_mod_cast h₂
  have hm : 0 < m := by dsimp [m]; linarith
  have hm8 : 0 < m + 8 := by linarith
  have hs : 0 < scal m₁ m₂ := by
    change 0 < 2 * x * (x - 1) + 2 * y * (y - 1)
    have hA : 0 ≤ 2 * x * (x - 1) := by
      apply mul_nonneg (by linarith) (by linarith)
    have hB : 0 < 2 * y * (y - 1) := by
      apply mul_pos (by linarith) (by linarith)
    linarith
  have hf : 0 < fsq m₁ m₂ := by
    change 0 < ((x - y) / m)^2
    exact sq_pos_of_ne_zero (div_ne_zero (by linarith) hm.ne')
  have hBI : 0 ≤ bi m₁ m₂ ↔ 4 * m * (m - 1) ≤ (m + 8) * (y - x)^2 := by
    unfold bi
    rw [mul_nonneg_iff_of_pos_right hf, mul_nonneg_iff_of_pos_right hs]
    push_cast
    change 0 ≤ m * (m + 8) * ((x - y) / m)^2 - 4 * (m - 1) ↔ _
    have he : (m * (m + 8) * ((x - y) / m)^2 - 4 * (m - 1)) * m =
        (m + 8) * (y - x)^2 - 4 * m * (m - 1) := by
      field_simp
      <;> ring
    rw [← mul_nonneg_iff_of_pos_right hm, he]
    exact sub_nonneg
  have ht : 0 ≤ m / 2 - x := by dsimp [m]; linarith
  have hR : x ≤ m / 2 - Real.sqrt (m * (m - 1) / (m + 8)) ↔
      4 * m * (m - 1) ≤ (m + 8) * (y - x)^2 := by
    have he : x ≤ m / 2 - Real.sqrt (m * (m - 1) / (m + 8)) ↔
        Real.sqrt (m * (m - 1) / (m + 8)) ≤ m / 2 - x := by
      constructor <;> intro h <;> linarith
    rw [he, Real.sqrt_le_left ht, div_le_iff₀ hm8]
    have hpoly : (m + 8) * (y - x)^2 = 4 * ((m / 2 - x)^2 * (m + 8)) := by
      dsimp [m]
      ring
    rw [hpoly]
    constructor <;> intro h <;> linarith
  constructor
  · push_cast
    change 0 ≤ bi m₁ m₂ ↔ x ≤ m / 2 - Real.sqrt (m * (m - 1) / (m + 8))
    exact hBI.trans hR.symm
  · intro h
    apply hBI.mpr
    have hy : 2 * x + 2 ≤ y := by dsimp [x, y]; exact_mod_cast h
    let b : ℝ := y - 2*x - 2
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hyb : y = 2*x + 2 + b := by dsimp [b]; ring
    have hp : 0 ≤ (m + 8) * (y - x)^2 - 4*m*(m-1) := by
      by_cases hsmall : m₁ = 1
      · have hx1 : x = 1 := by dsimp [x]; exact_mod_cast hsmall
        calc
          0 ≤ b^3 + 15*b^2 + 51*b + 37 := by positivity
          _ = (m + 8) * (y - x)^2 - 4*m*(m-1) := by
            dsimp [m]
            rw [hyb, hx1]
            ring
      · by_cases hsmall2 : m₁ = 2
        · have hx2 : x = 2 := by dsimp [x]; exact_mod_cast hsmall2
          calc
            0 ≤ b^3 + 20*b^2 + 84*b + 32 := by positivity
            _ = (m + 8) * (y - x)^2 - 4*m*(m-1) := by
              dsimp [m]
              rw [hyb, hx2]
              ring
        · have hn : 3 ≤ m₁ := by omega
          have hx3 : (3 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
          let a : ℝ := x - 3
          have ha : 0 ≤ a := by dsimp [a]; linarith
          have hxa : x = a + 3 := by dsimp [a]; ring
          calc
            0 ≤ 3*a^3 + 7*a^2*b + 13*a^2 + 5*a*b^2 + 54*a*b +
                13*a + b^3 + 25*b^2 + 131*b + 35 := by positivity
            _ = (m + 8) * (y - x)^2 - 4*m*(m-1) := by
              dsimp [m]
              rw [hyb, hxa]
              ring
    exact sub_nonneg.mp hp
