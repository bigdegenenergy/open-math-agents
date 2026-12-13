import OMAStatements.S_mo_404944
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open OMA.S_mo_404944 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_404944.main := by
  constructor
  · intro n h i j hij P Pinv K U
    let V := Pinv * U
    let z := (h i - h j) / 2
    let p := Real.exp z
    let q := Real.exp (-z)
    let A := q ^ 2 - 1
    let B := 1 - p ^ 2
    have hq : Real.exp (-h i) * Real.exp (h j) = q ^ 2 := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [z]
      ring
    have hp : Real.exp (-h j) * Real.exp (h i) = p ^ 2 := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [z]
      ring
    have hinv (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hV (a b : Fin n) :
        V a b = if a = i ∧ b = j then A else if a = j ∧ b = i then B else 0 := by
      dsimp only [V, Pinv, U, P, K]
      rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.of_apply]
      by_cases h₁ : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h₁
        simpa [hij, A, mul_sub, hq, hinv]
      · by_cases h₂ : a = j ∧ b = i
        · obtain ⟨rfl, rfl⟩ := h₂
          simp [Ne.symm hij, B, mul_add, hp, hinv, sub_eq_add_neg, add_comm]
        · simp [h₁, h₂]
    have hdiag (a : Fin n) :
        (V * V) a a = if a = i then A * B else if a = j then B * A else 0 := by
      rw [Matrix.mul_apply]
      by_cases hai : a = i
      · subst a
        simp [hV, hij, ite_mul_ite]
      · by_cases haj : a = j
        · subst a
          simp [hV, hai, ite_mul_ite]
        · simp [hV, hai, haj]
    have htrace : trace (V * V) = A * B + B * A := by
      simp only [Matrix.trace, Matrix.diag_apply, hdiag]
      have hsplit (a : Fin n) :
          (if a = i then A * B else if a = j then B * A else 0) =
            (if a = i then A * B else 0) + (if a = j then B * A else 0) := by
        by_cases ha : a = i
        · subst a
          simp [hij]
        · simp [ha]
      simp [hsplit, Finset.sum_add_distrib]
    change trace (V * Pinv * U) = _
    rw [Matrix.mul_assoc]
    change trace (V * V) = _
    rw [htrace, Real.sinh_eq]
    change A * B + B * A = 8 * ((p - q) / 2) ^ 2
    have hpq : p * q = 1 := by simpa [p, q, mul_comm] using hinv z
    calc
      A * B + B * A = 2 * (p ^ 2 + q ^ 2 - 1 - (p * q) ^ 2) := by
        dsimp [A, B]
        ring
      _ = 8 * ((p - q) / 2) ^ 2 := by
        rw [hpq]
        linear_combination 4 * hpq
  · intro r
    let s := Real.sqrt 2
    have hs : s ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hsq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have deriv (t : ℝ) :
        HasDerivAt (fun x : ℝ => 4 * Real.pi * Real.cosh (x / s))
          (2 * Real.pi * s * Real.sinh (t / s)) t := by
      have hd := ((Real.hasDerivAt_cosh (t / s)).comp t
        ((hasDerivAt_id t).div_const s)).const_mul (4 * Real.pi)
      change HasDerivAt (fun x : ℝ => 4 * Real.pi * Real.cosh (x / s))
        (4 * Real.pi * (Real.sinh (t / s) * (1 / s))) t at hd
      have hcoef : 4 * Real.pi * (Real.sinh (t / s) * (1 / s)) =
          2 * Real.pi * s * Real.sinh (t / s) := by
        calc
          _ = (4 * Real.pi * Real.sinh (t / s)) / s := by ring
          _ = _ := (div_eq_iff hs).2 (by
            linear_combination (-2 * Real.pi * Real.sinh (t / s)) * hsq)
      simpa only [hcoef] using hd
    have hc : Continuous (fun t : ℝ => 2 * Real.pi * s * Real.sinh (t / s)) :=
      continuous_const.mul (Real.continuous_sinh.comp (continuous_id.div_const s))
    change (∫ t in (0 : ℝ)..r, 2 * Real.pi * s * Real.sinh (t / s)) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
      (hc.intervalIntegrable 0 r)]
    simp only [zero_div, Real.cosh_zero]
    change 4 * Real.pi * Real.cosh (r / s) - 4 * Real.pi * 1 =
      4 * Real.pi * (Real.cosh (r / s) - 1)
    ring
