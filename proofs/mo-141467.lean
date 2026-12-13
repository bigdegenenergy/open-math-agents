import OMAStatements.S_mo_141467
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

open OMA.S_mo_141467
open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141467.main) := by
  intro H
  have hker : ∀ y : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) y →
      (∀ x : ℝ, x * deriv y x + (1 / 2 : ℝ) * y x = 0) →
      ∀ x : ℝ, y x = 0 := by
    intro y hy he x
    have hd := hy.differentiable (by simp)
    let p : ℝ → ℝ := fun t => t * (y t * y t)
    have hp (t : ℝ) : HasDerivAt p 0 t := by
      have d := (hd t).hasDerivAt
      have hzero : 1 * (y t * y t) + t * (deriv y t * y t + y t * deriv y t) = 0 := by
        calc
          _ = 2 * y t * (t * deriv y t + (1 / 2 : ℝ) * y t) := by ring
          _ = 0 := by rw [he t, mul_zero]
      rw [← hzero]
      exact (hasDerivAt_id t).mul (d.mul d)
    have hz : x * (y x * y x) = 0 := by
      simpa [p] using is_const_of_deriv_eq_zero
        (fun t => (hp t).differentiableAt) (fun t => (hp t).deriv) x 0
    rcases mul_eq_zero.mp hz with rfl | hh
    · have h0 := he 0
      norm_num at h0
      linarith
    · exact (mul_eq_zero.mp hh).elim id id
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨g, hg, hcompact, he⟩ := H hker f f.contDiff f.hasCompactSupport
  have hd := hg.differentiable (by simp)
  let p : ℝ → ℝ := fun x => Real.sqrt x * g x
  have hpcont : Continuous p := Real.continuous_sqrt.mul hg.continuous
  have hp (x : ℝ) (hx : 0 < x) : HasDerivAt p (-f x / Real.sqrt x) x := by
    have hs := Real.sqrt_pos.2 hx
    have hvalue : -f x / Real.sqrt x =
        1 / (2 * Real.sqrt x) * g x + Real.sqrt x * deriv g x := by
      calc
        -f x / Real.sqrt x = (x * deriv g x + (1 / 2 : ℝ) * g x) / Real.sqrt x := by
          rw [← he x, neg_neg]
        _ = (Real.sqrt x ^ 2 * deriv g x + (1 / 2 : ℝ) * g x) / Real.sqrt x := by
          rw [Real.sq_sqrt hx.le]
        _ = _ := by field_simp [hs.ne'] <;> ring
    rw [hvalue]
    exact (Real.hasDerivAt_sqrt hx.ne').mul (hd x).hasDerivAt
  have hanti : AntitoneOn p (Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hpcont.continuousOn
    · rw [interior_Ici]
      exact fun x hx => (hp x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hp x hx).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (f.nonneg' x)) (Real.sqrt_nonneg x)
  have hstrict : StrictAntiOn p (Icc (0 : ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hpcont.continuousOn
    rw [interior_Icc]
    intro x hx
    have hx₀ : 0 < x := hx.1
    have hx₁ : x < 1 := hx.2
    have hf : f x = 1 := f.one_of_mem_closedBall (by
      change dist x 0 ≤ (1 : ℝ)
      rw [Real.dist_eq, sub_zero, abs_of_pos hx₀]
      exact hx₁.le)
    rw [(hp x hx₀).deriv, hf]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 hx₀)
  have hneg : p 1 < 0 := by
    have hh := hstrict (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num : (0 : ℝ) < 1)
    simpa [p] using hh
  obtain ⟨a, ha⟩ := hcompact.bddAbove
  let b := max 1 a + 1
  have hab : a < b := lt_of_le_of_lt (le_max_right 1 a) (by dsimp [b]; linarith)
  have hb : 1 ≤ b := le_trans (le_max_left 1 a) (by dsimp [b]; linarith)
  have hgb : g b = 0 := by
    by_contra hn
    exact hab.not_ge (ha (subset_closure (show b ∈ Function.support g from hn)))
  have hh : p b ≤ p 1 := hanti (by norm_num) (le_trans (by norm_num) hb) hb
  have hpzero : p b = 0 := by simp [p, hgb]
  rw [hpzero] at hh
  exact (not_lt_of_ge hh) hneg
