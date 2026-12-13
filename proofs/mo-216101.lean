import OMAStatements.S_mo_216101
import Mathlib.Analysis.Normed.Lp.ProdLp

open OMA.S_mo_216101
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_216101.main := by
  intro c₁ c₂ s σ₁ σ₂ hc h₁ h₂ hv₁ hv₂ σ
  have hnonneg₁ (x : ℝ) : 0 ≤ σ₁ x := hc.le.trans (h₁ x).1
  have hnonneg₂ (x : ℝ) : 0 ≤ σ₂ x := hc.le.trans (h₂ x).1
  have hsqrt (c : ℝ) (h : 0 ≤ c) : Real.sqrt (2 * c ^ 2) = Real.sqrt 2 * c := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq h]
  have hbounds (x : ℝ) : Real.sqrt 2 * c₁ ≤ σ x ∧ σ x ≤ Real.sqrt 2 * c₂ := by
    have hc₂ : 0 ≤ c₂ := (hnonneg₁ x).trans (h₁ x).2
    change Real.sqrt 2 * c₁ ≤ Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2) ∧
      Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2) ≤ Real.sqrt 2 * c₂
    rw [← hsqrt c₁ hc.le, ← hsqrt c₂ hc₂]
    constructor <;> apply Real.sqrt_le_sqrt
    · have ha := pow_le_pow_left₀ hc.le (h₁ x).1 2
      have hb := pow_le_pow_left₀ hc.le (h₂ x).1 2
      linarith
    · have ha := pow_le_pow_left₀ (hnonneg₁ x) (h₁ x).2 2
      have hb := pow_le_pow_left₀ (hnonneg₂ x) (h₂ x).2 2
      linarith
  refine ⟨hbounds, ?_, ?_⟩
  · let p (x : ℝ) := WithLp.toLp 2 (σ₁ x, σ₂ x)
    have hp (x : ℝ) : ‖p x‖ = σ x := by
      simp [p, σ, WithLp.prod_norm_eq_of_L2, Real.norm_eq_abs]
    have hdist (x y : ℝ) : edist (σ x) (σ y) ≤ edist (σ₁ x) (σ₁ y) + edist (σ₂ x) (σ₂ y) := by
      simp only [edist_dist]
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      apply ENNReal.ofReal_le_ofReal
      calc
        dist (σ x) (σ y) ≤ dist (p x) (p y) := by
          rw [← hp x, ← hp y, dist_eq_norm (p x) (p y)]
          exact dist_norm_norm_le _ _
        _ ≤ dist (σ₁ x) (σ₁ y) + dist (σ₂ x) (σ₂ y) := by
          rw [WithLp.prod_dist_eq_of_L2]
          change Real.sqrt (dist (σ₁ x) (σ₁ y) ^ 2 + dist (σ₂ x) (σ₂ y) ^ 2) ≤ _
          apply (Real.sqrt_le_left (add_nonneg dist_nonneg dist_nonneg)).2
          nlinarith [mul_nonneg (dist_nonneg (x := σ₁ x) (y := σ₁ y))
            (dist_nonneg (x := σ₂ x) (y := σ₂ y))]
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hv₁, hv₂⟩)
    apply iSup_le
    rintro ⟨n, ⟨u, hu, hus⟩⟩
    calc
      (∑ i ∈ Finset.range n, edist (σ (u (i + 1))) (σ (u i))) ≤
          ∑ i ∈ Finset.range n, (edist (σ₁ (u (i + 1))) (σ₁ (u i)) +
            edist (σ₂ (u (i + 1))) (σ₂ (u i))) :=
        Finset.sum_le_sum fun i _ => hdist (u (i + 1)) (u i)
      _ ≤ eVariationOn σ₁ s + eVariationOn σ₂ s := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)
  · intro x
    have hpos : 0 < σ x :=
      (mul_pos (Real.sqrt_pos.2 (by norm_num)) hc).trans_le (hbounds x).1
    have hsq : σ x ^ 2 = σ₁ x ^ 2 + σ₂ x ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero _ hpos.ne')]
