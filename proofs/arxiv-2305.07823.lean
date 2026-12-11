import OMAStatements.S_arxiv_2305_07823

open OMA.S_arxiv_2305_07823

namespace OMA.P_arxiv_2305_07823

theorem roots (c a : ℝ) (ha : 0 ≤ a) (x : ℝ) :
    x ^ 2 - c * x - a = 0 ↔ x = lowerRoot c a ∨ x = upperRoot c a := by
  have hdisc : 0 ≤ c ^ 2 + 4 * a := by positivity
  have hs := Real.sq_sqrt hdisc
  have hfactor : (x - lowerRoot c a) * (x - upperRoot c a) =
      x ^ 2 - c * x - a := by
    unfold lowerRoot upperRoot
    nlinarith only [hs]
  rw [← hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end OMA.P_arxiv_2305_07823

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_07823.main := by
  intro c r ε hc hr hε
  have ha : 0 < r - 1 := sub_pos.mpr hr
  have hs₁ : c < Real.sqrt (c ^ 2 + 4 * (r - 1)) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hs₂ : c ≤ Real.sqrt (c ^ 2 + 4 * ε) :=
    Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨OMA.P_arxiv_2305_07823.roots c (r - 1) ha.le,
    OMA.P_arxiv_2305_07823.roots c ε hε, ?_, ?_, ?_, ?_⟩
  · unfold lowerRoot
    linarith
  · unfold upperRoot
    linarith
  · unfold lowerRoot
    linarith
  · unfold upperRoot
    linarith
