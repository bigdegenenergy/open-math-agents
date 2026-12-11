import OMAStatements.S_arxiv_1812_06588

open OMA.S_arxiv_1812_06588

namespace OMA.P_arxiv_1812_06588

lemma closedForm (x C : ℝ) (hx : x - 1 ≠ 0) (f : ℕ → ℝ)
    (hf : ∀ k, f (k + 1) = C + x * f k) (k : ℕ) :
    f k = (C / (x - 1) + f 0) * x ^ k - C / (x - 1) := by
  have hshift : C / (x - 1) * x - C / (x - 1) = C := by
    field_simp [hx] <;> ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hf k, ih, pow_succ]
    linear_combination -hshift

end OMA.P_arxiv_1812_06588

open OMA.P_arxiv_1812_06588

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06588.main := by
  intro n r ρ p q hp hq a α b β ha hα hb hβ
  dsimp only
  intro k
  have hx : p * q - 1 ≠ 0 := by
    have hprod := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)
    exact ne_of_gt (by linarith : 0 < p * q - 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine closedForm (p * q) _ hx (fun j => a (2 * j)) ?_ k
    intro j
    change a (2 * (j + 1)) = _
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, ha, hα]
    ring
  · refine closedForm (p * q) _ hx (fun j => α (2 * j)) ?_ k
    intro j
    change α (2 * (j + 1)) = _
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, hα, ha]
    ring
  · refine closedForm (p * q) _ hx (fun j => b (2 * j)) ?_ k
    intro j
    change b (2 * (j + 1)) = _
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, hb, hβ]
    ring
  · refine closedForm (p * q) _ hx (fun j => β (2 * j)) ?_ k
    intro j
    change β (2 * (j + 1)) = _
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, hβ, hb]
    ring
