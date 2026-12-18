import OMAStatements.S_mo_266008
import Mathlib

open OMA.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hf hY
  have key : ∀ p ∈ S, 0 ≤ (1 - f p / (p : ℝ))⁻¹ ∧
      (1 - f p / (p : ℝ))⁻¹ ≤ (1 - f p)⁻¹ := by
    intro p hp
    obtain ⟨hp', h0, h1⟩ := hf p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.Prime.two_le hp').trans' (by norm_num)
    have hd : f p / (p : ℝ) ≤ f p := div_le_self h0 hp1
    have hpos : 0 < 1 - f p := by linarith
    have hle : 1 - f p ≤ 1 - f p / (p : ℝ) := by linarith
    exact ⟨inv_nonneg.mpr (by linarith), inv_anti₀ hpos hle⟩
  exact (Finset.prod_le_prod (fun p hp => (key p hp).1)
    (fun p hp => (key p hp).2)).trans hY
