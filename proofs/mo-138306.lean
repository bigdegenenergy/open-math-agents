import OMAStatements.S_mo_138306
import Mathlib

open OMA.S_mo_138306

namespace OMA.P_mo_138306

theorem ecClosure (A B : ℚ) (P Q : Option (ℚ × ℚ))
    (hP : OnEC A B P) (hQ : OnEC A B Q) : OnEC A B (ecAdd A P Q) := by
  rcases P with _ | ⟨x₁, y₁⟩
  · simpa [ecAdd] using hQ
  rcases Q with _ | ⟨x₂, y₂⟩
  · simpa [ecAdd] using hP
  simp only [ecAdd, OnEC] at hP hQ ⊢
  split_ifs with h1 h2
  · trivial
  · subst h1
    have hyy : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination hP - hQ
    have hy : y₁ - y₂ = 0 := (mul_eq_zero.1 hyy).resolve_right h2
    have hy2 : y₂ = y₁ := by linarith
    subst hy2
    have hy0 : y₂ ≠ 0 := by intro h; apply h2; rw [h]; ring
    have hB : B = y₂ ^ 2 - x₁ ^ 3 - A * x₁ := by linarith
    subst hB
    show _ = _
    field_simp
    ring
  · have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have hB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linarith
    subst hB
    have hA : A = (y₂ ^ 2 - y₁ ^ 2 - x₂ ^ 3 + x₁ ^ 3) / (x₂ - x₁) := by
      rw [eq_div_iff hne]
      linear_combination (-1) * hQ
    subst hA
    show _ = _
    field_simp
    ring

end OMA.P_mo_138306

open OMA.P_mo_138306 in
theorem OMA.solution : type_of% @OMA.S_mo_138306.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B x
    simp only [omega2, phi2]
    ring
  · intro A B x
    ring
  · intro A B x z hΔ hz hf' hz3
    have hz0 : z = 0 := by
      have : z ^ 3 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    subst hz0
    have h0 : x ^ 3 + A * x + B = 0 := by linarith
    apply hΔ
    unfold weierstrassDisc
    linear_combination (-16 * (27 * B - 18 * A * x)) * h0 +
      (-16 * (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2)) * hf'
  · exact ecClosure
  · intro A B R hR
    rcases R with _ | ⟨x, z⟩
    · trivial
    · simp only [parshinPi, OnEC, OnParshin] at hR ⊢
      linear_combination hR
  · intro A B x hx R
    constructor
    · rintro ⟨hR, hpi⟩
      rcases R with _ | ⟨x', z⟩
      · simp [parshinPi] at hpi
      · simp only [parshinPi, Option.some.injEq, Prod.mk.injEq] at hpi
        obtain ⟨rfl, h2⟩ := hpi
        have : z = 0 := pow_eq_zero_iff (by norm_num) |>.1 h2
        rw [this]
    · rintro rfl
      refine ⟨?_, rfl⟩
      show (0:ℚ) ^ 4 = _
      linarith
  · intro A B x z₀ hz hz4
    refine ⟨?_, ?_⟩
    · intro h
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
      exact hz (by linarith)
    · intro R
      constructor
      · rintro ⟨hR, hpi⟩
        rcases R with _ | ⟨x', z⟩
        · simp [parshinPi] at hpi
        · simp only [parshinPi, Option.some.injEq, Prod.mk.injEq] at hpi
          obtain ⟨rfl, h2⟩ := hpi
          have : (z - z₀) * (z + z₀) = 0 := by linear_combination h2
          rcases mul_eq_zero.1 this with h | h
          · left
            rw [show z = z₀ by linarith]
          · right
            rw [show z = -z₀ by linarith]
      · rintro (rfl | rfl)
        · exact ⟨hz4, rfl⟩
        · refine ⟨?_, ?_⟩
          · show (-z₀) ^ 4 = _
            rw [← hz4]
            ring
          · show some (x, (-z₀) ^ 2) = some (x, z₀ ^ 2)
            rw [neg_sq]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · norm_num [weierstrassDisc]
    · intro R hR
      rcases R with _ | ⟨x, y⟩
      · simp [ecDouble, ecAdd]
      · simp only [OnEC] at hR
        simp only [ecDouble, ecAdd, if_pos rfl]
        by_cases hy : y + y = 0
        · rw [if_pos hy]
          have hy0 : y = 0 := by linarith
          subst hy0
          have hx : x * (x - 5) * (x + 5) = 0 := by linear_combination (-1) * hR
          have : x = 0 ∨ x = 5 ∨ x = -5 := by
            rcases mul_eq_zero.1 hx with h | h
            · rcases mul_eq_zero.1 h with h | h
              · left; exact h
              · right; left; linarith
            · right; right; linarith
          rcases this with rfl | rfl | rfl <;> norm_num
        · rw [if_neg hy]
          refine ⟨fun h => by simp at h, fun h => ?_⟩
          exfalso
          apply hy
          rcases h with h | h | h | h
          · simp at h
          all_goals
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [h.2]; ring
    · norm_num [ecAdd]
    · norm_num [ecAdd]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [OnEC, baseQ0]
    · norm_num [OnEC, targetP0]
    · norm_num [ecDouble, ecAdd, baseQ0, targetP0]
    · intro R hR
      unfold parshinCover ecDouble
      have h1 : OnEC (-25) 0 (ecAdd (-25) (parshinPi R) baseQ0) := by
        apply ecClosure
        · rcases R with _ | ⟨x, z⟩
          · trivial
          · simp only [parshinPi, OnEC, OnParshin] at hR ⊢
            linear_combination hR
        · norm_num [OnEC, baseQ0]
      exact ecClosure _ _ _ _ h1 h1
    · trivial
    · norm_num [OnParshin]
    · norm_num [OnParshin]
    · norm_num [OnParshin]
    · rfl
    · norm_num [ecAdd, parshinPi, baseQ0]
    · norm_num [ecAdd, parshinPi, baseQ0]
    · norm_num [ecAdd, parshinPi, baseQ0]
    · norm_num [parshinCover, ecDouble, ecAdd, parshinPi, baseQ0, targetP0]
    · norm_num [parshinCover, ecDouble, ecAdd, parshinPi, baseQ0, targetP0]
    · norm_num [parshinCover, ecDouble, ecAdd, parshinPi, baseQ0, targetP0]
    · norm_num [parshinCover, ecDouble, ecAdd, parshinPi, baseQ0, targetP0]
  · intro g
    omega
