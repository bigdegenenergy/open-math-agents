import OMAStatements.S_mo_297388
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

open OMA.S_mo_297388

theorem OMA.solution : type_of% @OMA.S_mo_297388.main := by
  intro L _ _ θ hθ
  have half_two : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    let a := (1 / 2 : ℝ) • (x + θ x)
    let b := (1 / 2 : ℝ) • (x - θ x)
    have ha : θ a = a := by
      dsimp [a]
      rw [map_smul, map_add, hθ, add_comm]
    have hb : θ b = -b := by
      dsimp [b]
      rw [map_smul, map_sub, hθ, ← smul_neg, neg_sub]
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
    · change x = a + b
      dsimp [a, b]
      rw [← smul_add, show (x + θ x) + (x - θ x) = (2 : ℝ) • x by
        rw [two_smul]
        abel, smul_smul, half_two, one_smul]
    · intro q hq
      change x = q.1.val + q.2.val at hq
      apply Prod.ext
      · apply Subtype.ext
        change q.1.val = a
        symm
        calc
          a = (1 / 2 : ℝ) • ((2 : ℝ) • q.1.val) := by
            dsimp [a]
            rw [hq, map_add, q.1.property, q.2.property, two_smul]
            congr 1
            abel
          _ = q.1.val := by rw [smul_smul, half_two, one_smul]
      · apply Subtype.ext
        change q.2.val = b
        symm
        calc
          b = (1 / 2 : ℝ) • ((2 : ℝ) • q.2.val) := by
            dsimp [b]
            rw [hq, map_add, q.1.property, q.2.property, two_smul]
            congr 1
            abel
          _ = q.2.val := by rw [smul_smul, half_two, one_smul]
  · change θ 0 = 0 ∧ θ 0 = -0
    simp
  · intro u v hu hv
    obtain ⟨hu₁, hu₂⟩ := hu
    obtain ⟨hv₁, hv₂⟩ := hv
    change θ (u.1 + v.1) = u.1 + v.1 ∧ θ (u.2 + v.2) = -(u.2 + v.2)
    rw [map_add, map_add, hu₁, hv₁, hu₂, hv₂, neg_add]
    exact ⟨rfl, rfl⟩
  · intro c u hu
    obtain ⟨hu₁, hu₂⟩ := hu
    change θ (c • u.1) = c • u.1 ∧ θ (c • u.2) = -(c • u.2)
    rw [map_smul, map_smul, hu₁, hu₂, smul_neg]
    exact ⟨rfl, rfl⟩
  · intro u v hu hv
    obtain ⟨hu₁, hu₂⟩ := hu
    obtain ⟨hv₁, hv₂⟩ := hv
    unfold inCartanDual complexBracket
    dsimp only
    constructor
    · simp only [map_sub, θ.map_lie, hu₁, hv₁, hu₂, hv₂, neg_lie, lie_neg, neg_neg]
    · simp only [map_add, θ.map_lie, hu₁, hv₁, hu₂, hv₂, neg_lie, lie_neg, neg_add]
