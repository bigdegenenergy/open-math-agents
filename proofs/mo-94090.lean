import OMAStatements.S_mo_94090
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_94090

namespace OMA.P_mo_94090

lemma ext8 (S T : NumSemigroup8) : (∀ n, S.mem n = T.mem n) ↔
    (S.mem 1 = T.mem 1 ∧ S.mem 2 = T.mem 2 ∧ S.mem 3 = T.mem 3 ∧ S.mem 4 = T.mem 4 ∧
      S.mem 5 = T.mem 5 ∧ S.mem 6 = T.mem 6 ∧ S.mem 7 = T.mem 7) := by
  constructor
  · intro h
    exact ⟨h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ n
    match n with
    | 0 => rw [S.zero_mem, T.zero_mem]
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 7 => exact h7
    | n + 8 => rw [S.conductor _ (by omega), T.conductor _ (by omega)]

lemma gc (S : NumSemigroup8) : gapCount8 S = List.countP (fun b => !b)
    [S.mem 0, S.mem 1, S.mem 2, S.mem 3, S.mem 4, S.mem 5, S.mem 6, S.mem 7] := by
  rfl

lemma h3c (S : NumSemigroup8) : h0ThreeP S = List.countP (fun b => b)
    [S.mem 0, S.mem 1, S.mem 2, S.mem 3] := by
  rfl

lemma part3 (S : NumSemigroup8) (hg : gapCount8 S = 4) :
    (h0ThreeP S = 2 ↔
        (∀ n, S.mem n = semigroup378.mem n) ∨
        (∀ n, S.mem n = semigroup35.mem n) ∨
        (∀ n, S.mem n = semigroup29.mem n)) := by
  rw [ext8 S semigroup378, ext8 S semigroup35, ext8 S semigroup29, h3c]
  rw [gc] at hg
  have h11 : S.mem 1 = true → S.mem 2 = true := fun h => S.add_mem 1 1 h h
  have h12 : S.mem 1 = true → S.mem 2 = true → S.mem 3 = true := fun h h' => S.add_mem 1 2 h h'
  have h13 : S.mem 1 = true → S.mem 3 = true → S.mem 4 = true := fun h h' => S.add_mem 1 3 h h'
  have h14 : S.mem 1 = true → S.mem 4 = true → S.mem 5 = true := fun h h' => S.add_mem 1 4 h h'
  have h15 : S.mem 1 = true → S.mem 5 = true → S.mem 6 = true := fun h h' => S.add_mem 1 5 h h'
  have h16 : S.mem 1 = true → S.mem 6 = true → S.mem 7 = true := fun h h' => S.add_mem 1 6 h h'
  have h22 : S.mem 2 = true → S.mem 4 = true := fun h => S.add_mem 2 2 h h
  have h23 : S.mem 2 = true → S.mem 3 = true → S.mem 5 = true := fun h h' => S.add_mem 2 3 h h'
  have h24 : S.mem 2 = true → S.mem 4 = true → S.mem 6 = true := fun h h' => S.add_mem 2 4 h h'
  have h25 : S.mem 2 = true → S.mem 5 = true → S.mem 7 = true := fun h h' => S.add_mem 2 5 h h'
  have h33 : S.mem 3 = true → S.mem 6 = true := fun h => S.add_mem 3 3 h h
  have h34 : S.mem 3 = true → S.mem 4 = true → S.mem 7 = true := fun h h' => S.add_mem 3 4 h h'
  have h0 := S.zero_mem
  rw [h0] at hg ⊢
  generalize S.mem 1 = b1 at *
  generalize S.mem 2 = b2 at *
  generalize S.mem 3 = b3 at *
  generalize S.mem 4 = b4 at *
  generalize S.mem 5 = b5 at *
  generalize S.mem 6 = b6 at *
  generalize S.mem 7 = b7 at *
  revert h11 h12 h13 h14 h15 h16 h22 h23 h24 h25 h33 h34 hg
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> simp [semigroup378, semigroup35, semigroup29]

end OMA.P_mo_94090

open OMA.P_mo_94090 in
theorem OMA.solution : type_of% @OMA.S_mo_94090.main := by
  refine ⟨?_, ⟨rfl, ?_, ?_⟩, ⟨part3, by decide, by decide, by decide⟩, ?_⟩
  · intro g hg P
    obtain ⟨s, t, h⟩ := P
    simp only [branchCount, hurwitzDim]
    refine ⟨by omega, by omega, by omega⟩
  · intro t ht
    exact ⟨⟨12 - 2 * t, t, by omega⟩, rfl, by simp only [hurwitzDim, branchCount]; omega⟩
  · intro P ht
    obtain ⟨s, t, h⟩ := P
    simp only [branchCount, hurwitzDim, moduliDim] at ht ⊢
    exact ⟨by omega, ⟨fun h' => by omega, fun h' => by omega⟩, fun h' => by omega⟩
  · intro R _ ⟨i2, h2⟩ ⟨i3, h3⟩ c₂ c₁ c₀
    constructor
    · rintro ⟨r, hr⟩
      have e0 := hr 0
      have e1 := hr 1
      have e2 := hr (-1)
      have hc2 : c₂ = -3 * r := by
        linear_combination i2 * (e1 + e2 - 2 * e0) - (c₂ + 3 * r) * h2
      have hc1 : c₁ = 3 * r * r := by
        linear_combination i2 * (e1 - e2) - (c₁ - 3 * r * r) * h2
      have hc0 : c₀ = -(r * r * r) := by
        linear_combination e0
      subst hc2 hc1 hc0
      constructor <;> ring
    · rintro ⟨h1, h0'⟩
      refine ⟨-c₂ * i3, fun x => ?_⟩
      linear_combination (-c₂ * x * x - x * c₁ * (3 * i3 + 1) - c₀ * (9 * i3 * i3 + 3 * i3 + 1)) * h3
        - 3 * x * i3 * i3 * h1 - i3 * i3 * i3 * h0'
