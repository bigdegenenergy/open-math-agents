import OMAStatements.S_mo_237260
import Mathlib.Tactic.Linarith

open OMA.S_mo_237260

theorem OMA.solution : type_of% @OMA.S_mo_237260.main := by
  intro E F G _ _ _ _ _ _ dA_star dA P B_A c ε DeltaA LB
    hε hc hker hdecomp hcoerc hpert
  have hb (β : E) : LB β = DeltaA β + P (dA_star β) := rfl
  have hbound (β : E) (hβ : β ∈ B_A) :
      (c - ε) * ‖β‖ ≤ ‖LB β‖ := by
    have hsplit : DeltaA β = LB β + -(P (dA_star β)) := by
      rw [hb, add_neg_cancel_right]
    have htriangle : ‖DeltaA β‖ ≤ ‖LB β‖ + ‖P (dA_star β)‖ := by
      calc
        ‖DeltaA β‖ = ‖LB β + -(P (dA_star β))‖ := congrArg norm hsplit
        _ ≤ ‖LB β‖ + ‖-(P (dA_star β))‖ := norm_add_le _ _
        _ = ‖LB β‖ + ‖P (dA_star β)‖ := by rw [norm_neg]
    linarith [hcoerc β hβ, hpert β hβ]
  have hinj (β : E) (hβ : β ∈ B_A) (hz : LB β = 0) : β = 0 := by
    by_contra hne
    have hpos := mul_pos (sub_pos.mpr hc) (norm_pos_iff.mpr hne)
    have hle := hbound β hβ
    rw [hz, norm_zero] at hle
    exact (not_le_of_gt hpos) hle
  have hvanish (β : E) (hβ : β ∈ LinearMap.ker DeltaA) : LB β = 0 := by
    rw [hker, LinearMap.mem_ker] at hβ
    change (dA + P) (dA_star β) = 0
    rw [hβ, map_zero]
  refine ⟨?_, hbound, hinj⟩
  apply le_antisymm
  · intro β hβ
    obtain ⟨β₀, h₀, β₁, h₁, rfl⟩ := hdecomp β
    have hz : LB (β₀ + β₁) = 0 := LinearMap.mem_ker.mp hβ
    rw [map_add, hvanish β₀ h₀, zero_add] at hz
    simpa [hinj β₁ h₁ hz] using h₀
  · intro β hβ
    exact LinearMap.mem_ker.mpr (hvanish β hβ)
