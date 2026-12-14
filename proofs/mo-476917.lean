import OMAStatements.S_mo_476917
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_476917

namespace OMA.P_mo_476917

theorem bPlus_eq {K : Type} [Field K] {g h : BPlus K}
    (ha : g.a = h.a) (hb : g.b = h.b) : g = h := by
  cases g
  cases h
  cases ha
  cases hb
  rfl

end OMA.P_mo_476917

open OMA.P_mo_476917

theorem OMA.solution : type_of% @OMA.S_mo_476917.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G W _ _ R r g h
    simp only [sklyaninCoboundary, R.ad_mul, sub_eq_add_neg, R.ad_add, R.ad_neg]
    abel
  · intro G W _ _ R c hc
    have h : c 1 = c 1 + c 1 := by
      simpa only [one_mul, R.ad_one] using hc 1 1
    have hone : c 1 = 0 := by
      apply add_left_cancel (a := c 1)
      simpa only [add_zero] using h.symm
    refine ⟨hone, fun g => ?_⟩
    have hi : 0 = c g⁻¹ + R.Ad g⁻¹ (c g) := by
      simpa only [inv_mul_cancel, hone] using hc g⁻¹ g
    calc
      c g⁻¹ = (c g⁻¹ + R.Ad g⁻¹ (c g)) - R.Ad g⁻¹ (c g) := by abel
      _ = -R.Ad g⁻¹ (c g) := by rw [← hi, zero_sub]
  · intro K _ u v w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [bBracket]
    · apply Prod.ext <;> simp [bBracket] <;> ring
    · apply Prod.ext <;> simp [bBracket] <;> ring
    · rfl
    · simp [bDelta, bWedge]
    · simp [bBracket, bAdLie, bDelta] <;> ring
  · intro K _ _ h
    obtain ⟨r, hr⟩ := h
    have he : (1 : K) = 0 := by
      simpa [bDelta, bAdLie] using hr ((0, 1) : K × K)
    exact one_ne_zero he
  · intro K _ g₁ g₂ g₃ u v w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply bPlus_eq
      · simp [bMul, mul_assoc]
      · simp only [bMul]
        field_simp [g₂.ha, g₃.ha] <;> ring
    · apply bPlus_eq <;> simp [bMul, bOne]
    · apply bPlus_eq <;> simp [bMul, bOne]
    · apply bPlus_eq <;> simp [bMul, bInv, bOne, g₁.ha]
    · apply bPlus_eq <;> simp [bMul, bInv, bOne, g₁.ha]
    · apply Prod.ext <;> simp [bAd, bBracket] <;> ring
    · simp [bWedge, bAd, bAdWedge] <;> ring
    · simp [bAdWedge, bMul] <;> ring
    · simp only [bCocycle, bAdWedge, bMul]
      field_simp [g₂.ha] <;> ring
  · intro K _ φ hc hd hu g
    let d : BPlus K := ⟨g.a, 0, g.ha⟩
    let n : BPlus K := ⟨1, g.a⁻¹ * g.b, one_ne_zero⟩
    have he : bMul d n = g := by
      apply bPlus_eq <;> simp [d, n, bMul, ← mul_assoc, g.ha]
    calc
      φ g = φ (bMul d n) := congrArg φ he.symm
      _ = φ d + bAdWedge d (φ n) := hc d n
      _ = bCocycle g := by
        simp [d, n, hd, hu, bAdWedge, bCocycle, mul_assoc, g.ha]
  · intro K _ a b f g h s t
    refine ⟨?_, ?_, ?_⟩ <;> simp only [poissonB, poissonJet1] <;> ring
  · intro K _ g₁ g₂ f h
    simp only [poissonProd, poissonB, bMul]
    field_simp [g₂.ha] <;> ring
  · intro K _ a b
    simp [poissonB]
