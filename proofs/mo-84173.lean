import OMAStatements.S_mo_84173
import Mathlib.Tactic.Ring

open OMA.S_mo_84173

namespace OMA.P_mo_84173

lemma map_sub {A : Type} [CommRing A] (D : RingDeriv A) (x y : A) :
    D.toFun (x - y) = D.toFun x - D.toFun y := by
  have h := D.map_add (x - y) y
  rw [sub_add_cancel] at h
  calc
    D.toFun (x - y) = (D.toFun (x - y) + D.toFun y) - D.toFun y := by
      rw [add_sub_cancel_right]
    _ = D.toFun x - D.toFun y := by rw [← h]

lemma map_zero {A : Type} [CommRing A] (D : RingDeriv A) : D.toFun 0 = 0 := by
  simpa only [sub_self] using map_sub D 0 0

end OMA.P_mo_84173

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_84173.main := by
  intro A inst X₁ X₂ P₁ P₂ c11 c12 c21 c22 cp
  refine ⟨?_, ?_, ?_⟩
  · intro f g
    unfold nhBracket
    ring
  · intro f g h
    unfold nhBracket
    simp only [RingDeriv.map_mul]
    ring
  · have jac (f g h : A) :
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ f g) h +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ g h) f +
        nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ h f) g =
          (X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f)) *
            (P₁.toFun g * P₂.toFun h - P₂.toFun g * P₁.toFun h) +
          (X₂.toFun (X₁.toFun g) - X₁.toFun (X₂.toFun g)) *
            (P₁.toFun h * P₂.toFun f - P₂.toFun h * P₁.toFun f) +
          (X₂.toFun (X₁.toFun h) - X₁.toFun (X₂.toFun h)) *
            (P₁.toFun f * P₂.toFun g - P₂.toFun f * P₁.toFun g) := by
      unfold nhBracket
      simp only [OMA.P_mo_84173.map_sub, RingDeriv.map_add, RingDeriv.map_mul,
        c11, c12, c21, c22, cp]
      ring
    refine ⟨jac, ?_⟩
    intro p₁ p₂ hp11 hp12 hp21 hp22 hx11 hx12 hx21 hx22
    constructor
    · intro hj f
      have h := jac f p₁ p₂
      rw [hj f p₁ p₂] at h
      simp only [hp11, hp12, hp21, hp22, hx11, hx12, hx21, hx22, OMA.P_mo_84173.map_zero, sub_self,
        one_mul, zero_mul, mul_zero, sub_zero, mul_one, add_zero] at h
      exact (sub_eq_zero.mp h.symm).symm
    · intro hc f g h
      rw [jac f g h]
      simp only [hc, sub_self, zero_mul, add_zero]
