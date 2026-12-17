import OMAStatements.S_mo_227033
import Mathlib

open OMA.S_mo_227033

namespace OMA.P_mo_227033

def bc {G A : Type} [Group G] [AddCommGroup A] (α : Cocycle3 G A) (c : G) (x y : G) : A :=
  -(α.fn c x y - α.fn (c * x * c⁻¹) c y + α.fn (c * x * c⁻¹) (c * y * c⁻¹) c)

theorem inner_cob {G A : Type} [Group G] [AddCommGroup A] (α : Cocycle3 G A) (c x y z : G) :
    α.fn (c * x * c⁻¹) (c * y * c⁻¹) (c * z * c⁻¹) - α.fn x y z = coboundary3Fn (bc α c) x y z := by
  have e1 : ∀ u : G, c * u * c⁻¹ * c = c * u := fun u => by group
  have e2 : ∀ u v : G, c * u * c⁻¹ * (c * v * c⁻¹) = c * (u * v) * c⁻¹ := fun u v => by group
  have h1 := α.cocycle c x y z
  have h2 := α.cocycle (c * x * c⁻¹) c y z
  have h3 := α.cocycle (c * x * c⁻¹) (c * y * c⁻¹) c z
  have h4 := α.cocycle (c * x * c⁻¹) (c * y * c⁻¹) (c * z * c⁻¹) c
  simp only [e1, e2] at h2 h3 h4
  simp only [coboundary3Fn, bc]
  linear_combination (norm := abel) h2 - h1 + h4 - h3

end OMA.P_mo_227033

open OMA.P_mo_227033 in
theorem OMA.solution : type_of% @OMA.S_mo_227033.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G A _ _
    refine ⟨fun β => ⟨⟨coboundary3Fn β, ?_⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z w
      simp only [coboundary3Fn, mul_assoc]
      abel
    · intro α
      exact ⟨fun _ _ => 0, fun x y z => by simp [coboundary3Fn]⟩
    · rintro α₁ α₂ ⟨β, hβ⟩
      refine ⟨fun x y => -β x y, fun x y z => ?_⟩
      have := hβ x y z
      simp only [coboundary3Fn] at *
      rw [← neg_sub, this]
      abel
    · rintro α₁ α₂ α₃ ⟨β₁, h₁⟩ ⟨β₂, h₂⟩
      refine ⟨fun x y => β₁ x y + β₂ x y, fun x y z => ?_⟩
      rw [show α₁.fn x y z - α₃.fn x y z
          = (α₁.fn x y z - α₂.fn x y z) + (α₂.fn x y z - α₃.fn x y z) by abel, h₁, h₂]
      simp only [coboundary3Fn]
      abel
    · rintro H _ f α₁ α₂ ⟨β, hβ⟩
      refine ⟨fun x y => β (f.toFun x) (f.toFun y), fun x y z => ?_⟩
      have := hβ (f.toFun x) (f.toFun y) (f.toFun z)
      simp only [pullback3, coboundary3Fn] at *
      rw [f.map_mul, f.map_mul]
      exact this
    · intro H K _ _ f g α
      rfl
  · intro G A _ _ α c
    refine ⟨⟨bc α c, fun x y z => inner_cob α c x y z⟩, fun H _ j₁ j₂ hj => ?_⟩
    refine ⟨fun x y => bc α c (j₁.toFun x) (j₁.toFun y), fun x y z => ?_⟩
    simp only [pullback3, hj]
    rw [inner_cob α c (j₁.toFun x) (j₁.toFun y) (j₁.toFun z)]
    simp only [coboundary3Fn, j₁.map_mul]
  · intro K _ φ₁ φ₂
    refine ⟨?_, ?_⟩
    · rintro ⟨ψ, ψinv, h1, h2, h3⟩
      refine ⟨fun p => ⟨ψinv.toFun p.fst, p.snd⟩, fun q => ⟨ψ.toFun q.fst, q.snd⟩, ?_, ?_, ?_⟩
      · rintro ⟨k, b⟩
        simp only [h2]
      · rintro ⟨k, b⟩
        simp only [h1]
      · rintro ⟨k1, b1⟩ ⟨k2, b2⟩
        cases b1 <;> simp [semiMul, actZ2, ψinv.map_mul, h3, h1]
    · rintro ⟨c, hc, hφ⟩
      have hc' : φ₁.toHom.toFun c = c⁻¹ := eq_inv_of_mul_eq_one_right hc
      have h1 : φ₁.toHom.toFun 1 = 1 := by
        have := φ₁.toHom.map_mul 1 1
        rw [one_mul] at this
        exact (left_eq_mul.mp this)
      refine ⟨fun p => ⟨p.fst * cond p.snd c 1, p.snd⟩,
        fun q => ⟨q.fst * cond q.snd c⁻¹ 1, q.snd⟩, ?_, ?_, ?_, ?_⟩
      · rintro ⟨k, b⟩
        cases b <;> simp
      · rintro ⟨k, b⟩
        cases b <;> simp
      · intro k
        simp
      · rintro ⟨k1, b1⟩ ⟨k2, b2⟩
        cases b1 <;> cases b2 <;>
          simp [semiMul, actZ2, φ₁.toHom.map_mul, hφ, hc', h1, mul_assoc]
  · refine ⟨by norm_num, ?_⟩
    intro B _ res cor hres hcor hrc
    have h12 : ∀ x : Z12, (1288 : ℕ) • x = (4 : ℕ) • x := by
      intro x
      cases x <;> decide +kernel
    have hc0 : cor 0 = 0 := by simpa using hcor 0 0
    refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
    · have := hrc x
      rw [hx, hc0, h12] at this
      exact this.symm
    · have e := congrArg cor hxy
      rw [hrc, hrc, h12, h12] at e
      have hx4 : (4 : ℕ) • x = x := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul, hx, zero_add]
      have hy4 : (4 : ℕ) • y = y := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul, hy, zero_add]
      rw [hx4, hy4] at e
      exact e
