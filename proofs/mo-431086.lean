import OMAStatements.S_mo_431086
import Mathlib.Tactic

open OMA.S_mo_431086

namespace OMA.P_mo_431086

theorem B_sub_left {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (a b c : V) :
    F.B (a - b) c = F.B a c - F.B b c :=
  eq_sub_of_add_eq (by rw [← F.B_add_left, sub_add_cancel])

theorem B_sub_right {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (a b c : V) :
    F.B a (b - c) = F.B a b - F.B a c :=
  eq_sub_of_add_eq (by rw [← F.B_add_right, sub_add_cancel])

theorem key {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (a b c : V) :
    F.B (F.B a b) c = F.B a (F.B b c) + F.P12 a b c - F.P21 a b c := by
  have h := F.assoc_111 a b c
  rw [sub_eq_iff_eq_add] at h
  rw [h]; abel

theorem br_skew {R L : Type} [CommRing R] [AddCommGroup L] [Module R L] (A : LieAlg R L)
    (x y : L) : A.bracket y x = -A.bracket x y := by
  have h := A.alt (x + y)
  rw [A.add_left, A.add_right, A.add_right, A.alt, A.alt] at h
  rw [eq_neg_iff_add_eq_zero]
  rw [← h]; abel

theorem br_neg {R L : Type} [CommRing R] [AddCommGroup L] [Module R L] (A : LieAlg R L)
    (x y : L) : A.bracket x (-y) = -A.bracket x y := by
  have h := A.smul_right (-1) x y
  simpa only [neg_smul, one_smul] using h

end OMA.P_mo_431086

open OMA.P_mo_431086

theorem OMA.solution : type_of% @OMA.S_mo_431086.main := by
  refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · intro R _ ⟨i2, h2⟩ ⟨i3, h3⟩ F
    refine ⟨-F.a * i2, -(F.b + 2 * F.a * (-F.a * i2)) * i3, ⟨⟨1, one_mul 1⟩, ?_, ?_⟩, ?_⟩
    · linear_combination (-F.a) * h2
    · linear_combination (-(F.b + 2 * F.a * (-F.a * i2))) * h3
    · rintro l2' l3' ⟨_, e1, e2⟩
      have hl2 : l2' = -F.a * i2 := by linear_combination i2 * e1 - l2' * h2
      exact ⟨hl2, by linear_combination i3 * e2 - l3' * h3 - 2 * F.a * i3 * hl2⟩
  · intro h
    have h1 : (1 : F2) = 0 := congrArg (fun p => p.2.1) h
    exact absurd h1 (by decide)
  · rintro ⟨u, l2, l3, ⟨v, hv⟩, h1, h2⟩
    revert hv h1 h2
    cases u <;> cases v <;> cases l2 <;> cases l3 <;> decide
  · intro h
    have h1 : (0 : F3) * 0 + 8 * 1 = 0 := congrArg (fun p => p.2.2) h
    exact absurd h1 (by decide)
  · rintro ⟨u, l2, l3, ⟨v, hv⟩, h1, h2⟩
    revert hv h1 h2
    cases u <;> cases v <;> cases l2 <;> cases l3 <;> decide
  · intro V _ F
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ y
      simp only [fglBracket, F.B_add_left, F.B_add_right]; abel
    · intro x y₁ y₂
      simp only [fglBracket, F.B_add_left, F.B_add_right]; abel
    · intro x; simp [fglBracket]
    · intro x y; simp only [fglBracket]; abel
    · intro x y z
      simp only [fglBracket, B_sub_left, B_sub_right, key]
      rw [F.P12_symm x z y, F.P12_symm y x z, F.P12_symm z y x,
        F.P21_symm y x z, F.P21_symm x z y, F.P21_symm z y x]
      abel
    · intro G S hS hG x y
      simp only [fglBracket, hG, hS y x]; abel
  · intro R L _ _ _ ⟨i2, h2⟩ ⟨i3, h3⟩ A
    let c : R := i2 * i2 * i3
    refine ⟨{
      B := fun x y => i2 • A.bracket x y
      B_add_left := fun x₁ x₂ y => by simp only [A.add_left, smul_add]
      B_add_right := fun x y₁ y₂ => by simp only [A.add_right, smul_add]
      P21 := fun x₁ x₂ y => c • (A.bracket x₁ (A.bracket x₂ y) + A.bracket x₂ (A.bracket x₁ y))
      P21_symm := fun x₁ x₂ y => by simp only [add_comm]
      P12 := fun x y₁ y₂ => c • (A.bracket y₁ (A.bracket y₂ x) + A.bracket y₂ (A.bracket y₁ x))
      P12_symm := fun x y₁ y₂ => by simp only [add_comm]
      assoc_111 := fun x y z => by
        have hJ := A.jacobi x y z
        simp only [A.smul_left, A.smul_right]
        have e1 : A.bracket (A.bracket x y) z = -A.bracket z (A.bracket x y) := br_skew A z _
        have e2 : A.bracket z (A.bracket y x) = -A.bracket z (A.bracket x y) := by
          rw [br_skew A x y, br_neg]
        have e3 : A.bracket y (A.bracket x z) = -A.bracket y (A.bracket z x) := by
          rw [br_skew A z x, br_neg]
        rw [e1, br_skew A x (A.bracket y z), br_skew A y (A.bracket z x)] at hJ
        have hr : A.bracket z (A.bracket x y) =
            -A.bracket x (A.bracket y z) - A.bracket y (A.bracket z x) := by
          rw [← sub_eq_zero, ← neg_eq_zero, ← hJ]; abel
        rw [e1, e2, e3, hr]
        match_scalars <;> simp only [c] <;>
          first | ring1 | linear_combination (-(i2 * i2)) * h3 | linear_combination (i2 * i2) * h3
      }, ?_, ?_⟩
    · intro x y
      simp only [fglBracket]
      rw [br_skew A x y]
      match_scalars <;> first | ring1 | linear_combination h2 | linear_combination -h2
    · intro hab
      refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [hab]
