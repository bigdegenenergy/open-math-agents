import OMAStatements.S_mo_391490
import Mathlib.Algebra.Group.Defs

open OMA.S_mo_391490

namespace OMA.P_mo_391490

def offset (X Y : Bool) : ℕ := if X = Y then 0 else 1

def carry (X Y Z : Bool) : ℕ := if X ≠ Y ∧ Y ≠ Z then 1 else 0

def system : IsogenySystem where
  Obj := Bool
  Hom := fun _ _ => ℕ
  id := fun _ => 0
  comp := fun {X Y Z} g f => g + f + carry X Y Z
  comp_id := by
    intro X Y f
    change f + 0 + carry X X Y = f
    simp [carry]
  id_comp := by
    intro X Y f
    change 0 + f + carry X Y Y = f
    simp [carry]
  comp_assoc := by
    intro W X Y Z h g f
    change h + g + carry X Y Z + f + carry W X Z =
      h + (g + f + carry W X Y) + carry W Y Z
    cases W <;> cases X <;> cases Y <;> cases Z <;> simp [carry] <;> omega
  deg := fun {X Y} f => 2 ^ (f + f + offset X Y)
  deg_id := by
    intro X
    change (2 : ℕ) ^ (0 + 0 + offset X X) = 1
    simp [offset]
  deg_comp := by
    intro X Y Z g f
    change (2 : ℕ) ^ ((g + f + carry X Y Z) + (g + f + carry X Y Z) + offset X Z) =
      2 ^ (g + g + offset Y Z) * 2 ^ (f + f + offset X Y)
    rw [← pow_add]
    congr 1
    cases X <;> cases Y <;> cases Z <;> simp [carry, offset] <;> omega
  isConstant := fun _ => False

end OMA.P_mo_391490

open OMA.P_mo_391490

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391490.main) := by
  intro claim
  have squares : ∀ e : system.Hom false false, ∃ n : ℕ, system.deg e = n ^ 2 := by
    intro e
    change ℕ at e
    refine ⟨2 ^ (e : ℕ), ?_⟩
    change (2 : ℕ) ^ (e + e + 0) = (2 ^ e) ^ 2
    rw [Nat.add_zero, pow_add, pow_two]
  have isogenies : ∃ (f : system.Hom false true) (g : system.Hom true false),
      system.deg f = 2 ∧ system.deg g = 2 ∧
      system.deg (system.comp g f) = 2 ^ 2 ∧ system.deg (system.comp f g) = 2 ^ 2 := by
    exact ⟨(0 : ℕ), (0 : ℕ), rfl, rfl, rfl, rfl⟩
  obtain ⟨f, g, h, _⟩ := claim system false true 2 Nat.prime_two id id squares isogenies
  change ℕ at f g
  change g + f + 1 = 0 at h
  omega
