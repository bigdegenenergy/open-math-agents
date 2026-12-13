import OMAStatements.S_mo_49479

open OMA.S_mo_49479

namespace OMA.P_mo_49479

def shear {R : Type} [CommRing R] (a : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two_of]⟩

theorem shear_injective {R : Type} [CommRing R] :
    Function.Injective (shear (R := R)) := by
  intro a b h
  exact congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) R =>
    (m : Matrix (Fin 2) (Fin 2) R) 0 1) h

theorem shear_zero {R : Type} [CommRing R] : shear (0 : R) = 1 := by
  apply Subtype.val_injective
  change !![1, 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) R)
  exact Matrix.one_fin_two.symm

theorem shear_add {R : Type} [CommRing R] (a b : R) :
    shear (a + b) = shear a * shear b := by
  apply Subtype.val_injective
  change !![1, a + b; 0, 1] = !![1, a; 0, 1] * !![1, b; 0, 1]
  simp [Matrix.mul_fin_two, add_comm]

def shearHom (R : Type) [CommRing R] :
    Multiplicative R →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun x := shear x.toAdd
  map_one' := shear_zero
  map_mul' a b := shear_add a.toAdd b.toAdd

end OMA.P_mo_49479

open OMA.P_mo_49479

theorem OMA.solution : type_of% @OMA.S_mo_49479.main := by
  constructor
  · intro R _
    refine ⟨shearHom R, ?_, fun _ => rfl, ?_⟩
    · intro a b h
      exact congrArg (Multiplicative.ofAdd (α := R))
        (shear_injective (R := R) (show shear a.toAdd = shear b.toAdd from h))
    · intro a n
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
      rfl
  · intro G R _ _ ψ
    constructor
    · rintro ⟨ρ, hρ⟩
      have h (g : G) : ρ g = shear (ψ g) := Subtype.val_injective (hρ g)
      constructor
      · apply shear_injective
        rw [← h, map_one, shear_zero]
      · intro g k
        apply shear_injective
        rw [← h, map_mul, shear_add, ← h, ← h]
    · rintro ⟨hone, hmul⟩
      refine ⟨{
        toFun := fun g => shear (ψ g)
        map_one' := by rw [hone, shear_zero]
        map_mul' := fun g k => by rw [hmul, shear_add]
      }, fun _ => rfl⟩
