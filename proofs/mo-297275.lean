import OMAStatements.S_mo_297275

open OMA.S_mo_297275

namespace OMA.P_mo_297275

/-- The writhe homomorphism sends each positive generator to the integer one. -/
def writhe (n : ℕ) : Braid n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) fun r hr => by
    change BraidRel n r at hr
    cases hr <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;>
      rfl

lemma writhe_generator {n : ℕ} (i : Fin n) :
    writhe n (PresentedGroup.of i) = Multiplicative.ofAdd (1 : ℤ) :=
  PresentedGroup.toGroup.of _

/-- Two strands crossing once give a signed wiring diagram of two pseudolines. -/
def twoStrandWord : List (Crossing 1) := [(0, true)]

lemma twoStrandWord_crossesOnce : CrossesOnce twoStrandWord := by
  unfold CrossesOnce
  decide

end OMA.P_mo_297275

open OMA.P_mo_297275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297275.main) := by
  intro h
  have hsquare := h 1 twoStrandWord twoStrandWord_crossesOnce
  have hgen : braidOf twoStrandWord = (PresentedGroup.of (0 : Fin 1) : Braid 1) := by
    simp [twoStrandWord, braidOf]
  rw [hgen] at hsquare
  have himage := congrArg (writhe 1) hsquare
  rw [map_pow, map_one, writhe_generator] at himage
  have htwo : (2 : ℤ) = 0 := congrArg Multiplicative.toAdd himage
  exact (by decide : (2 : ℤ) ≠ 0) htwo
