import OMAStatements.S_mo_460455

open OMA.S_mo_460455

theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  constructor
  · intro A _ _ u a
    exact spectrum.units_conjugate (u := u)
  · intro H _ _ u J
    let K : H ≃ₛₗᵢ[starRingEnd ℂ] H := J.trans u
    letI : RingHomCompTriple (starRingEnd ℂ) (starRingEnd ℂ) (RingHom.id ℂ) :=
      ⟨RingHom.ext (starRingEnd_self_apply (R := ℂ))⟩
    exact ⟨K.trans K, fun _ => rfl⟩
