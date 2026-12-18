import OMAStatements.S_mo_164983

open OMA.S_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  constructor
  · by_cases hc : IsCyclic G
    · exact Or.inl hc
    · exact Or.inr ⟨h, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two h).mp hc⟩
  · rintro ⟨hc, hk⟩
    letI : IsKleinFour G := hk
    exact IsKleinFour.not_isCyclic hc
