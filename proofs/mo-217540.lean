import OMAStatements.S_mo_217540

namespace OMA.P_mo_217540

open OMA.S_mo_217540

private theorem localizesAtSmallerPrime {R : Type} [CommRing R]
    (A : CommAlgCat.{0} R) (p q : PrimeSpectrum R) (hpq : p ≤ q)
    [IsLocalization.AtPrime A q.asIdeal] :
    IsLocalization.AtPrime (localizeStep A p) p.asIdeal := by
  let P := p.asIdeal.map (algebraMap R A)
  letI : P.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime q.asIdeal hpq
  have hden : stepDenominators A p = P.primeCompl := by
    change Submonoid.closure (P.primeCompl : Set A) = P.primeCompl
    exact Submonoid.closure_eq P.primeCompl
  let B := localizeStep A p
  letI : Algebra A B := by
    change Algebra A (Localization (stepDenominators A p))
    infer_instance
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsLocalization.AtPrime B P := by
    change IsLocalization P.primeCompl B
    rw [← hden]
    change IsLocalization (stepDenominators A p) (Localization (stepDenominators A p))
    infer_instance
  have hunder : P.comap (algebraMap R A) = p.asIdeal :=
    Ideal.under_map_of_isLocalizationAtPrime q.asIdeal hpq
  simpa only [hunder] using
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization q.asIdeal.primeCompl B P

theorem iteratedIsLocalization {R : Type} [CommRing R] (p : PrimeSpectrum R)
    (qs : List (PrimeSpectrum R)) (h : (p :: qs).Pairwise (· ≤ ·)) :
    IsLocalization.AtPrime (iteratedLocalization p qs) p.asIdeal := by
  induction qs generalizing p with
  | nil =>
    change IsLocalization.AtPrime (Localization.AtPrime p.asIdeal) p.asIdeal
    infer_instance
  | cons q qs ih =>
    obtain ⟨hp, htail⟩ := List.pairwise_cons.mp h
    letI := ih q htail
    exact localizesAtSmallerPrime (iteratedLocalization q qs) p q (hp q (List.mem_cons_self))

end OMA.P_mo_217540

theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs h
  letI := OMA.P_mo_217540.iteratedIsLocalization p qs h
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩
