import OMAStatements.S_mo_371196

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.P_mo_371196

universe u

private lemma geometricallyConnected_of_iso {X Y : Scheme} (f : X ⟶ Y) [IsIso f] :
    GeometricallyConnected f := by
  constructor
  intro K hK y Z fst snd h
  let : IsIso snd := h.isIso_snd_of_isIso
  exact snd.homeomorph.connectedSpace_iff.mpr inferInstance

private lemma generic_fiber_of_open {S : Scheme} (U : S.Opens) {y : S}
    (hy : y ∈ U) : GeometricallyConnected (U.ι.fiberToSpecResidueField y) := by
  let : IsIso (U.ι.fiberToSpecResidueField y) := by
    change IsIso (pullback.snd U.ι (S.fromSpecResidueField y))
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨?_⟩⟩
    intro t
    change t ∈ Set.range (pullback.snd U.ι (S.fromSpecResidueField y))
    rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
    have hy' : y ∈ (U : Set S) := hy
    simpa only [Set.mem_preimage, Scheme.fromSpecResidueField_apply] using hy'
  exact geometricallyConnected_of_iso _

private lemma proper_fiber_outside_open {S : Scheme} (U : S.Opens) {s : S}
    (hs : s ∉ U) : IsProper (U.ι.fiberToSpecResidueField s) := by
  let : IsEmpty (U.ι.fiber s) := ⟨fun x => by
    have hx : U.ι.fiberι s x ∈ U.ι ⁻¹' ({s} : Set S) :=
      (U.ι.range_fiberι s).le ⟨x, rfl⟩
    apply hs
    change s ∈ (U : Set S)
    rw [← Scheme.Opens.range_ι]
    exact ⟨U.ι.fiberι s x, hx⟩⟩
  infer_instance

private lemma not_proper_restriction {S : Scheme} (U V : S.Opens) {η s : S}
    (hηs : η ⤳ s) (hη : η ∈ U) (hsU : s ∉ U) (hsV : s ∈ V) :
    ¬ IsProper (U.ι ∣_ V) := by
  intro h
  let ηV : V.toScheme := ⟨η, hηs.mem_open V.2 hsV⟩
  let sV : V.toScheme := ⟨s, hsV⟩
  have hspec : ηV ⤳ sV := (subtype_specializes_iff _ _).mpr hηs
  have hrange : Set.range (U.ι ∣_ V) = V.ι ⁻¹' (U : Set S) := by
    have hr := Scheme.image_preimage_eq_of_isPullback
      (isPullback_morphismRestrict U.ι V).flip (Set.univ : Set U.toScheme)
    simpa only [Set.preimage_univ, Set.image_univ, Scheme.Opens.range_ι] using hr
  have hηrange : ηV ∈ Set.range (U.ι ∣_ V) := by
    rw [hrange]
    exact hη
  have hsrange := hspec.mem_closed (U.ι ∣_ V).isClosedMap.isClosed_range hηrange
  rw [hrange] at hsrange
  exact hsU hsrange

private lemma int_counterexample : ¬ (type_of% @OMA.S_mo_371196.main.{u}) := by
  intro h
  let e : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  let : IsDomain (ULift.{u} ℤ) := e.injective.isDomain e
  let : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ e.symm
  let S := Spec (CommRingCat.of (ULift.{u} ℤ))
  let r : ULift.{u} ℤ := e.symm 2
  let U : S.Opens := PrimeSpectrum.basicOpen r
  let η : S := (⊥ : PrimeSpectrum (ULift.{u} ℤ))
  let p : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let : p.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  let s : S := (⟨Ideal.comap e.toRingHom p, Ideal.IsPrime.comap _⟩ :
    PrimeSpectrum (ULift.{u} ℤ))
  have hηgen : IsGenericPoint η (Set.univ : Set S) := by
    change IsGenericPoint (⊥ : PrimeSpectrum (ULift.{u} ℤ)) Set.univ
    rw [IsGenericPoint, PrimeSpectrum.closure_singleton, PrimeSpectrum.asIdeal_bot,
      PrimeSpectrum.zeroLocus_bot]
  have hη : η ∈ U := by
    apply (PrimeSpectrum.mem_basicOpen r (⊥ : PrimeSpectrum (ULift.{u} ℤ))).mpr
    intro hr
    have hz := Ideal.mem_bot.mp hr
    have hz' : (2 : ℤ) = 0 := calc
      2 = e r := (e.apply_symm_apply 2).symm
      _ = e 0 := congrArg e hz
      _ = 0 := map_zero e
    exact (by norm_num : (2 : ℤ) ≠ 0) hz'
  have hs : s ∉ U := by
    intro hs
    apply (PrimeSpectrum.mem_basicOpen r (s : PrimeSpectrum (ULift.{u} ℤ))).mp hs
    change e (e.symm 2) ∈ p
    rw [e.apply_symm_apply]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hgen (y : S) (hy : y ∈ genericPoints S) :
      GeometricallyConnected (U.ι.fiberToSpecResidueField y) := by
    have hy' : IsGenericPoint y (Set.univ : Set S) := by
      change closure ({y} : Set S) ∈ irreducibleComponents S at hy
      rwa [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hy
    apply generic_fiber_of_open U
    rwa [hy'.eq hηgen]
  obtain ⟨V, hsV, hp⟩ := h U.toScheme S U.ι s
    inferInstance inferInstance inferInstance inferInstance inferInstance
    hgen (proper_fiber_outside_open U hs)
  exact not_proper_restriction U V (hηgen.specializes (Set.mem_univ s)) hη hs hsV hp

end OMA.P_mo_371196

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371196.main) :=
  OMA.P_mo_371196.int_counterexample
