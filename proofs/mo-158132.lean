import OMAStatements.S_mo_158132
import Mathlib.Topology.Maps.Proper.Basic

open OMA.S_mo_158132

theorem OMA.solution : type_of% @OMA.S_mo_158132.main := by
  constructor
  · intro X _ _ Φ hΦ a b
    let S : Set X := {x | ∃ t ∈ Set.Icc a b, Φ (t, x) = x}
    change IsClosed S ∧ (Dense S → ∀ x : X, x ∈ S)
    let T := Set.Icc a b
    letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
    let E : Set (T × X) := {p | Φ (p.1.val, p.2) = p.2}
    have hE : IsClosed E :=
      isClosed_eq
        (hΦ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        continuous_snd
    have hImage : Prod.snd '' E = S := by
      ext x
      constructor
      · rintro ⟨⟨t, y⟩, hy, rfl⟩
        exact ⟨t.val, t.property, hy⟩
      · rintro ⟨t, ht, hx⟩
        exact ⟨(⟨t, ht⟩, x), hx, rfl⟩
    have hS : IsClosed S := hImage ▸ isClosedMap_snd_of_compactSpace E hE
    refine ⟨hS, fun h x => ?_⟩
    simpa only [hS.closure_eq] using h x
  · exact ⟨Rat.denseRange_cast, (Set.countable_range _).measure_zero _⟩
