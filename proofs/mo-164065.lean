import OMAStatements.S_mo_164065
import Mathlib.RingTheory.Localization.Ideal

open OMA.S_mo_164065

namespace OMA.P_mo_164065

lemma finite_local_generators {A : Type} [CommRing A] (I : Ideal A) (f : A)
    [IsNoetherianRing (Localization.Away f)] :
    ∃ t : Finset A, (↑t : Set A) ⊆ I ∧
      I.map (algebraMap A (Localization.Away f)) ≤
        (Ideal.span (↑t : Set A)).map (algebraMap A (Localization.Away f)) := by
  classical
  let g := algebraMap A (Localization.Away f)
  obtain ⟨u, hu⟩ := (I.map g).fg_of_isNoetherianRing
  have hfrac (z : ↥u) :
      ∃ p : I × Submonoid.powers f, (z : Localization.Away f) * g p.2 = g p.1 :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) _).mp
      (hu ▸ Ideal.subset_span z.property)
  choose p hp using hfrac
  let t := u.attach.image (fun z => (p z).1.val)
  have ht (z : ↥u) : (p z).1.val ∈ t :=
    Finset.mem_image_of_mem _ (Finset.mem_attach u z)
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact (p z).1.property
  · rw [← hu, Ideal.span_le]
    intro z hz
    have hm : g (p ⟨z, hz⟩).1 ∈ (Ideal.span (↑t : Set A)).map g :=
      Ideal.mem_map_of_mem g (Ideal.subset_span (ht ⟨z, hz⟩))
    apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (p ⟨z, hz⟩).2)).mp
    rw [mul_comm]
    exact (hp ⟨z, hz⟩).symm ▸ hm

end OMA.P_mo_164065

theorem OMA.solution : type_of% @OMA.S_mo_164065.main := by
  classical
  intro A _ s hs h
  apply (isNoetherianRing_iff_ideal_fg A).mpr
  intro I
  have H (f : ↥s) := by
    letI := h f.val f.property
    exact OMA.P_mo_164065.finite_local_generators I f.val
  choose t ht hmap using H
  let u := s.attach.biUnion t
  let J := Ideal.span (↑u : Set A)
  refine ⟨u, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · intro x hx
    obtain ⟨f, _, hxf⟩ := Finset.mem_biUnion.mp hx
    exact ht f hxf
  · change I ≤ J
    rw [IsLocalization.ideal_eq_iInf_under_map_away hs J]
    refine le_iInf fun f => le_iInf fun hf => Ideal.map_le_iff_le_comap.mp ?_
    refine (hmap ⟨f, hf⟩).trans (Ideal.map_mono (Ideal.span_le.mpr ?_))
    intro x hx
    exact Ideal.subset_span (Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, hx⟩)
