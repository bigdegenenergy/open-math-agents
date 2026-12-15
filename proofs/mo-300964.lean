import OMAStatements.S_mo_300964

open Set TopologicalSpace OMA.S_mo_300964

namespace OMA.P_mo_300964

variable {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [Preorder T]

lemma sigma_menger {S : Set Y} (hS : OMA.S_mo_300964.IsSigmaCompact S) : IsMenger S := by
  classical
  obtain ⟨K, hK, rfl⟩ := hS
  intro U hU
  have h n := (hK n).elim_finite_subcover_image (c := id) (hU n).1
    ((subset_iUnion K n).trans (hU n).2)
  choose F hFU hFin hCov using h
  refine ⟨fun n => (hFin n).toFinset, fun n => ?_, ?_⟩
  · simpa only [Finite.coe_toFinset] using hFU n
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (hCov n hn)
  exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨V, (hFin n).mem_toFinset.mpr hV, hxV⟩⟩

lemma pull_cover {f : X → Y} (hf : Continuous f) {S : Set X} {U : Set (Set Y)}
    (ho : ∀ V ∈ U, IsOpen V) (hc : f '' S ⊆ ⋃ V ∈ U, V) :
    (∀ W ∈ (fun V : Set Y => f ⁻¹' V) '' U, IsOpen W) ∧
      S ⊆ ⋃ W ∈ (fun V : Set Y => f ⁻¹' V) '' U, W := by
  constructor
  · rintro W ⟨V, hV, rfl⟩
    exact (ho V hV).preimage hf
  · intro x hx
    obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (hc (mem_image_of_mem f hx))
    exact mem_biUnion (mem_image_of_mem (fun V : Set Y => f ⁻¹' V) hV) hxV

lemma antichain_below (D : Set T) : ∃ A : Set T, A ⊆ D ∧ IsForcingAntichain A ∧
    ∀ p ∈ D, ∃ a ∈ A, ∃ r : T, r ≤ p ∧ r ≤ a := by
  classical
  let candidates : Set (Set T) := {A | A ⊆ D ∧ IsForcingAntichain A}
  obtain ⟨A, hA⟩ := zorn_subset candidates (fun C hC hChain => by
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun B hB p hp => mem_sUnion_of_mem hp hB⟩
    · intro p hp
      obtain ⟨B, hB, hpB⟩ := mem_sUnion.mp hp
      exact (hC hB).1 hpB
    · intro p hp q hq hpq
      obtain ⟨B, hB, hpB⟩ := mem_sUnion.mp hp
      obtain ⟨E, hE, hqE⟩ := mem_sUnion.mp hq
      rcases hChain.total hB hE with hBE | hEB
      · exact (hC hE).2 p (hBE hpB) q hqE hpq
      · exact (hC hB).2 p hpB q (hEB hqE) hpq)
  refine ⟨A, hA.1.1, hA.1.2, ?_⟩
  intro p hp
  by_contra h
  have hpA : p ∉ A := fun hpA => h ⟨p, hpA, p, le_rfl, le_rfl⟩
  have hins : insert p A ∈ candidates := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact hp
      · exact hA.1.1 hx
    · intro x hx y hy hxy
      rcases mem_insert_iff.mp hx with hxp | hxA <;>
        rcases mem_insert_iff.mp hy with hyp | hyA
      · exact (hxy (hxp.trans hyp.symm)).elim
      · subst x
        rintro ⟨r, hrp, hry⟩
        exact h ⟨y, hyA, r, hrp, hry⟩
      · subst y
        rintro ⟨r, hrx, hrp⟩
        exact h ⟨x, hxA, r, hrp, hrx⟩
      · exact hA.1.2 x hxA y hyA hxy
  exact hpA ((hA.2 hins (subset_insert p A)) (mem_insert p A))

lemma forcing_cover [SecondCountableTopology Y] (S : Set Y) {ι : Type} (V : ι → Set Y)
    (cond : ι → T) (hCCC : HasCCC T) (ho : ∀ i, IsOpen (V i))
    (hc : ∀ y ∈ S, ∀ q : T, ∃ p : T, p ≤ q ∧ ∃ i : ι, p ≤ cond i ∧ y ∈ V i) :
    ∃ J : Set ι, J.Countable ∧
      ∀ y ∈ S, ∀ q : T, ∃ r : T, r ≤ q ∧ ∃ j ∈ J, r ≤ cond j ∧ y ∈ V j := by
  classical
  let D (b : countableBasis Y) : Set T := {p | ∃ i, p ≤ cond i ∧ (b : Set Y) ⊆ V i}
  choose A hAD hAnti hCompat using fun b => antichain_below (D b)
  have hPick (b : countableBasis Y) (a : A b) := hAD b a.property
  choose j hj hbj using hPick
  haveI (b : countableBasis Y) : Countable (A b) := (hCCC _ (hAnti b)).to_subtype
  refine ⟨⋃ b, range (j b), countable_iUnion (fun b => countable_range (j b)), ?_⟩
  intro y hy q
  obtain ⟨p, hpq, i, hpi, hyi⟩ := hc y hy q
  obtain ⟨B, hB, hyB, hBi⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hyi (ho i)
  let b : countableBasis Y := ⟨B, hB⟩
  obtain ⟨a, ha, r, hrp, hra⟩ := hCompat b p ⟨i, hpi, hBi⟩
  exact ⟨r, hrp.trans hpq, j b ⟨a, ha⟩, mem_iUnion.mpr ⟨b, mem_range_self _⟩,
    hra.trans (hj b ⟨a, ha⟩), hbj b ⟨a, ha⟩ hyB⟩

end OMA.P_mo_300964

open OMA.P_mo_300964

theorem OMA.solution : type_of% @OMA.S_mo_300964.main := by
  classical
  refine ⟨?_, ?_, fun Y _ _ S => HereditarilyLindelofSpace.isLindelof S, ?_⟩
  · intro Y _ S
    refine ⟨fun hc => sigma_menger ⟨fun _ => S, fun _ => hc, (iUnion_const S).symm⟩, sigma_menger, ?_, ?_⟩
    · intro h U hU
      obtain ⟨V, hV, hCov⟩ := h U hU
      refine ⟨fun n => {V n}, fun n W hW => ?_, fun x hx => ?_⟩
      · simpa using (show W = V n from by simpa using hW) ▸ hV n
      · obtain ⟨n, hn⟩ := mem_iUnion.mp (hCov hx)
        exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨V n, by simp, hn⟩⟩
    · intro h
      apply isLindelof_of_countable_subcover
      intro ι U ho hc
      obtain ⟨F, hF, hCov⟩ := h (fun _ => range U) (fun _ => by
        refine ⟨?_, ?_⟩
        · rintro V ⟨i, rfl⟩
          exact ho i
        · intro x hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
          exact mem_biUnion (mem_range_self i) hi)
      have hPick (n : ℕ) (V : F n) := hF n V.property
      choose j hj using hPick
      refine ⟨⋃ n, range (j n), countable_iUnion (fun n => countable_range (j n)), ?_⟩
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hCov hx)
      obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hn
      refine mem_biUnion (mem_iUnion.mpr ⟨n, mem_range_self ⟨V, hV⟩⟩) ?_
      rwa [hj n ⟨V, hV⟩]
  · intro X Y _ _ f S hf
    refine ⟨?_, ?_, ?_, fun h => h.image hf⟩
    · rintro ⟨K, hK, rfl⟩
      exact ⟨fun n => f '' K n, fun n => (hK n).image hf, image_iUnion⟩
    · intro h U hU
      obtain ⟨W, hW, hCov⟩ := h _ (fun n => pull_cover hf (hU n).1 (hU n).2)
      choose V hV hEq using hW
      refine ⟨V, hV, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hCov hx)
      rw [← hEq n] at hn
      exact mem_iUnion.mpr ⟨n, hn⟩
    · intro h U hU
      obtain ⟨F, hF, hCov⟩ := h _ (fun n => pull_cover hf (hU n).1 (hU n).2)
      have hPick (n : ℕ) (W : F n) := hF n W.property
      choose V hV hEq using hPick
      refine ⟨fun n => (F n).attach.image (V n), ?_, ?_⟩
      · intro n W hW
        obtain ⟨Z, _, rfl⟩ := Finset.mem_image.mp hW
        exact hV n Z
      · rintro y ⟨x, hx, rfl⟩
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hCov hx)
        obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp hn
        change x ∈ (⟨W, hW⟩ : F n).val at hxW
        rw [← hEq n ⟨W, hW⟩] at hxW
        exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨V n ⟨W, hW⟩,
          Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩, hxW⟩⟩
  · intro T _ Y _ _ S ι V cond
    exact forcing_cover S V cond
