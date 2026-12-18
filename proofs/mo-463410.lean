import OMAStatements.S_mo_463410
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Hom

open OMA.S_mo_463410

theorem OMA.solution : type_of% @OMA.S_mo_463410.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ Q _ π ρ H hs hH m hm
    have hd := H.index_map_dvd (hs.1 m hm)
    exact ⟨hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hH) hd⟩
  · intro G _ Q _ π ρ H M hs hM m hm h
    have hc := hs.2 m M hM.1 hm h
    have hk : (π m).ker ≤ H := by
      intro g hg
      apply hM.2
      change π M g = 1
      change π m g = 1 at hg
      rw [← hc g, hg, map_one]
    refine ⟨H.index_map_eq (hs.1 m hm) hk, ?_⟩
    apply Subgroup.ext
    intro y
    obtain ⟨g, rfl⟩ := hs.1 m hm y
    change π m g ∈ H.map (π m) ↔ ρ m M h (π m g) ∈ H.map (π M)
    rw [hc g]
    change g ∈ (H.map (π m)).comap (π m) ↔ g ∈ (H.map (π M)).comap (π M)
    rw [Subgroup.comap_map_eq_self hk, Subgroup.comap_map_eq_self hM.2]
  · intro N _ C H hC hHC
    obtain ⟨a, haH, haC⟩ : ∃ a, a ∈ H ∧ a ∉ C := by
      by_contra hn
      exact hHC (fun a ha => by
        by_contra hc
        exact hn ⟨a, ha, hc⟩)
    let f : C ⧸ (H.comap C.subtype) → N ⧸ H :=
      Quotient.map' Subtype.val (fun x y h => by
        apply QuotientGroup.leftRel_apply.mpr
        have hxy := QuotientGroup.leftRel_apply.mp h
        change (x : N)⁻¹ * (y : N) ∈ H at hxy
        exact hxy)
    have hf : Function.Bijective f := by
      constructor
      · intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro u v huv
        apply QuotientGroup.eq.mpr
        change (u : N)⁻¹ * (v : N) ∈ H
        exact (QuotientGroup.eq (s := H)).mp (show
          (QuotientGroup.mk (u : N) : N ⧸ H) = QuotientGroup.mk (v : N) from huv)
      · intro x
        refine Quotient.inductionOn x ?_
        intro g
        by_cases hg : g ∈ C
        · exact ⟨QuotientGroup.mk ⟨g, hg⟩, rfl⟩
        · have hga : g * a ∈ C :=
            (C.mul_mem_iff_of_index_two hC).mpr ⟨fun h => (hg h).elim, fun h => (haC h).elim⟩
          exact ⟨QuotientGroup.mk ⟨g * a, hga⟩, QuotientGroup.mk_mul_of_mem g haH⟩
    exact Nat.card_congr (Equiv.ofBijective f hf).symm
  · refine ⟨Multiplicative ℤ, inferInstance, fun m => Multiplicative (ZMod m),
      fun _ => inferInstance, fun m => (Int.castRingHom (ZMod m)).toAddMonoidHom.toMultiplicative,
      fun m d h => (ZMod.castHom h (ZMod d)).toAddMonoidHom.toMultiplicative, ⊥, ?_, ?_⟩
    · constructor
      · intro m hm
        exact ZMod.intCast_surjective
      · intro m d hd hm h g
        exact map_intCast (ZMod.castHom h (ZMod d)) (Multiplicative.toAdd g)
    · intro B
      refine ⟨B + 1, Nat.succ_pos B, ?_⟩
      rw [Subgroup.map_bot, Subgroup.index_bot]
      change B < Nat.card (ZMod (B + 1))
      rw [Nat.card_eq_fintype_card, ZMod.card]
      exact Nat.lt_succ_self B
