import OMAStatements.S_mo_349659
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_349659

theorem OMA.solution : type_of% @OMA.S_mo_349659.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⊥, by simp⟩, ?_, ?_⟩
    · intro H K hKH hH
      have h : H = ⊥ := by simpa using hH
      subst H
      simpa using le_antisymm hKH bot_le
    · intro g H hH
      have h : H = ⊥ := by simpa using hH
      subst H
      simp [Subgroup.map_bot]
  · refine ⟨⟨⊥, ?_⟩, ?_, ?_⟩
    · change Finite (⊥ : Subgroup G)
      letI : Subsingleton (⊥ : Subgroup G) :=
        ⟨fun x y => Subtype.ext ((Subgroup.mem_bot.mp x.property).trans
          (Subgroup.mem_bot.mp y.property).symm)⟩
      infer_instance
    · intro H K hKH hH
      letI : Finite H := hH
      exact Finite.of_injective (Subgroup.inclusion hKH) (Subgroup.inclusion_injective hKH)
    · intro g H hH
      letI : Finite H := hH
      change Finite (H.map (conjHom g))
      refine Finite.of_surjective
        (fun x : H => (⟨conjHom g x, Subgroup.mem_map_of_mem _ x.property⟩ :
          H.map (conjHom g))) ?_
      intro y
      obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · intro C hC
    refine ⟨⟨⊥, Set.mem_sInter.mpr ?_⟩, ?_, ?_⟩
    · intro F hF
      obtain ⟨⟨H, hH⟩, hSub, _⟩ := hC F hF
      exact hSub H ⊥ bot_le hH
    · intro H K hKH hH
      apply Set.mem_sInter.mpr
      intro F hF
      exact (hC F hF).2.1 H K hKH (Set.mem_sInter.mp hH F hF)
    · intro g H hH
      apply Set.mem_sInter.mpr
      intro F hF
      exact (hC F hF).2.2 g H (Set.mem_sInter.mp hH F hF)
