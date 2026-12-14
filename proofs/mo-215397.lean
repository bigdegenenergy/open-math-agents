import OMAStatements.S_mo_215397
import Mathlib.Data.Set.Insert

open OMA.S_mo_215397

theorem OMA.solution : type_of% @OMA.S_mo_215397.main := by
  intro Model Sent Sat firstOrder base extension gc hSub
  dsimp only
  constructor
  · intro hConservative hIndependent hExists
    obtain ⟨φ, hFirst, hEquiv⟩ := hExists
    obtain ⟨M, hExtension, hNoChoice⟩ := hIndependent
    have hEntails : ∀ N : Model, (∀ θ ∈ insert gc base, Sat N θ) → Sat N φ := by
      intro N hN
      have hBase : ∀ θ ∈ base, Sat N θ :=
        fun θ hθ => hN θ (Set.mem_insert_of_mem gc hθ)
      exact (hEquiv N hBase).mpr (hN gc (Set.mem_insert gc base))
    exact hNoChoice
      ((hEquiv M (fun θ hθ => hExtension θ (hSub hθ))).mp
        (hConservative φ hFirst hEntails M hExtension))
  · constructor
    · intro hConservative hIndependent hExists
      obtain ⟨Φ, hFirst, hModels⟩ := hExists
      obtain ⟨M, hExtension, hNoChoice⟩ := hIndependent
      have hUnion : M ∈ ({N | ∀ θ ∈ base ∪ Φ, Sat N θ} : Set Model) := by
        intro θ hθ
        rcases hθ with hBase | hΦ
        · exact hExtension θ (hSub hBase)
        · apply hConservative θ (hFirst hΦ) _ M hExtension
          intro N hN
          have hNUnion : N ∈ ({K | ∀ ψ ∈ base ∪ Φ, Sat K ψ} : Set Model) := by
            rw [hModels]
            exact hN
          exact hNUnion θ (Set.mem_union_right base hΦ)
      rw [hModels] at hUnion
      exact hNoChoice (hUnion gc (Set.mem_insert gc base))
    · intro hExists hIndependent hConservative
      obtain ⟨φ, hFirst, hEquiv⟩ := hExists
      obtain ⟨M, hExtension, hNoChoice⟩ := hIndependent
      have hEntails : ∀ N : Model, (∀ θ ∈ insert gc base, Sat N θ) → Sat N φ := by
        intro N hN
        have hBase : ∀ θ ∈ base, Sat N θ :=
          fun θ hθ => hN θ (Set.mem_insert_of_mem gc hθ)
        exact (hEquiv N hBase).mpr (hN gc (Set.mem_insert gc base))
      exact hNoChoice
        ((hEquiv M (fun θ hθ => hExtension θ (hSub hθ))).mp
          (hConservative φ hFirst hEntails M hExtension))
