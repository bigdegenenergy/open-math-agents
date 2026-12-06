import OMAStatements.S_mo_378498

open OMA.S_mo_378498
open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_378498.main := by
  classical
  intro k _ _ X _ f D _ _ _
  dsimp only
  letI : Module k Γ(D.bundle.sheaf, ⊤) := Module.compHom _ (constants f)
  intro hB hS hdim
  obtain ⟨s, t, p, hs, ht, hp, hspan, hrest⟩ := hS
  obtain ⟨r, hr, hur⟩ := hB p
  let v : Fin 3 → Γ(D.bundle.sheaf, ⊤) := ![s, t, r]
  refine ⟨Submodule.span k (Set.range v), ?_, ?_⟩
  · apply lt_top_iff_ne_top.mpr
    intro heq
    have hle := finrank_le_of_span_eq_top heq
    simp at hle
    omega
  · have hsW : s ∈ Submodule.span k (Set.range v) :=
      Submodule.subset_span ⟨0, rfl⟩
    have htW : t ∈ Submodule.span k (Set.range v) :=
      Submodule.subset_span ⟨1, rfl⟩
    have hrW : r ∈ Submodule.span k (Set.range v) :=
      Submodule.subset_span ⟨2, rfl⟩
    intro x
    by_cases hx : x = p
    · subst x
      exact ⟨r, hrW, hur⟩
    · rcases hrest x hx with hu | hu
      · exact ⟨s, hsW, hu⟩
      · exact ⟨t, htW, hu⟩
