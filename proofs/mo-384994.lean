import OMAStatements.S_mo_384994

open OMA.S_mo_384994

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_384994.main := by
  intro X S f Z hZ
  have hcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  constructor
  · rintro ⟨W, hW, hWe⟩
    have hx := hZ.1.isGenericPoint_genericPoint hcl
    refine ⟨hZ.1.genericPoint, W, hx, hW, ?_⟩
    have h2 := hx.image f.continuous
    rw [hWe] at h2
    exact h2
  · rintro ⟨x, W, hx, hW, hfx⟩
    refine ⟨W, hW, ?_⟩
    have h2 := hx.image f.continuous
    exact h2.def.symm.trans hfx.def
