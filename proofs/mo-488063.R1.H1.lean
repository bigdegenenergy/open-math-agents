import OMAReductions.R_mo_488063_R1

/- Credit @bigdegenenergy. -/

open CategoryTheory
open OMA.S_mo_488063 (diagramRelations)

theorem OMA.solution : OMA.R_mo_488063_R1.H1 := by
  intro I _ F t ht hfinite
  let g : (Σ i : I, F.obj i) → PresentedGroup (diagramRelations F) := PresentedGroup.of
  have mul_g (x y : F.obj t) : g ⟨t, x⟩ * g ⟨t, y⟩ = g ⟨t, x * y⟩ := by
    have h : FreeGroup.of ⟨t, x⟩ * FreeGroup.of ⟨t, y⟩ *
        (FreeGroup.of ⟨t, x * y⟩)⁻¹ ∈ diagramRelations F :=
      Or.inl ⟨t, x, y, rfl⟩
    simpa only [g, PresentedGroup.of, map_mul] using
      PresentedGroup.mk_eq_mk_of_mul_inv_mem h
  have one_g : g ⟨t, 1⟩ = 1 := by
    apply mul_left_cancel (a := g ⟨t, 1⟩)
    simpa only [mul_one] using mul_g 1 1
  let p : F.obj t →* PresentedGroup (diagramRelations F) :=
    { toFun := fun x => g ⟨t, x⟩
      map_one' := one_g
      map_mul' := fun x y => (mul_g x y).symm }
  have hg : ∀ j, PresentedGroup.of (rels := diagramRelations F) j ∈ p.range := by
    rintro ⟨i, x⟩
    obtain ⟨a⟩ := ht i
    refine ⟨F.map a x, ?_⟩
    have h : FreeGroup.of ⟨i, x⟩ * (FreeGroup.of ⟨t, F.map a x⟩)⁻¹ ∈
        diagramRelations F := Or.inr ⟨i, t, a, x, rfl⟩
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem h).symm
  exact Finite.of_surjective p (PresentedGroup.generated_by (diagramRelations F) p.range hg)
