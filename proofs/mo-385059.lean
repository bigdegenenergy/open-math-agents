import OMAStatements.S_mo_385059

-- Credit: @bigdegenenergy

open CategoryTheory OMA.S_mo_385059

private theorem cohomologyInjectiveOfRetraction
    (k G : Type) [CommRing k] [Group G] (A B : Rep k G)
    (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A) (n : ℕ) :
    Function.Injective ((groupCohomology.functor k G n).map i).hom := by
  let F := groupCohomology.functor k G n
  have hc : F.map i ≫ F.map r = 𝟙 (F.obj A) := by
    rw [← F.map_comp, h, F.map_id]
  have hl : Function.LeftInverse (F.map r).hom (F.map i).hom := by
    intro x
    change (F.map i ≫ F.map r).hom x = x
    rw [hc]
    rfl
  exact hl.injective

theorem OMA.solution : type_of% @OMA.S_mo_385059.main := by
  constructor
  · exact cohomologyInjectiveOfRetraction
  · intro k G C _ _ _ A x₀ hx n
    let r : funRep (C := C) A ⟶ A := Rep.ofHom
      ({ toFun := fun (f : C → A.V) => f x₀
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl
         isIntertwining' := fun g => by
           ext f
           first
           | change A.ρ g (f (g⁻¹ • x₀)) = A.ρ g (f x₀)
             rw [hx]
           | change A.ρ g (f x₀) = A.ρ g (f (g⁻¹ • x₀))
             rw [hx] } : Representation.IntertwiningMap (funRep (C := C) A).ρ A.ρ)
    have h : constHom (C := C) A ≫ r = 𝟙 A := by
      ext a <;> rfl
    exact cohomologyInjectiveOfRetraction k G A _ _ r h n
