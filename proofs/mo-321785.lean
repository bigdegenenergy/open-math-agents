import OMAStatements.S_mo_321785

open OMA.S_mo_321785
open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_321785.main := by
  constructor
  · intro R _
    exact ⟨inferInstance, fun _ _ _ => inferInstance⟩
  · let M := ModuleCat.of ℤ ℤ
    let f : M ⟶ M := (2 : ℤ) • 𝟙 M
    refine ⟨M, f, ?_⟩
    intro h
    let F := forget (ModuleCat.{0} ℤ)
    let p := cokernel.π f
    have hp : p 2 = 0 := by
      have hw := congrArg (fun g : M ⟶ cokernel f => g (1 : ℤ)) (cokernel.condition f)
      change p (2 * (1 : ℤ)) = 0 at hw
      simpa using hw
    have heq : p 3 = p 1 := by
      have hw := p.hom.map_add (1 : ℤ) (2 : ℤ)
      change p 3 = p 1 + p 2 at hw
      simpa only [hp, add_zero] using hw
    let test : ℤ → Bool := fun x => decide (x = 1)
    let s : Cocone (parallelPair f 0 ⋙ F) :=
      { pt := Bool
        ι :=
          { app := fun j => WalkingParallelPair.casesOn j
              (TypeCat.ofHom fun _ : ℤ => false) (TypeCat.ofHom test)
            naturality := by
              intro i j a
              cases a with
              | id => cases i <;> rfl
              | left =>
                change TypeCat.ofHom (fun x : ℤ => decide (2 * x = 1)) =
                  TypeCat.ofHom (fun _ : ℤ => false)
                apply TypeCat.homEquiv.injective
                funext x
                change decide (2 * (x : ℤ) = 1) = false
                exact decide_eq_false (by omega)
              | right => rfl } }
    let hc := isColimitOfPreserves F (cokernelIsCokernel f)
    have hf := hc.fac s WalkingParallelPair.one
    let d := hc.desc s
    have h3 : d (p 3) = test 3 :=
      congrArg (fun g : ℤ ⟶ Bool => g 3) hf
    have h1 : d (p 1) = test 1 :=
      congrArg (fun g : ℤ ⟶ Bool => g 1) hf
    have : test 3 = test 1 := h3.symm.trans ((congrArg (fun x => d x) heq).trans h1)
    change false = true at this
    contradiction
