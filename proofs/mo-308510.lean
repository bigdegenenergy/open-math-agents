import OMAStatements.S_mo_308510

open OMA.S_mo_308510
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_308510.main := by
  intro C _ _ X Y
  classical
  constructor
  intro f g
  by_contra hfg
  let I := Σ Z : C, X ⟶ Z
  let F : I → C := fun _ => Y
  let family (s : Set I) (i : I) : X ⟶ F i := if i ∈ s then f else g
  let encode (s : Set I) : I := ⟨piObj F, Pi.lift (family s)⟩
  apply Function.cantor_injective encode
  intro s t h
  have hl : Pi.lift (family s) = Pi.lift (family t) := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  ext i
  have hi := congrArg (fun k => k ≫ Pi.π F i) hl
  simp only [Pi.lift_π] at hi
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [family, Ne.symm hfg]
