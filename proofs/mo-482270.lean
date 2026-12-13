import OMAStatements.S_mo_482270

open OMA.S_mo_482270

namespace OMA.P_mo_482270

theorem exists_value {X Y : Type} {x0 : X}
    (f : ActiveMap X (Option Y) x0 none) (x : {x : X // x ≠ x0}) :
    ∃ y, f.toFun x.1 = some y := by
  cases h : f.toFun x.1 with
  | none => exact (x.2 (f.active x.1 h)).elim
  | some y => exact ⟨y, rfl⟩

noncomputable def extract {X Y : Type} {x0 : X}
    (f : ActiveMap X (Option Y) x0 none) (x : {x : X // x ≠ x0}) : Y :=
  Classical.choose (exists_value f x)

theorem extract_spec {X Y : Type} {x0 : X}
    (f : ActiveMap X (Option Y) x0 none) (x : {x : X // x ≠ x0}) :
    f.toFun x.1 = some (extract f x) :=
  Classical.choose_spec (exists_value f x)

noncomputable def extend {X Y : Type} {x0 : X}
    (g : {x : X // x ≠ x0} → Y) : ActiveMap X (Option Y) x0 none := by
  classical
  exact
    { toFun := fun x => if h : x = x0 then none else some (g ⟨x, h⟩)
      map_pt := by simp
      active := by
        intro x hx
        by_contra h
        simp [h] at hx }

theorem extend_spec {X Y : Type} {x0 : X}
    (g : {x : X // x ≠ x0} → Y) (x : {x : X // x ≠ x0}) :
    (extend g).toFun x.1 = some (g x) := by
  simp [extend, x.2]

theorem active_ext {X Y : Type} {x0 : X} {y0 : Y}
    (f g : ActiveMap X Y x0 y0) (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk ff fp fa =>
    cases g with
    | mk gg gp ga =>
      change ff = gg at h
      subst gg
      rfl

noncomputable def equiv (X Y : Type) (x0 : X) :
    ActiveMap X (Option Y) x0 none ≃ ({x : X // x ≠ x0} → Y) where
  toFun := extract
  invFun := extend
  left_inv := by
    intro f
    apply active_ext
    funext x
    by_cases h : x = x0
    · subst x
      exact (extend (extract f)).map_pt.trans f.map_pt.symm
    · exact (extend_spec (extract f) ⟨x, h⟩).trans (extract_spec f ⟨x, h⟩).symm
  right_inv := by
    intro g
    funext x
    exact Option.some.inj ((extract_spec (extend g) x).symm.trans (extend_spec g x))

end OMA.P_mo_482270

open OMA.P_mo_482270

theorem OMA.solution : type_of% @OMA.S_mo_482270.main := by
  refine ⟨equiv, fun X Y x0 f x => extract_spec f x, ?_, ?_⟩
  · intro X Y Z x0 g f
    funext x
    apply Option.some.inj
    calc
      some (extract (compActive (optionMapActive g) f) x) =
          Option.map g (f.toFun x.1) :=
        (extract_spec (compActive (optionMapActive g) f) x).symm
      _ = some (g (extract f x)) := by rw [extract_spec f x]; rfl
  · intro X₁ X₂ Y x₁ x₂ h f
    funext x
    apply Option.some.inj
    exact (extract_spec (compActive f h) x).symm.trans
      (extract_spec f (restrictActive h x))
