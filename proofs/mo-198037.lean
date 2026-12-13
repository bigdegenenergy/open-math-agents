import OMAStatements.S_mo_198037

open OMA.S_mo_198037
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_198037.main := by
  have noObject (s : Fork f0 f1) (x : s.pt) : False := by
    have h := congrArg (fun k : s.pt ⟶ TwoCat => k.toFunctor.obj x) s.condition
    change IndiscreteBool.f = IndiscreteBool.t at h
    cases h
  refine ⟨Fork.IsLimit.mk' _ ?_⟩
  intro s
  let lift : s.pt ⟶ EmptyCat :=
    { toFunctor :=
        { obj := fun x => (noObject s x).elim
          map := fun {x _} _ => (noObject s x).elim
          map_id := fun x => (noObject s x).elim
          map_comp := fun {x _ _} _ _ => (noObject s x).elim } }
  refine ⟨lift, ?_, ?_⟩
  · apply Cat.ext
    apply Functor.ext
    · intro x
      exact (noObject s x).elim
    · intro x
      exact (noObject s x).elim
  · intro m _
    apply Cat.ext
    apply Functor.ext
    · intro x
      exact (noObject s x).elim
    · intro x
      exact (noObject s x).elim
