import OMAStatements.S_mo_477774

open OMA.S_mo_477774

namespace OMA.P_mo_477774

theorem eq_of_rel_iff {X Y : Type} {R S : ParBij X Y}
    (h : ∀ x y, R.rel x y ↔ S.rel x y) : R = S := by
  have heq : R.rel = S.rel := funext fun x => funext fun y => propext (h x y)
  cases R
  cases S
  cases heq
  rfl

theorem domain_rel {X Y : Type} (R : ParBij X Y) (x z : X) :
    (pbComp R (pbDagger R)).rel x z ↔ x = z ∧ ∃ y, R.rel x y := by
  change (∃ y, R.rel x y ∧ R.rel z y) ↔ x = z ∧ ∃ y, R.rel x y
  constructor
  · rintro ⟨y, hx, hz⟩
    exact ⟨R.injective x z y hx hz, y, hx⟩
  · rintro ⟨rfl, y, hy⟩
    exact ⟨y, hy, hy⟩

end OMA.P_mo_477774

open OMA.P_mo_477774

theorem OMA.solution : type_of% @OMA.S_mo_477774.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y R
    apply eq_of_rel_iff
    intro x y
    change (∃ z, x = z ∧ R.rel z y) ↔ R.rel x y
    constructor
    · rintro ⟨z, rfl, h⟩
      exact h
    · exact fun h => ⟨x, rfl, h⟩
  · intro X Y R
    apply eq_of_rel_iff
    intro x y
    change (∃ z, R.rel x z ∧ z = y) ↔ R.rel x y
    constructor
    · rintro ⟨z, h, rfl⟩
      exact h
    · exact fun h => ⟨y, h, rfl⟩
  · intro W X Y Z R S T
    apply eq_of_rel_iff
    intro w z
    change (∃ y, (∃ x, R.rel w x ∧ S.rel x y) ∧ T.rel y z) ↔
      (∃ x, R.rel w x ∧ ∃ y, S.rel x y ∧ T.rel y z)
    constructor
    · rintro ⟨y, ⟨x, hR, hS⟩, hT⟩
      exact ⟨x, hR, y, hS, hT⟩
    · rintro ⟨x, hR, y, hS, hT⟩
      exact ⟨y, ⟨x, hR, hS⟩, hT⟩
  · intro X Y R
    exact eq_of_rel_iff (fun _ _ => Iff.rfl)
  · intro X
    apply eq_of_rel_iff
    intro x y
    exact ⟨Eq.symm, Eq.symm⟩
  · intro X Y Z R S
    apply eq_of_rel_iff
    intro z x
    change (∃ y, R.rel x y ∧ S.rel y z) ↔ (∃ y, S.rel y z ∧ R.rel x y)
    constructor
    · rintro ⟨y, hR, hS⟩
      exact ⟨y, hS, hR⟩
    · rintro ⟨y, hS, hR⟩
      exact ⟨y, hR, hS⟩
  · intro X Y R
    apply eq_of_rel_iff
    intro x y
    change (∃ z, (pbComp R (pbDagger R)).rel x z ∧ R.rel z y) ↔ R.rel x y
    simp only [domain_rel]
    constructor
    · rintro ⟨z, ⟨rfl, _⟩, hy⟩
      exact hy
    · exact fun hy => ⟨x, ⟨rfl, y, hy⟩, hy⟩
  · intro X Y Z R S
    apply eq_of_rel_iff
    intro x z
    change (∃ u, (pbComp R (pbDagger R)).rel x u ∧ (pbComp S (pbDagger S)).rel u z) ↔
      (∃ u, (pbComp S (pbDagger S)).rel x u ∧ (pbComp R (pbDagger R)).rel u z)
    simp only [domain_rel]
    constructor
    · rintro ⟨u, ⟨rfl, hR⟩, hz, hS⟩
      exact ⟨x, ⟨rfl, hS⟩, hz, hR⟩
    · rintro ⟨u, ⟨rfl, hS⟩, hz, hR⟩
      exact ⟨x, ⟨rfl, hR⟩, hz, hS⟩
