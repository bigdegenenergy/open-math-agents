import OMAStatements.S_mo_115799

open OMA.S_mo_115799

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_115799

theorem term_iff {C : Type*} [Category C] (A : C) :
    terminalTest A ↔ Nonempty (IsTerminal A) := by
  constructor
  · intro h
    refine ⟨IsTerminal.ofUniqueHom (fun X => (h X).choose) (fun X m => ?_)⟩
    exact (h X).unique trivial (h X).choose_spec.1
  · rintro ⟨t⟩ X
    exact ⟨t.from X, trivial, fun y _ => t.hom_ext _ _⟩

theorem lim_iff {C : Type*} [Category C] {X A B : C} (f : X ⟶ A) (g : X ⟶ B) :
    (∀ (Z : C) (a : Z ⟶ A) (b : Z ⟶ B), ∃! m : Z ⟶ X, m ≫ f = a ∧ m ≫ g = b) ↔
      Nonempty (IsLimit (BinaryFan.mk f g)) := by
  constructor
  · intro h
    refine ⟨BinaryFan.IsLimit.mk _ (fun {T} a b => (h T a b).choose)
      (fun {T} a b => (h T a b).choose_spec.1.1) (fun {T} a b => (h T a b).choose_spec.1.2)
      (fun {T} a b m h1 h2 => (h T a b).unique ⟨h1, h2⟩ (h T a b).choose_spec.1)⟩
  · rintro ⟨l⟩ Z a b
    obtain ⟨m, hm1, hm2⟩ := BinaryFan.IsLimit.lift' l a b
    refine ⟨m, ⟨hm1, hm2⟩, fun y hy => ?_⟩
    apply BinaryFan.IsLimit.hom_ext l
    · exact hy.1.trans hm1.symm
    · exact hy.2.trans hm2.symm

theorem valid_iff {C : Type*} [Category C] {X : C} (c : ProductCandidate X) :
    validCandidate c ↔ (¬ Nonempty (IsTerminal c.1) ∧ ¬ Nonempty (IsTerminal c.2.1) ∧
        Nonempty (IsLimit (BinaryFan.mk c.2.2.1 c.2.2.2))) := by
  unfold validCandidate
  rw [term_iff, term_iff, lim_iff]

end OMA.P_mo_115799

theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C _ _ _ _ X candidates hall good
  have key : ∀ c, validCandidate c ↔ good c := fun c => OMA.P_mo_115799.valid_iff c
  refine ⟨fun c hc => ?_, ?_⟩
  · unfold factorSearch at hc
    have := List.find?_some hc
    exact (key c).1 (of_decide_eq_true this)
  · unfold factorSearch
    rw [List.find?_eq_none]
    constructor
    · rintro h ⟨c, hc⟩
      exact h c (hall c) (decide_eq_true ((key c).2 hc))
    · intro h c _ hc
      exact h ⟨c, (key c).1 (of_decide_eq_true hc)⟩
