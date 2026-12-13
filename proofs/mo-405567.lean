import OMAStatements.S_mo_405567

open OMA.S_mo_405567

theorem OMA.solution : type_of% @OMA.S_mo_405567.main := by
  have diagonal (α : Type) (f : α → Set α) :
      {a : α | a ∉ f a} ∉ Set.range f := by
    rintro ⟨a, ha⟩
    have h : (a ∈ f a) = (a ∉ f a) :=
      congrArg (fun s : Set α => a ∈ s) ha
    have hn : a ∉ f a := fun hm => (Eq.mp h hm) hm
    exact hn (Eq.mpr h hn)
  have nonsurj (α : Type) (f : α → Set α) : ¬ Function.Surjective f :=
    fun hf => diagonal α f (hf {a : α | a ∉ f a})
  refine ⟨diagonal, nonsurj, fun α => ⟨fun j => nonsurj α j j.surjective⟩, ?_⟩
  intro α β j
  have hl : (j.symm : β → α) ∘ (j : α → β) = id :=
    funext j.symm_apply_apply
  have hr : (j : α → β) ∘ (j.symm : β → α) = id :=
    funext j.apply_symm_apply
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro s
    simp only [Set.image_image, j.symm_apply_apply, Set.image_id']
  · intro t
    simp only [Set.image_image, j.apply_symm_apply, Set.image_id']
  · intro x
    rw [Sym2.map_map, hl, Sym2.map_id]
    rfl
  · intro y
    rw [Sym2.map_map, hr, Sym2.map_id]
    rfl
