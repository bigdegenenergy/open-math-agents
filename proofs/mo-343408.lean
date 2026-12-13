import OMAStatements.S_mo_343408

open OMA.S_mo_343408
open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_343408.main := by
  intro C D _ _ _ S
  let legs (s : Cocone ((Functor.const C).obj S)) : ConnectedComponents C → (S ⟶ s.pt) :=
    Quotient.lift (fun j => s.ι.app j) (by
      intro a b h
      have same {x y : C} (f : x ⟶ y) : s.ι.app x = s.ι.app y := by
        simpa using (s.ι.naturality f).symm
      change Zigzag a b at h
      induction h with
      | refl => rfl
      | tail _ h ih =>
        exact ih.trans (h.elim (fun ⟨f⟩ => same f) (fun ⟨f⟩ => (same f).symm)))
  constructor
  · refine ⟨{ desc := fun s => Sigma.desc (legs s), fac := ?_, uniq := ?_ }⟩
    · intro s j
      change Sigma.ι (fun _ : ConnectedComponents C => S) (ConnectedComponents.mk j) ≫
        Sigma.desc (legs s) = s.ι.app j
      exact Sigma.ι_desc (legs s) (ConnectedComponents.mk j)
    · intro s m hm
      apply Sigma.hom_ext
      intro c
      refine Quotient.inductionOn c ?_
      intro j
      exact (hm j).trans (Sigma.ι_desc (legs s) (ConnectedComponents.mk j)).symm
  · intro hc
    letI : IsConnected C := hc
    obtain ⟨j⟩ := hc.is_nonempty
    let f : ConnectedComponents C → D := fun _ => S
    refine ⟨{ hom := Sigma.desc (fun _ => 𝟙 S)
              inv := Sigma.ι f (ConnectedComponents.mk j)
              hom_inv_id := ?_
              inv_hom_id := Sigma.ι_desc (fun _ => 𝟙 S) (ConnectedComponents.mk j) }⟩
    apply Sigma.hom_ext
    intro c
    refine Quotient.inductionOn c ?_
    intro k
    change Sigma.ι f (ConnectedComponents.mk k) ≫
      Sigma.desc (fun _ => 𝟙 S) ≫ Sigma.ι f (ConnectedComponents.mk j) =
        Sigma.ι f (ConnectedComponents.mk k) ≫ 𝟙 (∐ f)
    have e : ConnectedComponents.mk k = ConnectedComponents.mk j :=
      Quotient.sound' (isPreconnected_zigzag k j)
    rw [← Category.assoc, Sigma.ι_desc, Category.id_comp, Category.comp_id, e]
