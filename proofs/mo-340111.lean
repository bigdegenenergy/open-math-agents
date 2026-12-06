import OMAStatements.S_mo_340111

open OMA.S_mo_340111

namespace OMA.P_mo_340111

open CategoryTheory

lemma notSheaf :
    ¬ Presieve.IsSheaf (⊤ : GrothendieckTopology (Discrete Bool)) (yoneda.obj ⟨false⟩) := by
  intro h
  have hS := h (⊥ : Sieve (⟨true⟩ : Discrete Bool)) trivial
  obtain ⟨t, -, -⟩ := hS (fun _ _ hf => False.elim hf) (fun _ _ _ _ _ _ _ hf _ => False.elim hf)
  exact Bool.noConfusion t.down.down

lemma notStack :
    ¬ (fibresOfOver (C := Discrete Bool) ⟨false⟩).IsStack ⊤ := by
  intro h
  have hS := Pseudofunctor.IsStack.essSurj_of_sieve (fibresOfOver (C := Discrete Bool) ⟨false⟩)
    (J := ⊤) (⊥ : Sieve (⟨true⟩ : Discrete Bool)) trivial
  let D : (fibresOfOver (C := Discrete Bool) ⟨false⟩).DescentData
      (fun (f : (⊥ : Sieve (⟨true⟩ : Discrete Bool)).arrows.category) ↦ f.obj.hom) :=
    { obj := fun i => False.elim i.property
      hom := fun _ _ i => False.elim i.property
      pullHom_hom := by intro _ _ _ _ _ _ i; exact False.elim i.property
      hom_self := fun _ _ i => False.elim i.property
      hom_comp := fun _ _ i => False.elim i.property }
  obtain ⟨M, -⟩ := hS.mem_essImage D
  exact Bool.noConfusion M.as.down.down

end OMA.P_mo_340111

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340111.main) := by
  rintro (h | h)
  · exact OMA.P_mo_340111.notSheaf (h _ _ _)
  · exact OMA.P_mo_340111.notStack (h _ _ _)
