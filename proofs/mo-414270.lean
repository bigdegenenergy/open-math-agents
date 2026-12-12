import OMAStatements.S_mo_414270

open OMA.S_mo_414270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414270.main) := by
  intro h
  let D : AdePlumbingData Empty Unit Unit Empty :=
    { curve := Empty.elim
      zeroSection := Empty.elim
      actV := fun _ x => x
      actN := fun _ x => x
      actV_one := fun _ => rfl
      actV_mul := fun _ _ _ => rfl
      actN_one := fun _ => rfl
      actN_mul := fun _ _ _ => rfl
      sigma_invariant := fun _ _ hx => hx
      zero_invariant := fun _ _ hx => hx
      isADE := True
      isMinimalResolution := True
      isPlumbing := True }
  rcases h D trivial trivial trivial with ⟨⟨f, _⟩, _⟩
  exact (f.symm ()).elim
