import OMAStatements.S_mo_230165

open OMA.S_mo_230165
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_230165.main := by
  intro E H M A J L _ _ _ _ _ I _ leaves f U hopen hcover
  constructor
  · rintro ⟨F, hF, hagree⟩
    have heq : (fun x => f (leaves.symm x).1 (leaves.symm x).2) = F := by
      funext x
      simpa only [Sigma.eta, Equiv.apply_symm_apply] using
        (hagree (leaves.symm x).1 (leaves.symm x).2).symm
    rw [heq]
    intro j
    exact hF.contMDiffOn
  · intro h
    refine ⟨fun x => f (leaves.symm x).1 (leaves.symm x).2, ?_, ?_⟩
    · intro x
      obtain ⟨j, hx⟩ := hcover x
      exact (h j).contMDiffAt ((hopen j).mem_nhds hx)
    · intro a y
      exact congrArg (fun p : Sigma L => f p.1 p.2)
        (leaves.symm_apply_apply (⟨a, y⟩ : Sigma L))
