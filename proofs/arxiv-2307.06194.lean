import OMAStatements.S_arxiv_2307_06194

open OMA.S_arxiv_2307_06194
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06194.main := by
  intro C _ _ G H F V hVF hex f fTwist hF hV hfTwist
  subst fTwist
  have hfF : f ≫ F = 0 := by simpa using hF
  have hVf : V ≫ f = 0 := by simpa using hV
  let v := kernel.lift F V hVF
  haveI : Epi v := hex.epi_kernelLift
  have hιf : kernel.ι F ≫ f = 0 := by
    apply (cancel_epi v).mp
    simpa [v, ← Category.assoc] using hVf
  let k := kernel.lift F f hfF
  have hk : k ≫ kernel.ι F = f := kernel.lift_ι _ _ _
  have hιk : kernel.ι F ≫ k = 0 := by
    apply (cancel_mono (kernel.ι F)).mp
    simpa [Category.assoc, hk] using hιf
  refine ⟨⟨cokernel.desc (kernel.ι F) k hιk, ?_⟩, ?_⟩
  · rw [← Category.assoc, cokernel.π_desc, hk]
  · calc
      f ≫ f = (k ≫ kernel.ι F) ≫ f := congrArg (fun a => a ≫ f) hk.symm
      _ = 0 := by simp [Category.assoc, hιf]
