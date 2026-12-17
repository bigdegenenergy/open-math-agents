import OMAStatements.S_mo_335178

open OMA.S_mo_335178

theorem OMA.solution : type_of% @OMA.S_mo_335178.main := by
  intro ι f c
  apply convex_iInter
  intro i
  exact (convex_Iic (𝕜 := ℝ) (c i)).linear_preimage (f i)
