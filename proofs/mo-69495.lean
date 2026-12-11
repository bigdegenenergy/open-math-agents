import OMAStatements.S_mo_69495

open OMA.S_mo_69495
open Matrix MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_69495.main := by
  intro p k hp hk Ω m μ hμ B d hd
  constructor
  · intro ω
    have hGram : (B ω * (B ω)ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose (B ω)
    exact PosDef.posSemidef_add hGram (PosDef.diagonal (hd ω))
  · intro i X Y S hX hY hind
    have hS : S = X + Y := by
      funext ω
      change factorDraw (B ω) (d ω) i i = (B ω * (B ω)ᵀ) i i + d ω i
      simp [factorDraw]
    rw [hS]
    exact ⟨integral_add' (hX.integrable (by norm_num)) (hY.integrable (by norm_num)),
      hind.variance_add hX hY⟩
