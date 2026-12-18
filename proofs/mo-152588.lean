import OMAStatements.S_mo_152588

open OMA.S_mo_152588

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have hc : X0_11.c₄ = 496 := by
    norm_num [X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hd : X0_11.Δ = -161051 := by
    norm_num [X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hj : X0_11.c₄ ^ 3 / X0_11.Δ = -122023936 / 161051 := by
    rw [hc, hd]
    norm_num
  refine ⟨hc, hd, hj, ?_⟩
  rintro ⟨n, hn⟩
  rw [hj] at hn
  have hq : (-122023936 : ℚ) = (n : ℚ) * 161051 :=
    (div_eq_iff (by norm_num : (161051 : ℚ) ≠ 0)).mp hn
  have hz : (-122023936 : ℤ) = n * 161051 := by exact_mod_cast hq
  omega
