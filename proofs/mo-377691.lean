import OMAStatements.S_mo_377691

open OMA.S_mo_377691

theorem OMA.solution : type_of% @OMA.S_mo_377691.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doldInvolution
    refine (continuous_pi fun i => ?_).prodMk ?_
    · exact continuous_star.comp ((continuous_apply i).comp continuous_fst)
    · exact ((continuous_subtype_val.comp continuous_snd).neg).subtype_mk _
  · intro p
    apply Prod.ext
    · funext i
      exact star_star (p.1 i)
    · apply Subtype.ext
      exact neg_neg p.2.val
  · intro p h
    have hneg : -p.2.val = p.2.val := congrArg (fun q : (Fin 3 → ℂ) × S1 => q.2.val) h
    have hzero := CharZero.neg_eq_self_iff.mp hneg
    have hnorm := p.2.property
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · intro c z x
    funext i
    exact star_smul c (z i)
