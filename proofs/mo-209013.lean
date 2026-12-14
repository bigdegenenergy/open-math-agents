import OMAStatements.S_mo_209013

open OMA.S_mo_209013

theorem OMA.solution : type_of% @OMA.S_mo_209013.main := by
  intro k _ n d hd f hf hzero p
  have hv : coneVertex k n ≠ 0 := by
    intro h
    have hlast := congrFun h (Fin.last n)
    simpa [coneVertex] using hlast
  have hpoint : p = coneVertexPt k n ↔ ∃ a : k, a • coneVertex k n = p.rep := by
    calc
      p = coneVertexPt k n ↔
          Projectivization.mk k p.rep p.rep_nonzero =
            Projectivization.mk k (coneVertex k n) hv := by
              rw [Projectivization.mk_rep]
              rfl
      _ ↔ _ := Projectivization.mk_eq_mk_iff' k _ _ _ _
  constructor
  · intro h
    have hz := hzero _ h
    apply hpoint.mpr
    refine ⟨p.rep (Fin.last n), ?_⟩
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have hj : p.rep j.castSucc = 0 := congrFun hz j
      simp [coneVertex, Fin.castSucc_ne_last, hj]
    · simp [coneVertex]
  · intro h
    obtain ⟨a, ha⟩ := hpoint.mp h
    have hz : p.rep ∘ Fin.castSucc = 0 := by
      funext j
      have hj := congrFun ha j.castSucc
      simpa [Function.comp_def, coneVertex, Fin.castSucc_ne_last] using hj.symm
    rw [hz, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact hf.coeff_eq_zero (by simpa using (Nat.ne_of_lt hd : 0 ≠ d))
