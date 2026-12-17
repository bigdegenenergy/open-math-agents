import OMAReductions.R_mo_259231_R1

/- Credit: @bigdegenenergy for the order-two case. -/

open OMA.S_mo_259231 (regularInvariants)

private lemma regular_le_symmetric_of_card_two (G : Type) [Group G] [Fintype G]
    (hG : Fintype.card G = 2) : regularInvariants G ≤ MvPolynomial.symmetricSubalgebra G ℚ := by
  classical
  have hmul : Function.Surjective (Equiv.mulLeft : G → Equiv.Perm G) := by
    apply ((Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩).2
    · intro a b hab
      simpa using DFunLike.congr_fun hab (1 : G)
    · rw [Fintype.card_perm, hG]
      decide
  intro p hp
  apply (MvPolynomial.mem_symmetricSubalgebra p).2
  intro σ
  obtain ⟨b, rfl⟩ := hmul σ
  have hb := (Algebra.mem_iInf.mp hp) b
  exact (AlgHom.mem_equalizer _ _ _).1 hb

theorem OMA.solution : OMA.R_mo_259231_R1.H1 := by
  classical
  intro G _ _ hG
  let E := MvPolynomial.esymmAlgEquiv G ℚ hG
  let inc := Subalgebra.inclusion (regular_le_symmetric_of_card_two G hG)
  let a : Fin 2 → ℚ := fun j => if j = 0 then 0 else 1
  have he (f : regularInvariants G) (j : Fin 2)
      (hf : (f : MvPolynomial G ℚ) = MvPolynomial.esymm G ℚ (j.val + 1)) :
      E.symm (inc f) = MvPolynomial.X j := by
    apply E.injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    change (f : MvPolynomial G ℚ) = ((MvPolynomial.esymmAlgEquiv G ℚ hG)
      (MvPolynomial.X j)).val
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply,
      MvPolynomial.aeval_X, hf]
  refine ⟨(MvPolynomial.aeval a).comp (E.symm.toAlgHom.comp inc), ?_, ?_⟩
  · intro f hf
    change MvPolynomial.aeval a (E.symm (inc f)) = 0
    rw [he f 0 hf, MvPolynomial.aeval_X]
    simp [a]
  · intro f hf
    change MvPolynomial.aeval a (E.symm (inc f)) = 1
    rw [he f 1 hf, MvPolynomial.aeval_X]
    simp [a]
