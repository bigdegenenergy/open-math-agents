import OMAStatements.S_arxiv_2204_02069

open OMA.S_arxiv_2204_02069
open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_02069.main := by
  intro G S X _ _ φ _ a hcyclic
  have hdiag (ν : G) : Commute (inl ν : G ⋊[φ] S) a ↔ φ a.right ν = ν := by
    constructor
    · intro h
      have hleft : a.left * ν = a.left * φ a.right ν := by
        simpa [mul_comm ν a.left] using congrArg SemidirectProduct.left h.eq
      exact (mul_left_cancel hleft).symm
    · intro h
      apply SemidirectProduct.ext
      · simp [h, mul_comm ν a.left]
      · simp
  have hfactor (b : G ⋊[φ] S) : Commute b a ↔
      ∃ (ν : G) (m : ℤ), φ a.right ν = ν ∧ b = inl ν * a ^ m := by
    constructor
    · intro hb
      have hr : Commute b.right a.right := by
        change b.right * a.right = a.right * b.right
        simpa only [mul_right] using congrArg SemidirectProduct.right hb.eq
      obtain ⟨m, hm⟩ := hcyclic b.right hr
      let c := b * a ^ (-m)
      have hc : Commute c a := hb.mul_left ((Commute.refl a).zpow_left (-m))
      have hcr : c.right = 1 := by
        change rightHom (b * a ^ (-m)) = 1
        rw [map_mul, map_zpow, rightHom_eq_right, hm, zpow_neg, mul_inv_cancel]
      have hcl : (inl c.left : G ⋊[φ] S) = c := by
        apply SemidirectProduct.ext
        · exact left_inl _
        · simp [hcr]
      refine ⟨c.left, m, (hdiag _).mp (hcl.symm ▸ hc), ?_⟩
      rw [hcl]
      simp [c, zpow_neg, mul_assoc]
    · rintro ⟨ν, m, hν, rfl⟩
      exact ((hdiag ν).mpr hν).mul_left ((Commute.refl a).zpow_left m)
  refine ⟨hfactor, ?_⟩
  intro x y hx
  constructor
  · rintro ⟨b, hb, hxy⟩
    obtain ⟨ν, m, hν, rfl⟩ := (hfactor b).mp hb
    have ha : a ∈ MulAction.stabilizer (G ⋊[φ] S) x :=
      MulAction.mem_stabilizer_iff.mpr hx
    have hp : a ^ m • x = x :=
      MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer (G ⋊[φ] S) x).zpow_mem ha m)
    exact ⟨ν, hν, by simpa only [mul_smul, hp] using hxy⟩
  · rintro ⟨ν, hν, hxy⟩
    exact ⟨inl ν, (hdiag ν).mpr hν, hxy⟩
