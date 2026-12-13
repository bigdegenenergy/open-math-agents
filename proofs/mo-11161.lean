import OMAStatements.S_mo_11161

open OMA.S_mo_11161

private theorem monomial_identity {l n : ℕ} :
    monomialMat (fun _ : Fin n => (1 : rootsOfUnity l ℂ)) (Equiv.refl _) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, monomialMat, h, eq_comm]

private theorem monomial_product {l n : ℕ} (d e : Fin n → rootsOfUnity l ℂ)
    (σ τ : Equiv.Perm (Fin n)) :
    monomialMat d σ * monomialMat e τ =
      monomialMat (fun i => d i * e (σ i)) (σ.trans τ) := by
  ext i j
  simp only [Matrix.mul_apply, monomialMat, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Equiv.trans_apply]
  by_cases h : j = τ (σ i) <;> simp [h]

private theorem monomial_adjoint {l n : ℕ} [NeZero l] (d : Fin n → rootsOfUnity l ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (monomialMat d σ).conjTranspose = monomialMat (fun i => (d (σ.symm i))⁻¹) σ.symm := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  have h : i = σ j ↔ j = σ.symm i := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  by_cases hij : j = σ.symm i
  · simp only [monomialMat, if_pos (h.mpr hij), if_pos hij]
    subst j
    exact Complex.conj_rootsOfUnity (d (σ.symm i)).property
  · simp [monomialMat, hij, h]

private theorem monomial_count (l n : ℕ) [NeZero l] :
    Nat.card (monomialGroup l n) = l ^ n * n.factorial := by
  classical
  let f : ((Fin n → rootsOfUnity l ℂ) × Equiv.Perm (Fin n)) → monomialGroup l n :=
    fun p => ⟨monomialMat p.1 p.2, p.1, p.2, rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨d, σ⟩ ⟨e, τ⟩ h
    have hm : monomialMat d σ = monomialMat e τ := congrArg Subtype.val h
    have hσ : σ = τ := by
      apply Equiv.ext
      intro i
      by_contra hne
      have hi := congrFun (congrFun hm i) (σ i)
      exact (Units.ne_zero (d i : ℂˣ)) (by simpa [monomialMat, hne] using hi)
    subst τ
    have hd : d = e := by
      funext i
      apply Subtype.ext
      apply Units.ext
      have hi := congrFun (congrFun hm i) (σ i)
      simpa [monomialMat] using hi
    subst e
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨A, hA⟩
    rcases hA with ⟨d, σ, rfl⟩
    exact ⟨(d, σ), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_prod, Nat.card_fun,
    Nat.card_fin, Complex.card_rootsOfUnity, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_11161.main := by
  intro l n hl
  refine ⟨?_, ?_, ?_, ?_, monomial_count l n⟩
  · rintro A ⟨d, σ, rfl⟩
    rw [monomial_adjoint, monomial_product, monomial_product]
    constructor
    · simpa only [inv_mul_cancel, Equiv.symm_trans_self] using
        (monomial_identity (l := l) (n := n))
    · simpa only [Equiv.symm_apply_apply, mul_inv_cancel, Equiv.self_trans_symm] using
        (monomial_identity (l := l) (n := n))
  · exact ⟨fun _ => 1, Equiv.refl _, monomial_identity.symm⟩
  · rintro A ⟨d, σ, rfl⟩ B ⟨e, τ, rfl⟩
    exact ⟨_, _, monomial_product d e σ τ⟩
  · rintro A ⟨d, σ, rfl⟩
    exact ⟨_, _, monomial_adjoint d σ⟩
