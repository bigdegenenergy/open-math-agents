import OMAStatements.S_mo_256326

open OMA.S_mo_256326 MvPolynomial
open scoped BigOperators

namespace OMA.P_mo_256326

private noncomputable def restrictDiag (n : ℕ) : EntryPoly n →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval (fun ij => Matrix.diagonal (fun i => X i) ij.1 ij.2)

private theorem restrictDiag_C (n : ℕ) (a : ℂ) :
    restrictDiag n (C a) = C a :=
  aeval_C _ _

private noncomputable def squarefree (n : ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i 1

private noncomputable def pencil {n : ℕ} {R : Type} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (d : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  ∑ j, (X j : MvPolynomial (Fin n) R) •
    (((C : R →+* MvPolynomial (Fin n) R).mapMatrix A) ^ d j)

private theorem map_pencil {n : ℕ} {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) (d : Fin n → ℕ) :
    (MvPolynomial.map f).mapMatrix (pencil A d) = pencil (f.mapMatrix A) d := by
  rw [pencil, pencil, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hc : (MvPolynomial.map f).mapMatrix
      ((C : R →+* MvPolynomial (Fin n) R).mapMatrix A) =
        (C : S →+* MvPolynomial (Fin n) S).mapMatrix (f.mapMatrix A) := by
    apply Matrix.ext
    intro i k
    exact map_C f (A i k)
  change (X j • (((C : R →+* MvPolynomial (Fin n) R).mapMatrix A) ^ d j)).map
      (MvPolynomial.map f) = _
  rw [Matrix.map_smul' _ _ _ (map_mul _), map_X]
  change _ • (MvPolynomial.map f).mapMatrix
      (((C : R →+* MvPolynomial (Fin n) R).mapMatrix A) ^ d j) = _
  rw [map_pow, hc]

/-- Take the coefficient of the product of the auxiliary variables in a determinant
of a linear combination of matrix powers. -/
private noncomputable def liftMonomial {n : ℕ} (d : Fin n → ℕ) : EntryPoly n :=
  coeff (squarefree n) (pencil (genericMatrix n) d).det

private theorem liftMonomial_invariant {n : ℕ} (d : Fin n → ℕ) :
    ConjInvariant (liftMonomial d) := by
  intro g h A hgh hhg
  have evalGeneric (B : Matrix (Fin n) (Fin n) ℂ) :
      (eval (fun ij => B ij.1 ij.2)).mapMatrix (genericMatrix n) = B := by
    ext i j
    simp [genericMatrix]
  simp only [liftMonomial, ← coeff_map, RingHom.map_det, map_pencil, evalGeneric]
  let c : ℂ →+* MvPolynomial (Fin n) ℂ := C
  let u : (Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))ˣ :=
    ⟨c.mapMatrix g, c.mapMatrix h, by rw [← map_mul, hgh, map_one],
      by rw [← map_mul, hhg, map_one]⟩
  have hp : pencil (g * A * h) d = c.mapMatrix g * pencil A d * c.mapMatrix h := by
    simp only [pencil, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun B => (X j : MvPolynomial (Fin n) ℂ) • B)
      (u.conj_pow (c.mapMatrix A) (d j))
  rw [hp, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm ((c.mapMatrix g).det), ← Matrix.det_mul, ← map_mul, hgh, map_one,
    Matrix.det_one, one_mul]

private theorem count_eq_squarefree {n : ℕ} (f : Fin n → Fin n) :
    (∑ i, Finsupp.single (f i) (1 : ℕ)) = squarefree n ↔ Function.Bijective f := by
  classical
  constructor
  · intro h
    apply (Finite.surjective_iff_bijective).mp
    intro j
    by_contra hn
    have he := congrArg (fun d : Fin n →₀ ℕ => d j) h
    simp only [squarefree, Finsupp.finsetSum_apply] at he
    have hz : ∀ i, Finsupp.single (f i) (1 : ℕ) j = 0 := by
      intro i
      exact Finsupp.single_apply_eq_zero.mpr (fun hi => (hn ⟨i, hi.symm⟩).elim)
    simp [hz] at he
  · intro hf
    exact Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ (fun _ => rfl)

/-- On diagonal matrices, the squarefree coefficient selects precisely the permutation
terms in the product of sums. -/
private theorem coeff_diagonal_product {n : ℕ} {R : Type} [CommRing R]
    (v : Fin n → R) (d : Fin n → ℕ) :
    coeff (squarefree n) (∏ i : Fin n, ∑ j : Fin n,
      C (v i ^ d j) * X j) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, v (σ i) ^ d i := by
  classical
  rw [Fintype.prod_sum, coeff_sum]
  simp only [C_mul_X_eq_monomial, ← monomial_sum_prod, coeff_monomial,
    count_eq_squarefree]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  let e : Equiv.Perm (Fin n) ≃ {f : Fin n → Fin n // Function.Bijective f} :=
    { toFun := fun σ => ⟨σ.symm, σ.symm.bijective⟩
      invFun := fun f => (Equiv.ofBijective f.1 f.2).symm
      left_inv := fun σ => by
        change (Equiv.ofBijective (⇑σ.symm) σ.symm.bijective).symm = σ
        have h : Equiv.ofBijective (⇑σ.symm) σ.symm.bijective = σ.symm :=
          Equiv.ext (fun _ => rfl)
        rw [h, Equiv.symm_symm]
      right_inv := fun f => by
        apply Subtype.ext
        change ⇑((Equiv.ofBijective f.1 f.2).symm.symm) = f.1
        rw [Equiv.symm_symm]
        rfl }
  rw [Finset.subtype_univ]
  symm
  refine Fintype.sum_equiv e _ _ (fun σ => ?_)
  exact Fintype.prod_equiv σ _ _ (fun i => by simp [e])

private theorem restrict_liftMonomial {n : ℕ} (d : Fin n → ℕ) :
    restrictDiag n (liftMonomial d) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, (X (σ i) : MvPolynomial (Fin n) ℂ) ^ d i := by
  let v : Fin n → MvPolynomial (Fin n) ℂ := fun i => X i
  have hx : (restrictDiag n).toRingHom.mapMatrix (genericMatrix n) = Matrix.diagonal v := by
    ext i j
    simp [restrictDiag, genericMatrix, v]
  have hp : pencil (Matrix.diagonal v) d = Matrix.diagonal (fun i =>
      ∑ j, C (v i ^ d j) * X j) := by
    rw [pencil]
    apply Matrix.ext
    intro i k
    by_cases h : i = k
    · subst k
      simp [RingHom.mapMatrix_apply, Matrix.diagonal_map, Matrix.diagonal_pow, Matrix.sum_apply, Pi.pow_apply, mul_comm]
    · simp [RingHom.mapMatrix_apply, Matrix.diagonal_map, Matrix.diagonal_pow, Matrix.sum_apply, h]
  change (restrictDiag n).toRingHom (coeff _ _) = _
  rw [← coeff_map, RingHom.map_det, map_pencil, hx, hp, Matrix.det_diagonal]
  exact coeff_diagonal_product v d

private theorem restrict_orbit_sum {n : ℕ} (q : MvPolynomial (Fin n) ℂ) :
    ∃ p : EntryPoly n, ConjInvariant p ∧
      restrictDiag n p = ∑ σ : Equiv.Perm (Fin n), rename σ q := by
  induction q using MvPolynomial.induction_on' with
  | monomial d a =>
    refine ⟨C a * liftMonomial d, ?_, ?_⟩
    · intro g h A hgh hhg
      simp only [map_mul, eval_C, liftMonomial_invariant d g h A hgh hhg]
    · rw [map_mul, restrictDiag_C, restrict_liftMonomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [monomial_eq, map_mul, rename_C, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
        _ (fun _ _ => pow_zero _), map_prod]
      simp
  | add q r hq hr =>
    obtain ⟨p, hp, hpr⟩ := hq
    obtain ⟨t, ht, htr⟩ := hr
    refine ⟨p + t, ?_, by simp [hpr, htr, Finset.sum_add_distrib]⟩
    intro g h A hgh hhg
    simp only [map_add, hp g h A hgh hhg, ht g h A hgh hhg]

private theorem restrict_surjective {n : ℕ} (q : MvPolynomial (Fin n) ℂ)
    (hq : q.IsSymmetric) : ∃ p : EntryPoly n, ConjInvariant p ∧ restrictDiag n p = q := by
  obtain ⟨p, hp, hpr⟩ := restrict_orbit_sum q
  let m : ℂ := Fintype.card (Equiv.Perm (Fin n))
  have hm : m ≠ 0 := by
    dsimp only [m]
    exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Equiv.Perm (Fin n)))
  refine ⟨C m⁻¹ * p, ?_, ?_⟩
  · intro g h A hgh hhg
    simp only [map_mul, eval_C, hp g h A hgh hhg]
  · have hs : restrictDiag n p = C m * q := by
      rw [hpr]
      simp only [IsSymmetric] at hq
      simp only [hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← map_natCast C]
    rw [map_mul, hs, restrictDiag_C, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hm,
      map_one, one_mul]

private theorem restrict_tracePower (n : ℕ) (k : Fin n) :
    restrictDiag n (tracePower n k) = psum (Fin n) ℂ (k.val + 1) := by
  have hx : (restrictDiag n).mapMatrix (genericMatrix n) =
      Matrix.diagonal (fun i => (X i : MvPolynomial (Fin n) ℂ)) := by
    ext i j
    simp [restrictDiag, genericMatrix]
  change (restrictDiag n).toAddMonoidHom (((genericMatrix n) ^ (k.val + 1)).trace) = _
  rw [AddMonoidHom.map_trace]
  change ((restrictDiag n).mapMatrix (genericMatrix n ^ (k.val + 1))).trace = _
  rw [map_pow, hx, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem trace_restriction_mem (n : ℕ) (k : Fin n) :
    psum (Fin n) ℂ (k.val + 1) ∈
      (aeval (R := ℂ) (fun i : Fin n => esymm (Fin n) ℂ (i.val + 1))).range := by
  let S := (aeval (R := ℂ) (fun i : Fin n => esymm (Fin n) ℂ (i.val + 1))).range
  have he (j : ℕ) (hj : j ≤ n) : esymm (Fin n) ℂ j ∈ S := by
    cases j with
    | zero => rw [esymm_zero]; exact S.one_mem
    | succ j =>
      exact ⟨X ⟨j, by omega⟩, aeval_X _ _⟩
  suffices h : ∀ j : ℕ, j ≤ n → 0 < j → psum (Fin n) ℂ j ∈ S from
    h _ (by omega) (Nat.succ_pos _)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hjpos
    rw [psum_eq_mul_esymm_sub_sum _ _ _ hjpos]
    apply S.sub_mem
    · exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (S.natCast_mem _))
        (he _ hj)
    · apply S.sum_mem
      intro a ha
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      have hlt := (Finset.mem_filter.mp ha).2
      change 0 < a.1 ∧ a.1 < j at hlt
      exact S.mul_mem
        (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (he _ (by omega)))
        (ih _ (by omega) (by omega) (by omega))

theorem fft_implies_symmetric (n : ℕ) (hFFT : AdjointFFT n) :
    Function.Bijective (esymmAlgHom (Fin n) ℂ n) := by
  refine ⟨esymmAlgHom_fin_injective ℂ le_rfl, ?_⟩
  intro q
  obtain ⟨p, hp, hpr⟩ := restrict_surjective q.val q.property
  obtain ⟨r, hr⟩ := hFFT p hp
  let E : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval (fun i : Fin n => esymm (Fin n) ℂ (i.val + 1))
  have hgen (i : Fin n) : ∃ t, E t = restrictDiag n (tracePower n i) := by
    rw [restrict_tracePower]
    exact trace_restriction_mem n i
  choose t ht using hgen
  refine ⟨aeval t r, Subtype.ext ?_⟩
  rw [esymmAlgHom_apply]
  change E (aeval t r) = q.val
  rw [← hpr, ← hr, comp_aeval_apply, comp_aeval_apply]
  congr 1
  exact congrArg (fun f : Fin n → MvPolynomial (Fin n) ℂ => aeval (R := ℂ) f)
    (_root_.funext ht)

end OMA.P_mo_256326

theorem OMA.solution : type_of% @OMA.S_mo_256326.main :=
  OMA.P_mo_256326.fft_implies_symmetric
