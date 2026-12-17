import OMAStatements.S_mo_355979
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

open OMA.S_mo_355979

namespace OMA.P_mo_355979

open MvPolynomial

variable {K : Type*} [Field K]

lemma lc_mul {τ : Type*} [DecidableEq τ] (j : τ) (P Q : MvPolynomial τ K) :
    coeff (Finsupp.single j 1) (P * Q) =
      constantCoeff P * coeff (Finsupp.single j 1) Q +
        coeff (Finsupp.single j 1) P * constantCoeff Q := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, constantCoeff_eq]

lemma cc_aeval {σ τ : Type*} (g : σ → MvPolynomial τ K) (hg : ∀ i, constantCoeff (g i) = 0)
    (p : MvPolynomial σ K) : constantCoeff (aeval g p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hg]

lemma lc_aeval {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (g : σ → MvPolynomial τ K) (hg : ∀ i, constantCoeff (g i) = 0) (j : τ)
    (p : MvPolynomial σ K) :
    coeff (Finsupp.single j 1) (aeval g p) =
      ∑ i, coeff (Finsupp.single i 1) p * coeff (Finsupp.single j 1) (g i) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, algebraMap_eq, coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, zero_mul]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, lc_mul, cc_aeval g hg, hg i, mul_zero, add_zero]
    simp [lc_mul, coeff_X', Finsupp.single_left_inj one_ne_zero]

lemma aeval_hom {σ τ : Type*} (wa : σ → ℕ) (wb : τ → ℕ) (g : σ → MvPolynomial τ K)
    (hg : ∀ i, IsWeightedHomogeneous wb (g i) (wa i)) {f : MvPolynomial σ K} {d : ℕ}
    (hf : IsWeightedHomogeneous wa f d) : IsWeightedHomogeneous wb (aeval g f) d := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero K wb d
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial e r hr =>
    rw [aeval_monomial, Finsupp.prod, algebraMap_eq, ← hr, Finsupp.weight_apply, Finsupp.sum]
    apply IsWeightedHomogeneous.C_mul
    apply IsWeightedHomogeneous.prod
    intro i _
    exact (hg i).pow (e i)

lemma cc_zero {σ τ : Type*} (wa : σ → ℕ) (wb : τ → ℕ) (g : σ → MvPolynomial τ K)
    (hg : ∀ i, IsWeightedHomogeneous wb (g i) (wa i)) (hwa : ∀ i, 0 < wa i) (i : σ) :
    constantCoeff (g i) = 0 := by
  rw [constantCoeff_eq]
  exact (hg i).coeff_eq_zero 0 (by rw [map_zero]; exact (hwa i).ne)

lemma mat_aux {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (wa : σ → ℕ) (wb : τ → ℕ) (g : σ → MvPolynomial τ K) (h : τ → MvPolynomial σ K)
    (hg : ∀ i, IsWeightedHomogeneous wb (g i) (wa i))
    (hh : ∀ j, IsWeightedHomogeneous wa (h j) (wb j)) (hwb : ∀ j, 0 < wb j)
    (key : ∀ i, aeval h (g i) = X i) (d : ℕ) (i i' : {i // wa i = d}) :
    ∑ j : {j // wb j = d}, coeff (Finsupp.single i.1 1) (h j.1) *
      coeff (Finsupp.single j.1 1) (g i'.1) = if i = i' then 1 else 0 := by
  have e := lc_aeval h (cc_zero wb wa h hh hwb) i.1 (g i'.1)
  rw [key, coeff_X'] at e
  have hz : ∑ j : {j // ¬ wb j = d}, coeff (Finsupp.single j.1 1) (g i'.1) *
      coeff (Finsupp.single i.1 1) (h j.1) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have : coeff (Finsupp.single j.1 1) (g i'.1) = 0 :=
      (hg i'.1).coeff_eq_zero _ (by rw [Finsupp.weight_single, one_smul, i'.2]; exact j.2)
    rw [this, zero_mul]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun j => wb j = d)
    (fun j => coeff (Finsupp.single j 1) (g i'.1) * coeff (Finsupp.single i.1 1) (h j))
  calc ∑ j : {j // wb j = d}, coeff (Finsupp.single i.1 1) (h j.1) *
        coeff (Finsupp.single j.1 1) (g i'.1)
      = ∑ j : {j // wb j = d}, coeff (Finsupp.single j.1 1) (g i'.1) *
        coeff (Finsupp.single i.1 1) (h j.1) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = ∑ j, coeff (Finsupp.single j 1) (g i'.1) * coeff (Finsupp.single i.1 1) (h j) := by
        rw [← hs, hz, add_zero]
    _ = if Finsupp.single i'.1 1 = Finsupp.single i.1 1 then 1 else 0 := e.symm
    _ = if i = i' then 1 else 0 := by
        by_cases hii : i = i'
        · subst hii; simp
        · rw [if_neg hii, if_neg]
          intro hs'
          exact hii (Subtype.ext ((Finsupp.single_left_inj one_ne_zero).mp hs').symm)

end OMA.P_mo_355979

open OMA.P_mo_355979 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_355979.main := by
  intro K _ n m a b I J φ ha hb hI hJ hφ
  classical
  obtain ⟨hφ1, hφ2⟩ := hφ
  choose g hg hgφ using fun i : Fin n => hφ1 (a i) (X i) (isWeightedHomogeneous_X (R := K) a i)
  choose h hh hhφ using fun j : Fin m => hφ2 (b j) (X j) (isWeightedHomogeneous_X (R := K) b j)
  have hΦ0 : ∀ f, Ideal.Quotient.mkₐ K J (aeval g f) = φ (Ideal.Quotient.mkₐ K I f) := by
    intro f
    have : (Ideal.Quotient.mkₐ K J).comp (aeval g) = (φ.toAlgHom).comp (Ideal.Quotient.mkₐ K I) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, aeval_X]
      exact (hgφ i).symm
    exact DFunLike.congr_fun this f
  have hΨ0 : ∀ f, Ideal.Quotient.mkₐ K I (aeval h f) = φ.symm (Ideal.Quotient.mkₐ K J f) := by
    intro f
    have : (Ideal.Quotient.mkₐ K I).comp (aeval h) =
        (φ.symm.toAlgHom).comp (Ideal.Quotient.mkₐ K J) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, aeval_X]
      exact (hhφ j).symm
    exact DFunLike.congr_fun this f
  have key1 : ∀ i, aeval h (g i) = X i := by
    intro i
    have h1 : IsWeightedHomogeneous a (aeval h (g i) - X i) (a i) :=
      (aeval_hom b a h hh (hg i)).sub (isWeightedHomogeneous_X (R := K) a i)
    have e : Ideal.Quotient.mkₐ K I (aeval h (g i)) = Ideal.Quotient.mkₐ K I (X i) := by
      rw [hΨ0, ← hgφ i, AlgEquiv.symm_apply_apply]
    have h2 : aeval h (g i) - X i ∈ I := Ideal.Quotient.eq.mp e
    exact sub_eq_zero.mp (hI _ h2 _ h1 ⟨i, le_rfl⟩)
  have key2 : ∀ j, aeval g (h j) = X j := by
    intro j
    have h1 : IsWeightedHomogeneous b (aeval g (h j) - X j) (b j) :=
      (aeval_hom a b g hg (hh j)).sub (isWeightedHomogeneous_X (R := K) b j)
    have e : Ideal.Quotient.mkₐ K J (aeval g (h j)) = Ideal.Quotient.mkₐ K J (X j) := by
      rw [hΦ0, ← hhφ j, AlgEquiv.apply_symm_apply]
    have h2 : aeval g (h j) - X j ∈ J := Ideal.Quotient.eq.mp e
    exact sub_eq_zero.mp (hJ _ h2 _ h1 ⟨j, le_rfl⟩)
  have comp1 : (aeval h).comp (aeval g) = AlgHom.id K (MvPolynomial (Fin n) K) :=
    MvPolynomial.algHom_ext fun i => by simp [key1]
  have comp2 : (aeval g).comp (aeval h) = AlgHom.id K (MvPolynomial (Fin m) K) :=
    MvPolynomial.algHom_ext fun j => by simp [key2]
  let Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin m) K :=
    AlgEquiv.ofAlgHom (aeval g) (aeval h) comp2 comp1
  have hΦ : ∀ f, Φ f = aeval g f := fun f => rfl
  have hcard : ∀ d : ℕ,
      (Finset.univ.filter fun i : Fin n => a i = d).card =
      (Finset.univ.filter fun j : Fin m => b j = d).card := by
    intro d
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    let M : Matrix {i // a i = d} {j // b j = d} K :=
      fun i j => coeff (Finsupp.single i.1 1) (h j.1)
    let N : Matrix {j // b j = d} {i // a i = d} K :=
      fun j i => coeff (Finsupp.single j.1 1) (g i.1)
    apply Matrix.square_of_invertible M N
    · ext i i'
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact mat_aux a b g h hg hh hb key1 d i i'
    · ext j j'
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact mat_aux b a h g hh hg ha key2 d j j'
  refine ⟨hcard, Φ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro d f hf
    rw [hΦ]
    exact aeval_hom a b g hg hf
  · intro f
    rw [hΦ]
    exact hΦ0 f
  · intro f
    rw [hΦ]
    have e1 : ∀ x, x ∈ I ↔ Ideal.Quotient.mkₐ K I x = 0 :=
      fun x => Ideal.Quotient.eq_zero_iff_mem.symm
    have e2 : ∀ x, x ∈ J ↔ Ideal.Quotient.mkₐ K J x = 0 :=
      fun x => Ideal.Quotient.eq_zero_iff_mem.symm
    rw [e1, e2, hΦ0]
    exact ⟨fun hz => by rw [hz, map_zero], fun hz => φ.injective (by rw [hz, map_zero])⟩
  · rintro Φ' ⟨hΦ'1, hΦ'2, _⟩
    apply AlgEquiv.coe_algHom_injective
    apply MvPolynomial.algHom_ext
    intro i
    show Φ' (X i) = aeval g (X i)
    rw [aeval_X]
    have h1 : IsWeightedHomogeneous b (Φ' (X i) - g i) (a i) :=
      (hΦ'1 (a i) (X i) (isWeightedHomogeneous_X (R := K) a i)).sub (hg i)
    have e : Ideal.Quotient.mkₐ K J (Φ' (X i)) = Ideal.Quotient.mkₐ K J (g i) := by
      rw [hΦ'2, hgφ i]
    have h2 : Φ' (X i) - g i ∈ J := Ideal.Quotient.eq.mp e
    have hne : 0 < (Finset.univ.filter fun j : Fin m => b j = a i).card := by
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨i, by simp⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hne
    have hj' : b j = a i := (Finset.mem_filter.mp hj).2
    exact sub_eq_zero.mp (hJ _ h2 _ h1 ⟨j, hj'.ge⟩)
