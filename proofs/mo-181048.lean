import OMAStatements.S_mo_181048

open OMA.S_mo_181048
open MvPolynomial
open scoped BigOperators

namespace OMA.P_mo_181048

lemma scaled {n : ℕ} (x : Fin n → ℂ) (a : Fin n →₀ ℕ) (i : Fin n) :
    x i * aeval x (pderiv i (monomial a (1 : ℂ))) =
      (a i : ℂ) * aeval x (monomial a (1 : ℂ)) := by
  have h := congrArg (aeval x) (X_mul_pderiv_monomial (i := i) (m := a) (r := (1 : ℂ)))
  simpa [map_mul, nsmul_eq_mul] using h

lemma bin_nonzero {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0)
    (a : Fin n →₀ ℕ) : aeval x (monomial a (1 : ℂ)) ≠ 0 := by
  rw [aeval_monomial]
  simp only [map_one, one_mul]
  exact Finsupp.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)

lemma bin_sum {n : ℕ} {L : AddSubgroup (Fin n → ℤ)} {x : Fin n → ℂ}
    (hx : x ∈ latticeTorus L) (a b : Fin n →₀ ℕ)
    (hab : exponentDifference a b ∈ L) (u : Fin n → ℂ) :
    (∑ i, aeval x (pderiv i (latticeBinomial a b)) * (x i * u i)) =
      aeval x (monomial a (1 : ℂ)) *
        ∑ i, (exponentDifference a b i : ℂ) * u i := by
  have hp := hx.2 (latticeBinomial a b) (Ideal.subset_span ⟨a,b,hab,rfl⟩)
  have he : aeval x (monomial a (1 : ℂ)) = aeval x (monomial b (1 : ℂ)) := by
    apply sub_eq_zero.mp
    simpa [latticeBinomial] using hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [latticeBinomial, map_sub]
  have ha := scaled x a i
  have hb := scaled x b i
  rw [← he] at hb
  push_cast [exponentDifference]
  calc
    _ = (x i * aeval x (pderiv i (monomial a (1 : ℂ))) -
          x i * aeval x (pderiv i (monomial b (1 : ℂ)))) * u i := by ring
    _ = _ := by rw [ha,hb]; ring

lemma represented {n : ℕ} (l : Fin n → ℤ) :
    ∃ a b : Fin n →₀ ℕ, exponentDifference a b = l := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => (l i).toNat),
    Finsupp.equivFunOnFinite.symm (fun i => (-l i).toNat), ?_⟩
  funext i
  exact (l i).toNat_sub_toNat_neg

lemma tangent_iff {n : ℕ} {L : AddSubgroup (Fin n → ℤ)} {x : Fin n → ℂ}
    (hx : x ∈ latticeTorus L) (u : Fin n → ℂ) :
    IsTangent L x (fun i => x i * u i) ↔ u ∈ latticeNullspace L := by
  constructor
  · intro h l hl
    obtain ⟨a,b,hab⟩ := represented l
    have hl' : exponentDifference a b ∈ L := hab ▸ hl
    have hh := h (latticeBinomial a b) ⟨a,b,hl',rfl⟩
    rw [bin_sum hx a b hl' u, hab] at hh
    exact (mul_eq_zero.mp hh).resolve_left (bin_nonzero x hx.1 a)
  · intro h p hp
    obtain ⟨a,b,hab,rfl⟩ := hp
    rw [bin_sum hx a b hab u, h _ hab, mul_zero]

lemma conormal_iff {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (z : Cot n → ℂ) :
    z ∈ torusConormal L ↔
      (fun i => z (Sum.inl i)) ∈ latticeTorus L ∧
        ∀ u ∈ latticeNullspace L, aeval z (nullspaceEquation u) = 0 := by
  have ev (u : Fin n → ℂ) : aeval z (nullspaceEquation u) =
      ∑ i, z (Sum.inr i) * (z (Sum.inl i) * u i) := by
    simp only [nullspaceEquation, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun u hu => ?_⟩
    rw [ev]
    exact h _ ((tangent_iff hx u).mpr hu)
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun v hv => ?_⟩
    let u : Fin n → ℂ := fun i => v i / z (Sum.inl i)
    have huv : (fun i => z (Sum.inl i) * u i) = v := by
      funext i
      dsimp [u]
      field_simp [hx.1 i]
    have hu : u ∈ latticeNullspace L := (tangent_iff hx u).mp (huv.symm ▸ hv)
    have hh := h u hu
    rw [ev] at hh
    simpa only [← huv] using hh

lemma extended_iff {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (w : Option (Cot n) → ℂ) :
    w ∈ zeroLocus ℂ (Ideal.span (extendedEquations L)) ↔
      (w ∘ some) ∈ torusConormal L ∧
        w none * (∏ i : Fin n, w (some (Sum.inl i))) = 1 := by
  rw [zeroLocus_span, conormal_iff]
  change (∀ p ∈ extendedEquations L, aeval w p = 0) ↔ _
  simp only [extendedEquations, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
    or_assoc, forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff,
    aeval_rename, coordinateProduct, map_sub, map_mul, aeval_X, map_prod, map_one,
    sub_eq_zero]
  constructor
  · intro h
    have hh := h _ (Or.inr (Or.inr rfl))
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i hi
      have hz : (∏ j : Fin n, w (some (Sum.inl j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      simpa [hz] using hh
    · rw [zeroLocus_span]
      intro p hp
      simpa [aeval_rename, Function.comp_def] using h _ (Or.inl ⟨p,hp,rfl⟩)
    · intro u hu
      simpa [aeval_rename] using h _ (Or.inr (Or.inl ⟨u,hu,rfl⟩))
    · simpa [aeval_rename, Function.comp_def, sub_eq_zero] using hh
  · rintro ⟨⟨⟨hx,hp⟩,hu⟩,hinv⟩ p (⟨q,hq,rfl⟩ | ⟨u,hu',rfl⟩ | rfl)
    · simpa [aeval_rename, Function.comp_def] using hp q (Ideal.subset_span hq)
    · simpa [aeval_rename] using hu u hu'
    · simpa [coordinateProduct, aeval_rename, Function.comp_def, sub_eq_zero] using hinv

end OMA.P_mo_181048

open OMA.P_mo_181048

theorem OMA.solution : type_of% @OMA.S_mo_181048.main := by
  intro n L
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  ext p
  change (∀ z ∈ torusConormal L, aeval z p = 0) ↔
    ∀ w ∈ zeroLocus ℂ (Ideal.span (extendedEquations L)), aeval w (rename some p) = 0
  constructor
  · intro h w hw
    rw [aeval_rename]
    exact h _ ((extended_iff L w).mp hw).1
  · intro h z hz
    let w : Option (Cot n) → ℂ := fun o => o.elim (∏ i : Fin n, z (Sum.inl i))⁻¹ z
    have hw : w ∘ some = z := rfl
    have hprod : (∏ i : Fin n, z (Sum.inl i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hz.1.1 i
    have hw' : w ∈ zeroLocus ℂ (Ideal.span (extendedEquations L)) :=
      (extended_iff L w).mpr ⟨hw.symm ▸ hz, by simpa [w] using inv_mul_cancel₀ hprod⟩
    simpa [aeval_rename, hw] using h w hw'
