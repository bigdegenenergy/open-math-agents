import OMAReductions.R_mo_65154_R1
import Mathlib.FieldTheory.AbelRuffini

-- Credit: @bigdegenenergy

open IntermediateField Module Polynomial
open OMA.S_mo_65154 (IsFiniteSolvableExt)

private theorem solvableRoot (k : Type) [Field k] [CharZero k]
    (a : k) (n : ℕ) (hn : 0 < n) :
    ∃ K : IntermediateField k (AlgebraicClosure k), FiniteDimensional k K ∧
      IsFiniteSolvableExt k K ∧ ∃ r : K, r ^ n = algebraMap k K a := by
  let p : k[X] := X ^ n - C a
  let K := adjoin k (p.rootSet (AlgebraicClosure k))
  have : IsSplittingField k K p :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional k K := IsSplittingField.finiteDimensional K p
  have hgal : IsGalois k K := isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField p⟩
  have : Group.IsSolvable (p.SplittingField ≃ₐ[k] p.SplittingField) :=
    gal_X_pow_sub_C_isSolvable n a
  let e := AlgEquiv.autCongr (IsSplittingField.algEquiv K p)
  have hsol : Group.IsSolvable (K ≃ₐ[k] K) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) a) hn
  have hmem : r ∈ K := by
    apply subset_adjoin
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero hn a)]
    simpa only [map_sub, aeval_X_pow, aeval_C, sub_eq_zero] using hr
  exact ⟨K, inferInstance, ⟨K, le_rfl, inferInstance, hgal, hsol⟩,
    ⟨r, hmem⟩, Subtype.ext hr⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_65154_R1.H1 := by
  intro k _ _ F E hFE hE a
  have : FiniteDimensional k F :=
    FiniteDimensional.of_injective (inclusion hFE).toLinearMap (inclusion hFE).injective
  let n := (finrank k E).factorial
  obtain ⟨K, hK, hsol, r, hr⟩ := solvableRoot k a n (Nat.factorial_pos _)
  let A := K ⊔ F
  have : FiniteDimensional k A := finiteDimensional_sup K F
  let B := extendScalars (sup_le_sup_left hFE K)
  let d := finrank A B
  have : FiniteDimensional k B := finiteDimensional_sup K E
  have : FiniteDimensional A B := FiniteDimensional.right k A B
  have hmul : finrank k A * d = finrank k (K ⊔ E : IntermediateField k (AlgebraicClosure k)) :=
    finrank_mul_finrank k A B
  have hKA : finrank k K ≤ finrank k A := finrank_le_of_le_right le_sup_left
  have hbound : d ≤ finrank k E := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < finrank k K from finrank_pos)
    calc
      finrank k K * d ≤ finrank k A * d := Nat.mul_le_mul_right d hKA
      _ = _ := hmul
      _ ≤ finrank k K * finrank k E := finrank_sup_le K E
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (show 0 < d from finrank_pos) hbound
  let i : K →ₐ[k] A := inclusion le_sup_left
  refine ⟨K, hsol, i r ^ m, ?_⟩
  change (i r ^ m) ^ d = algebraMap k A a
  rw [← pow_mul, Nat.mul_comm m d, ← hm, ← map_pow, hr, i.commutes]
