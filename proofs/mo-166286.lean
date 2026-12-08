import OMAStatements.S_mo_166286

open OMA.S_mo_166286
open Polynomial Module
open scoped nonZeroDivisors Matrix

namespace OMA.P_mo_166286

lemma disc_res {R : Type*} [CommRing R] {p : R[X]} (hm : p.Monic)
    (hp : 0 < p.natDegree) :
    p.discr = (-1) ^ (p.natDegree * (p.natDegree - 1) / 2) *
      p.resultant p.derivative p.natDegree (p.natDegree - 1) := by
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hp), hm.leadingCoeff, mul_one,
    ← mul_assoc, ← mul_pow]
  simp

lemma disc_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {p : R[X]} (hm : p.Monic) (hp : 0 < p.natDegree) :
    (p.map φ).discr = φ p.discr := by
  rw [disc_res (hm.map φ) (by simpa [hm.natDegree_map] using hp),
    disc_res hm hp, hm.natDegree_map, derivative_map, resultant_map_map]
  simp

lemma disc_pb {K : Type*} [Field K] [NumberField K] (pb : PowerBasis ℚ K) :
    (minpoly ℚ pb.gen).discr = Algebra.discr ℚ pb.basis := by
  classical
  let p := minpoly ℚ pb.gen
  let E := AlgebraicClosure K
  have hm : p.Monic := minpoly.monic pb.isIntegral_gen
  have hd : p.natDegree = finrank ℚ K := pb.natDegree_minpoly.trans pb.finrank.symm
  rw [disc_res hm (minpoly.natDegree_pos pb.isIntegral_gen),
    Algebra.discr_powerBasis_eq_norm, ← hd]
  congr 1
  apply (algebraMap ℚ E).injective
  rw [← resultant_map_map, ← hm.natDegree_map (algebraMap ℚ E),
    resultant_eq_prod_eval _ _ _ (by rw [hm.natDegree_map]; exact natDegree_map_le.trans (natDegree_derivative_le _))
      (IsAlgClosed.splits _), (hm.map _).leadingCoeff, one_pow, one_mul,
    Algebra.norm_eq_prod_embeddings]
  simp_rw [← aeval_algHom_apply, ← eval_map_algebraMap]
  rw [Fintype.prod_equiv (pb.liftEquiv' (B := E))
    (fun σ : K →ₐ[ℚ] E => (p.derivative.map (algebraMap ℚ E)).eval (σ pb.gen))
    (fun x : {y : E // y ∈ (minpoly ℚ pb.gen).aroots E} =>
      (p.derivative.map (algebraMap ℚ E)).eval x.1)]
  · rw [Finset.prod_mem_multiset _ _ (fun x => (p.derivative.map (algebraMap ℚ E)).eval x)
      (fun _ => rfl), Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr]
    exact nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable ℚ pb.gen))
  · intro σ
    simp [p]

lemma discr_loc {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → NumberField.RingOfIntegers K) :
    algebraMap ℤ ℚ (Algebra.discr ℤ v) =
      Algebra.discr ℚ (fun i => algebraMap (NumberField.RingOfIntegers K) K (v i)) := by
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [← map_mul]
  exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) _).symm

lemma disc_powers_field {K : Type*} [Field K] [NumberField K]
    (x : K) (n : ℕ) (hn : (minpoly ℚ x).natDegree = n)
    (h : n = finrank ℚ K) :
    (minpoly ℚ x).discr = Algebra.discr ℚ (fun i : Fin n => x ^ (i : ℕ)) := by
  classical
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have ht : Algebra.adjoin ℚ ({x} : Set K) = ⊤ := by
    apply Algebra.toSubmodule_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact ((Algebra.adjoin.powerBasis hx).finrank.trans
      (Algebra.adjoin.powerBasis_dim hx)).trans (hn.trans h)
  let pb := PowerBasis.ofAdjoinEqTop hx ht
  have hp : pb.gen = x := PowerBasis.ofAdjoinEqTop_gen hx ht
  have hdim : pb.dim = n := (PowerBasis.ofAdjoinEqTop_dim hx ht).trans hn
  let b := pb.basis.reindex (finCongr hdim)
  have hb : (b : Fin n → K) = fun i : Fin n => x ^ (i : ℕ) := by
    funext i
    change pb.basis.reindex (finCongr hdim) i = _
    rw [Basis.reindex_apply, pb.basis_eq_pow, hp]
    rfl
  calc
    (minpoly ℚ x).discr = (minpoly ℚ pb.gen).discr := by rw [hp]
    _ = Algebra.discr ℚ pb.basis := disc_pb pb
    _ = Algebra.discr ℚ b := by
      simpa only [b, Basis.coe_reindex] using
        (Algebra.discr_reindex ℚ pb.basis (finCongr hdim)).symm
    _ = _ := congrArg (Algebra.discr ℚ) hb

lemma integral_disc {K : Type*} [Field K] [NumberField K]
    (a : NumberField.RingOfIntegers K)
    (h : (minpoly ℤ a).natDegree = finrank ℚ K) :
    (minpoly ℤ a).discr =
      Algebra.discr ℤ (fun i : Fin (minpoly ℤ a).natDegree => a ^ (i : ℕ)) := by
  classical
  let x := algebraMap (NumberField.RingOfIntegers K) K a
  have ha : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral a
  have hm : minpoly ℚ x = (minpoly ℤ a).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ K ha
  have hn : (minpoly ℚ x).natDegree = (minpoly ℤ a).natDegree :=
    by rw [hm, (minpoly.monic ha).natDegree_map]
  apply Int.cast_injective (α := ℚ)
  change algebraMap ℤ ℚ (minpoly ℤ a).discr = _
  calc
    algebraMap ℤ ℚ (minpoly ℤ a).discr =
        ((minpoly ℤ a).map (algebraMap ℤ ℚ)).discr :=
      (disc_map (algebraMap ℤ ℚ) (minpoly.monic ha) (minpoly.natDegree_pos ha)).symm
    _ = (minpoly ℚ x).discr := congrArg Polynomial.discr hm.symm
    _ = Algebra.discr ℚ (fun i : Fin (minpoly ℤ a).natDegree => x ^ (i : ℕ)) :=
      disc_powers_field x _ hn h
    _ = algebraMap ℤ ℚ
        (Algebra.discr ℤ (fun i : Fin (minpoly ℤ a).natDegree => a ^ (i : ℕ))) := by
      rw [discr_loc]
      apply congrArg (Algebra.discr ℚ)
      funext i
      exact (map_pow (algebraMap (NumberField.RingOfIntegers K) K) a (i : ℕ)).symm

lemma criterion {K : Type*} [Field K] [NumberField K]
    (a : NumberField.RingOfIntegers K) :
    ((minpoly ℤ a).natDegree = finrank ℚ K ∧ (minpoly ℤ a).discr = NumberField.discr K) ↔
      Algebra.adjoin ℤ ({a} : Set (NumberField.RingOfIntegers K)) = ⊤ := by
  classical
  have ha : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral a
  constructor
  · rintro ⟨hd, hdisc⟩
    let b := Module.finBasisOfFinrankEq ℤ (NumberField.RingOfIntegers K)
      ((NumberField.RingOfIntegers.rank K).trans hd.symm)
    let v : Fin (minpoly ℤ a).natDegree → NumberField.RingOfIntegers K := fun i => a ^ (i : ℕ)
    let A := b.toMatrix v
    have he := Algebra.discr_of_matrix_vecMul (b : _ → _) A
    rw [b.toMatrix_map_vecMul v, NumberField.discr_eq_discr] at he
    rw [integral_disc a hd] at hdisc
    change Algebra.discr ℤ v = _ at hdisc
    rw [hdisc] at he
    have hu : A.det ^ 2 = 1 := by
      apply mul_right_cancel₀ (NumberField.discr_ne_zero K)
      simpa using he.symm
    have huA : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).2
      ((isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).1 (hu ▸ isUnit_one))
    let L := b.constr ℤ v
    have hL : Function.Surjective L :=
      ((Module.End.isUnit_iff L).mp ((LinearMap.isUnit_toMatrix_iff b).mp
        (by change IsUnit ((b.constr ℕ v).toMatrix b b)
            rwa [← b.toMatrix_eq_toMatrix_constr]))).2
    apply top_unique
    intro y _
    obtain ⟨z, rfl⟩ := hL y
    rw [← b.sum_repr z, map_sum]
    apply Subalgebra.sum_mem
    intro i _
    rw [map_smul, Module.Basis.constr_basis]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _) _
  · intro ht
    let pb := PowerBasis.ofAdjoinEqTop' ha ht
    have hd : (minpoly ℤ a).natDegree = finrank ℚ K := by
      rw [← PowerBasis.ofAdjoinEqTop'_dim ha ht, ← pb.finrank, NumberField.RingOfIntegers.rank]
    refine ⟨hd, ?_⟩
    rw [integral_disc a hd, ← NumberField.discr_eq_discr K (pb.basis.reindex
      (finCongr (PowerBasis.ofAdjoinEqTop'_dim ha ht)))]
    congr 1
    funext i
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, PowerBasis.ofAdjoinEqTop'_gen]
    rfl

end OMA.P_mo_166286

open OMA.P_mo_166286

theorem OMA.solution : type_of% @OMA.S_mo_166286.main := by
  classical
  intro K _ _ f hf hi ⟨e⟩
  have hn : f.natDegree = finrank ℚ K := by
    rw [← e.toLinearEquiv.finrank_eq, ← hf.natDegree_map (algebraMap ℤ ℚ)]
    exact (AdjoinRoot.powerBasis (f := f.map (algebraMap ℤ ℚ)) hi.ne_zero).finrank.symm
  have hc : ∀ a : NumberField.RingOfIntegers K,
      gpCheck f.natDegree (NumberField.discr K) (minpoly ℤ a) = true ↔
      Algebra.adjoin ℤ ({a} : Set (NumberField.RingOfIntegers K)) = ⊤ := by
    intro a
    simpa [gpCheck, hn] using criterion a
  refine ⟨hc, ?_⟩
  intro b
  constructor
  · rintro ⟨B, c, hmem⟩
    exact ⟨_, (hc _).mp (Finset.mem_filter.mp hmem).2⟩
  · rintro ⟨a, ha⟩
    let B := ∑ i, (b.equivFun a i).natAbs
    have H (i) : (b.equivFun a i).natAbs ≤ B :=
      Finset.single_le_sum (f := fun j => (b.equivFun a j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have H' (i) : -(B : ℤ) ≤ b.equivFun a i ∧ b.equivFun a i ≤ (B : ℤ) := by
      have hh := Int.ofNat_le.mpr (H i)
      rw [← Int.abs_eq_natAbs] at hh
      exact abs_le.mp hh
    let c (i) : Fin (2 * B + 1) :=
      ⟨(b.equivFun a i + (B : ℤ)).toNat, by have := H' i; omega⟩
    refine ⟨B, c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have he : (fun i => ((c i).val : ℤ) - (B : ℤ)) = b.equivFun a := by
      funext i
      have := H' i
      change ((b.equivFun a i + (B : ℤ)).toNat : ℤ) - (B : ℤ) = b.equivFun a i
      omega
    rw [he, LinearEquiv.symm_apply_apply]
    exact (hc a).mpr ha
