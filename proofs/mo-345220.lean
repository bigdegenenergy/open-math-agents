import OMAStatements.S_mo_345220

open OMA.S_mo_345220

namespace OMA.P_mo_345220
open Polynomial

lemma inv_iff (k : Type) [Field k] (A : Type) [CommRing A] [Algebra (Polynomial k) A]
    (a c : A) :
    IsInvariantLine k A a c ↔
      ((a + algebraMap (Polynomial k) A X) * a = 0 ∧
        (a + algebraMap (Polynomial k) A X) * c = 0 ∧
        a + algebraMap (Polynomial k) A X * c = 0) := by
  unfold IsInvariantLine xOp yOp
  constructor
  · rintro ⟨⟨lam, hl⟩, ⟨mu, hm⟩⟩
    have h1 := congrArg Prod.fst hl
    have h2 := congrArg (fun p => p.2.1) hl
    have h3 := congrArg (fun p => p.2.2) hl
    have h4 := congrArg (fun p => p.2.1) hm
    have h5 := congrArg (fun p => p.2.2) hm
    simp only [Prod.smul_mk, smul_eq_mul, mul_one] at h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_⟩
    · rw [h2]; exact h1.symm
    · rw [h2]; exact h3.symm
    · rw [h5, ← h4, zero_mul]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨a + algebraMap (Polynomial k) A X, ?_⟩, ⟨0, ?_⟩⟩
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
      exact ⟨h1.symm, trivial, h2.symm⟩
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one, zero_mul, Prod.mk.injEq]
      exact ⟨trivial, trivial, h3⟩

noncomputable abbrev II (k : Type) [Field k] : Ideal (Polynomial (Polynomial k)) :=
  Ideal.span {C X * X * (1 - X)}

noncomputable abbrev BB (k : Type) [Field k] : Type := Polynomial (Polynomial k) ⧸ II k

end OMA.P_mo_345220

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_345220.main := by
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp [xOp, yOp]
  · let I : Ideal (Polynomial (Polynomial k)) := OMA.P_mo_345220.II k
    have hz : Ideal.Quotient.mk I (C X) * Ideal.Quotient.mk I X *
        (1 - Ideal.Quotient.mk I X) = 0 := by
      have := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton (C X * X * (1 - X) : Polynomial (Polynomial k))) :
          (C X * X * (1 - X) : Polynomial (Polynomial k)) ∈ I)
      simpa only [map_mul, map_sub, map_one] using this
    have hT : (algebraMap (Polynomial k) (OMA.P_mo_345220.BB k) : Polynomial k →+* OMA.P_mo_345220.BB k) X =
        (Ideal.Quotient.mk I (C X) : OMA.P_mo_345220.BB k) := by
      rw [Ideal.Quotient.alg_map_eq, RingHom.comp_apply, Polynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    refine ⟨OMA.P_mo_345220.BB k, inferInstance, inferInstance,
      (Ideal.Quotient.mk I (-(C X * X)), Ideal.Quotient.mk I X), ?_, ?_, ?_⟩
    · rw [OMA.P_mo_345220.inv_iff, hT]
      simp only [map_neg, map_mul]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (-(Ideal.Quotient.mk I (C X))) * hz
      · linear_combination hz
      · ring
    · intro A _ _ a c h
      rw [OMA.P_mo_345220.inv_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      let g : Polynomial (Polynomial k) →ₐ[Polynomial k] A := Polynomial.aeval c
      have hgp : g (C X * X * (1 - X)) = 0 := by
        simp only [g, map_mul, map_sub, map_one, aeval_C, aeval_X]
        linear_combination h2 - c * h3
      have hI : ∀ x ∈ I, g x = 0 := by
        intro x hx
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [map_mul, hgp, zero_mul]
      refine ⟨Ideal.Quotient.liftₐ I g hI, ⟨?_, ?_⟩, ?_⟩
      · show (Polynomial.aeval c) (-(C X * X) : Polynomial (Polynomial k)) = a
        simp only [map_neg, map_mul, aeval_C, aeval_X]
        linear_combination -h3
      · exact aeval_X c
      · rintro f ⟨-, hf2⟩
        apply Ideal.Quotient.algHom_ext
        apply Polynomial.algHom_ext
        exact hf2.trans (aeval_X c).symm
    · intro hflat
      have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
        (M := OMA.P_mo_345220.BB k)
        (mem_nonZeroDivisors_of_ne_zero (X_ne_zero : (X : Polynomial k) ≠ 0))
      have hz0 : Ideal.Quotient.mk I (X * (1 - X)) = 0 := by
        apply hreg
        show (X : Polynomial k) • Ideal.Quotient.mk I (X * (1 - X)) = X • (0 : OMA.P_mo_345220.BB k)
        rw [smul_zero]
        refine (Algebra.smul_def (A := OMA.P_mo_345220.BB k) _ _).trans ?_
        rw [hT, ← map_mul, ← mul_assoc]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      let φ : Polynomial (Polynomial k) →+* Polynomial k :=
        Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.evalRingHom 0)) X
      have hφ : ∀ x ∈ I, φ x = 0 := by
        intro x hx
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
        simp [φ]
      have := congrArg (Ideal.Quotient.lift I φ hφ) hz0
      simp only [Ideal.Quotient.lift_mk, map_zero, φ, Polynomial.coe_eval₂RingHom,
        eval₂_mul, eval₂_X, eval₂_sub, eval₂_one] at this
      rcases mul_eq_zero.mp this with h | h
      · exact X_ne_zero h
      · have := congrArg (Polynomial.eval 0) h
        simp at this
  · intro t
    let _ : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
    have hT : algebraMap (Polynomial k) k X = t := by
      show (Polynomial.aeval t) X = t
      exact aeval_X t
    refine ⟨fun ht c => ?_, fun ht a c => ?_⟩
    · rw [OMA.P_mo_345220.inv_iff, hT, ht]
      simp
    · rw [OMA.P_mo_345220.inv_iff, hT]
      constructor
      · rintro ⟨-, h2, h3⟩
        have ha : a = -(t * c) := by linear_combination h3
        subst ha
        have h : t * (c * (1 - c)) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h ht
        rcases mul_eq_zero.mp h with h | h
        · left; simp [h]
        · right
          have hc : c = 1 := by linear_combination -h
          simp [hc]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, ?_, ?_⟩ <;> ring
