import OMAStatements.S_mo_260679

open OMA.S_mo_260679

namespace OMA.P_mo_260679

universe u

lemma transfer (R M N : Type u) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsSimpleModule R M]
    (F : M →ₗ[R] N) (hs : Function.Surjective F) (hn : F ≠ 0) :
    IsSimpleModule R N := by
  have hi : Function.Injective F := LinearMap.injective_of_ne_zero hn
  exact IsSimpleModule.congr (LinearEquiv.ofBijective F ⟨hi, hs⟩).symm

lemma quotient_simple (k : Type u) [Field k] (a : ℕ) (b : ℤ) (I : Irrep k)
    (hq : IsIrrepQuotient k (weylRep k a b) I) :
    IsSimpleModule (MonoidAlgebra k (GL (Fin 2) k)) (weylRep k a b).asModule := by
  letI := I.addCommGroup
  letI := I.module
  letI : IsSimpleModule (MonoidAlgebra k (GL (Fin 2) k)) I.rep.asModule := I.simple
  change IsQuotient k (weylRep k a b) I.rep at hq
  obtain ⟨f, hf, hs⟩ := hq
  let F : I.rep.asModule →ₗ[MonoidAlgebra k (GL (Fin 2) k)] (weylRep k a b).asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule I.rep (weylRep k a b)
    (f.intertwiningMap_of_isIntertwiningMap I.rep (weylRep k a b) hf)
  have hsurj : Function.Surjective F := hs
  let x : (weylRep k a b).asModule :=
    ⟨MvPolynomial.X (0 : Fin 2) ^ a, MvPolynomial.isHomogeneous_X_pow _ _⟩
  have hx : x ≠ 0 := by
    intro h
    have he := congrArg Subtype.val h
    exact (pow_ne_zero _ (MvPolynomial.X_ne_zero (0 : Fin 2))) he
  have hn : F ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := hsurj x
    rw [h, LinearMap.zero_apply] at hv
    exact hx hv.symm
  exact transfer (MonoidAlgebra k (GL (Fin 2) k)) I.rep.asModule (weylRep k a b).asModule F hsurj hn

end OMA.P_mo_260679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260679.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨L, hq, _, _⟩, hs⟩ :=
    @h (AlgebraicClosure (ULift (ZMod 2))) inferInstance 2 inferInstance inferInstance inferInstance
  have hsimple := OMA.P_mo_260679.quotient_simple _ 2 0 (L (2, 0)) (hq (2, 0))
  exact (Nat.lt_irrefl 2) ((hs 2 0).mp hsimple)
