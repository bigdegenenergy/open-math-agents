import OMAStatements.S_mo_365136

open OMA.S_mo_365136
open MulOpposite

namespace OMA.P_mo_365136

variable {k G : Type*} [CommRing k] [Group G]

lemma involutive (F : MonoidAlgebra k G →ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ)
    (hs : ∀ (g : G) (c : k),
      F (MonoidAlgebra.single g c) = op (MonoidAlgebra.single g⁻¹ c))
    (x : MonoidAlgebra k G) : unop (F (unop (F x))) = x := by
  refine MonoidAlgebra.induction_on
    (motive := fun y => unop (F (unop (F y))) = y) x ?_ ?_ ?_
  · intro g
    simp only [MonoidAlgebra.of_apply, hs, unop_op, inv_inv]
  · intro y z hy hz
    simp only [map_add, unop_add, hy, hz]
  · intro r y hy
    simp only [map_smul, unop_smul, hy]

end OMA.P_mo_365136

theorem OMA.solution : type_of% @OMA.S_mo_365136.main := by
  intro k G _ _
  let A := MonoidAlgebra k G
  let f : G →* Aᵐᵒᵖ :=
    { toFun := fun g => op (MonoidAlgebra.single g⁻¹ 1)
      map_one' := by simp [A, MonoidAlgebra.one_def]
      map_mul' := by
        intro g h
        apply unop_injective
        simp [A, mul_inv_rev] }
  let F : A →ₐ[k] Aᵐᵒᵖ := MonoidAlgebra.lift k Aᵐᵒᵖ G f
  have hs (g : G) (c : k) :
      F (MonoidAlgebra.single g c) = op (MonoidAlgebra.single g⁻¹ c) := by
    apply unop_injective
    simp [F, f, A, MonoidAlgebra.lift_single]
  have hi : ∀ x : A, unop (F (unop (F x))) = x :=
    OMA.P_mo_365136.involutive F hs
  have hb : Function.Bijective F := by
    constructor
    · intro x y h
      exact (hi x).symm.trans ((congrArg (fun a => unop (F (unop a))) h).trans (hi y))
    · intro a
      refine ⟨unop (F (unop a)), unop_injective ?_⟩
      exact hi (unop a)
  let e := AlgEquiv.ofBijective F hb
  refine ⟨e, ?_, ?_⟩
  · intro g c
    simpa only [e, AlgEquiv.ofBijective_apply] using hs g c
  · intro x
    simpa only [e, AlgEquiv.ofBijective_apply] using hi x
