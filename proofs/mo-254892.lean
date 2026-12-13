import OMAStatements.S_mo_254892
import Mathlib.Algebra.Module.Hom

open OMA.S_mo_254892

namespace OMA.P_mo_254892

open SkewMonoidAlgebra

variable (A G M : Type) [Ring A] [Group G] [MulSemiringAction G A] [AddCommGroup M]

abbrev Compatible :=
  { p : Module A M × DistribMulAction G M //
    ∀ (g : G) (a : A) (m : M),
      (letI := p.1; letI := p.2; g • (a • m)) =
        (letI := p.1; letI := p.2; (g • a) • (g • m)) }

theorem representation :
    Nonempty (Module (SkewMonoidAlgebra A G) M ≃ Compatible A G M) := by
  let restrict (q : Module (SkewMonoidAlgebra A G) M) : Compatible A G M := by
    letI := q
    refine ⟨⟨Module.compHom M (singleOneRingHom (k := A) (G := G)),
      DistribMulAction.compHom M (of A G)⟩, ?_⟩
    intro g a m
    change (single g (1 : A) : SkewMonoidAlgebra A G) •
        ((single 1 a : SkewMonoidAlgebra A G) • m) =
      (single 1 (g • a) : SkewMonoidAlgebra A G) •
        ((single g (1 : A) : SkewMonoidAlgebra A G) • m)
    rw [← mul_smul, ← mul_smul]
    simp
  let extendHom (p : Compatible A G M) : SkewMonoidAlgebra A G →+* AddMonoid.End M := by
    letI := p.val.1
    letI := p.val.2
    refine liftNCRingHom (Module.toAddMonoidEnd A M) (DistribMulAction.toAddMonoidEnd G M) ?_
    intro a g
    apply AddMonoidHom.ext
    intro m
    exact (p.property g a m).symm
  have extend_single (p : Compatible A G M) (g : G) (a : A) :
      extendHom p (single g a) =
        (letI := p.val.1; letI := p.val.2
         Module.toAddMonoidEnd A M a * DistribMulAction.toAddMonoidEnd G M g) := by
    letI := p.val.1
    letI := p.val.2
    exact liftNC_single (Module.toAddMonoidEnd A M).toAddMonoidHom
      (DistribMulAction.toAddMonoidEnd G M) g a
  let extend (p : Compatible A G M) : Module (SkewMonoidAlgebra A G) M :=
    Module.compHom M (extendHom p)
  refine ⟨⟨restrict, extend, ?_, ?_⟩⟩
  · intro q
    letI := q
    have h : extendHom (restrict q) = Module.toAddMonoidEnd (SkewMonoidAlgebra A G) M := by
      apply RingHom.coe_addMonoidHom_injective
      apply addHom_ext
      intro g a
      change extendHom (restrict q) (single g a) =
        Module.toAddMonoidEnd (SkewMonoidAlgebra A G) M (single g a)
      rw [extend_single]
      apply AddMonoidHom.ext
      intro m
      change (single 1 a : SkewMonoidAlgebra A G) •
          ((single g (1 : A) : SkewMonoidAlgebra A G) • m) =
        (single g a : SkewMonoidAlgebra A G) • m
      rw [← mul_smul]
      simp
    apply Module.ext'
    intro r m
    change extendHom (restrict q) r m = r • m
    rw [h]
    rfl
  · intro p
    letI := p.val.1
    letI := p.val.2
    apply Subtype.ext
    apply Prod.ext
    · apply Module.ext'
      intro a m
      change extendHom p (single 1 a) m = a • m
      rw [extend_single]
      change a • ((1 : G) • m) = a • m
      rw [one_smul]
    · ext g m
      change extendHom p (single g (1 : A)) m = g • m
      rw [extend_single]
      change (1 : A) • (g • m) = g • m
      rw [one_smul]

end OMA.P_mo_254892

theorem OMA.solution : type_of% @OMA.S_mo_254892.main := by
  intro A G M
  exact ⟨fun _ _ _ _ => SkewMonoidAlgebra.single_mul_single,
    OMA.P_mo_254892.representation A G M⟩
