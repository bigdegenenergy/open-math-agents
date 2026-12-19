import OMAStatements.S_mo_138146

open CategoryTheory Limits
open scoped ZeroObject
open OMA.S_mo_138146

namespace OMA.P_mo_138146

lemma two_mem : (2 : ℤ) ∈ relationIdeal :=
  Ideal.subset_span (Set.mem_singleton 2)

lemma quotient_condition : evalZero ≫ quotientMap = evalTwo ≫ quotientMap := by
  apply CommAlgCat.hom_ext
  apply Polynomial.algHom_ext
  change (Ideal.Quotient.mkₐ ℤ relationIdeal) (Polynomial.aeval (0 : ℤ) Polynomial.X) =
    (Ideal.Quotient.mkₐ ℤ relationIdeal) (Polynomial.aeval (2 : ℤ) Polynomial.X)
  rw [Polynomial.aeval_X, Polynomial.aeval_X, map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem.mpr two_mem).symm

noncomputable def quotient_isColimit :
    IsColimit (Cofork.ofπ quotientMap quotient_condition) := by
  apply Cofork.IsColimit.mk'
  intro s
  have htwo : s.π.hom (2 : ℤ) = 0 := by
    have h := DFunLike.congr_fun (congrArg (fun k => k.hom) s.condition) Polynomial.X
    simpa [evalZero, evalTwo] using h.symm
  have hk : ∀ a : ℤ, a ∈ relationIdeal → s.π.hom a = 0 := by
    have hle : relationIdeal ≤ RingHom.ker s.π.hom.toRingHom := by
      apply Ideal.span_le.mpr
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact RingHom.mem_ker.mpr htwo
    exact fun a ha => hle ha
  let lift := Ideal.Quotient.liftₐ relationIdeal s.π.hom hk
  have hfac : quotientMap ≫ CommAlgCat.ofHom lift = s.π :=
    CommAlgCat.hom_ext (Ideal.Quotient.liftₐ_comp relationIdeal s.π.hom hk)
  refine ⟨CommAlgCat.ofHom lift, hfac, ?_⟩
  intro m hm
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℤ relationIdeal x
  exact DFunLike.congr_fun (congrArg (fun k => k.hom) (hm.trans hfac.symm)) a

lemma conormal_not_subsingleton : ¬ Subsingleton relationIdeal.Cotangent := by
  intro h
  have he := h.elim (relationIdeal.toCotangent ⟨2, two_mem⟩) 0
  have hm : (2 : ℤ) ∈ relationIdeal ^ 2 :=
    (Ideal.toCotangent_eq_zero _ _).mp he
  rw [relationIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
  norm_num at hm

noncomputable local instance : HasDerivedCategory (ModuleCat.{0} QuotientRing) :=
  HasDerivedCategory.standard _

lemma quotient_complex_not_zero : ¬ IsZero quotientComplex := by
  intro hz
  let M := ModuleCat.of QuotientRing relationIdeal.Cotangent
  let F := DerivedCategory.homologyFunctor (ModuleCat.{0} QuotientRing) (-1)
  let e : F.obj quotientComplex ≅ M :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).app M
  exact conormal_not_subsingleton
    (ModuleCat.isZero_iff_subsingleton.mp (e.isZero_iff.mp (F.map_isZero hz)))

end OMA.P_mo_138146

theorem OMA.solution : type_of% @OMA.S_mo_138146.main := by
  open OMA.P_mo_138146 in
  refine ⟨quotient_condition, ⟨quotient_isColimit⟩, ?_⟩
  rintro ⟨hc⟩
  apply OMA.P_mo_138146.quotient_complex_not_zero
  apply (IsZero.iff_id_eq_zero _).mpr
  exact Cofork.IsColimit.hom_ext hc (by simp)
