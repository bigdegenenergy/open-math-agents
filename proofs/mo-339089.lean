import OMAStatements.S_mo_339089
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.Algebra.SeparationQuotient.Basic

open OMA.S_mo_339089

theorem OMA.solution : type_of% @OMA.S_mo_339089.main := by
  intro E _ _
  refine ⟨SeparationQuotient.norm_mk, fun _ => norm_eq_zero, ?_, ?_, ?_⟩
  · intro x y
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
  · exact isClosed_eq continuous_norm continuous_const
  · intro F _ _ f C _ hbound
    let fc := f.mkContinuous C hbound
    have hsep (x y : E) (hxy : Inseparable x y) : fc x = fc y :=
      (hxy.map fc.continuous).eq
    let g := (SeparationQuotient.liftCLM fc hsep).toLinearMap
    have hg (x : E) : g (SeparationQuotient.mk x) = f x := rfl
    refine ⟨g, ⟨hg, ?_⟩, ?_⟩
    · intro q
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
      rw [hg, SeparationQuotient.norm_mk]
      exact hbound x
    · intro g' hg'
      ext q
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
      exact (hg'.1 x).trans (hg x).symm
