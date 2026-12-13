import OMAStatements.S_mo_338656
import Mathlib.RingTheory.Ideal.Maps

open OMA.S_mo_338656

theorem OMA.solution : type_of% @OMA.S_mo_338656.main := by
  intro G R _ _ _
  have invariant (g : G) (r : R) :
      Ideal.Quotient.mk (coinvariantIdeal G R) (g • r) =
        Ideal.Quotient.mk (coinvariantIdeal G R) r := by
    symm
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span ⟨g, r, rfl⟩
  refine ⟨invariant, ?_⟩
  intro S _ φ
  constructor
  · intro h
    have hker : coinvariantIdeal G R ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨g, r, rfl⟩
      exact RingHom.mem_ker.mpr (by rw [map_sub, h g r, sub_self])
    have hzero (a : R) (ha : a ∈ coinvariantIdeal G R) : φ a = 0 :=
      RingHom.mem_ker.mp (hker ha)
    refine ⟨Ideal.Quotient.lift _ φ hzero, Ideal.Quotient.lift_comp_mk _ φ hzero, ?_⟩
    intro χ hχ
    exact Ideal.Quotient.ringHom_ext (hχ.trans (Ideal.Quotient.lift_comp_mk _ φ hzero).symm)
  · rintro ⟨ψ, hψ, _⟩ g r
    rw [← hψ]
    exact congrArg (fun x => ψ x) (invariant g r)
