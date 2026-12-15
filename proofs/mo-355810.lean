import OMAStatements.S_mo_355810
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_355810

namespace OMA.P_mo_355810

theorem quotient_equiv (R : Type) [CommRing R] (a b u v : R)
    (h : u * a + v * b = 1) :
    Nonempty (((R × R) ⧸ Submodule.span R ({(a, b)} : Set (R × R))) ≃ₗ[R] R) := by
  let d : R × R →ₗ[R] R :=
    { toFun := fun p => a * p.2 - b * p.1
      map_add' := by
        intro p q
        change a * (p.2 + q.2) - b * (p.1 + q.1) =
          (a * p.2 - b * p.1) + (a * q.2 - b * q.1)
        ring
      map_smul' := by
        intro c p
        change a * (c * p.2) - b * (c * p.1) = c * (a * p.2 - b * p.1)
        ring }
  have hd : Function.Surjective d := by
    intro r
    refine ⟨(-v * r, u * r), ?_⟩
    change a * (u * r) - b * (-v * r) = r
    linear_combination r * h
  have hk : Submodule.span R ({(a, b)} : Set (R × R)) = LinearMap.ker d := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      change a * b - b * a = 0
      ring
    · rintro ⟨x, y⟩ hp
      change a * y - b * x = 0 at hp
      apply Submodule.mem_span_singleton.mpr
      refine ⟨u * x + v * y, Prod.ext ?_ ?_⟩
      · change (u * x + v * y) * a = x
        linear_combination x * h + v * hp
      · change (u * x + v * y) * b = y
        linear_combination y * h - u * hp
  rw [hk]
  exact ⟨d.quotKerEquivOfSurjective hd⟩

end OMA.P_mo_355810

theorem OMA.solution : type_of% @OMA.S_mo_355810.main := by
  intro k _ q f A ι I R π h
  have hm : (1 : A) ∈ Ideal.span
      ({ι f, ι (MvPolynomial.pderiv 0 f), ι (MvPolynomial.pderiv 1 f)} : Set A) := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨c, z, hz, hc⟩ := Ideal.mem_span_insert.mp hm
  obtain ⟨u, w, hw, hu⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hw
  have hf : Ideal.Quotient.mk I (ι f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [← hv] at hu
  rw [hu] at hc
  have hr := congrArg (Ideal.Quotient.mk I) hc
  simp only [map_one, map_add, map_mul, hf, mul_zero, zero_add] at hr
  exact OMA.P_mo_355810.quotient_equiv R _ _ _ _ hr.symm
