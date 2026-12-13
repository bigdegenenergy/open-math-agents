import OMAStatements.S_mo_267776
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Maps

open OMA.S_mo_267776
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_267776.main := by
  intro G R _ _ _ _ ρ F hF
  classical
  have preserve (g : G) (p : R) (hp : p ∈ Ideal.span F) :
      ρ g p ∈ Ideal.span F := by
    have hle : Ideal.span F ≤ (Ideal.span F).comap (ρ g).toRingHom :=
      Ideal.span_le.mpr fun f hf => Ideal.subset_span (hF g f hf)
    exact hle hp
  have invariant (p : R) (g : G) : ρ g (reynolds ρ p) = reynolds ρ p := by
    rw [reynolds, map_smul, map_sum]
    congr 1
    calc
      (∑ h : G, ρ g (ρ h p)) = ∑ h : G, ρ ((Equiv.mulLeft g) h) p := by
        apply Finset.sum_congr rfl
        intro h _
        change ρ g (ρ h p) = ρ (g * h) p
        rw [map_mul, AlgEquiv.mul_apply]
      _ = ∑ h : G, ρ h p := Equiv.sum_comp (Equiv.mulLeft g) (fun h => ρ h p)
  have fixed (p : R) (hp : ∀ g : G, ρ g p = p) : reynolds ρ p = p := by
    have hn : (Fintype.card G : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [reynolds, hp, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]
  refine ⟨preserve, invariant, fixed, ?_, ?_⟩
  · intro p
    exact fixed (reynolds ρ p) (invariant p)
  · intro p hp
    rw [reynolds, Algebra.smul_def]
    exact (Ideal.span F).mul_mem_left _ ((Ideal.span F).sum_mem fun g _ => preserve g p hp)
