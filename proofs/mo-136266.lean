import OMAStatements.S_mo_136266
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_136266

theorem OMA.solution : type_of% @OMA.S_mo_136266.main := by
  constructor
  · intro K V _ _ _
    infer_instance
  · intro K _
    constructor
    · intro f
      refine ⟨fun n => (f n)⁻¹, ?_⟩
      funext n
      change f n * (f n)⁻¹ * f n = f n
      by_cases h : f n = 0
      · simp [h]
      · simp [h]
    · rintro ⟨s, hs⟩
      let q := (finSuppIdeal K).mkQ
      have hs₁ : q (s (q 1)) = q 1 :=
        DFunLike.congr_fun hs (q 1)
      have hz : s (q 1) = 0 := by
        funext n
        let e : ℕ → K := fun m => if m = n then 1 else 0
        have he : e ∈ finSuppIdeal K := by
          change (Function.support e).Finite
          refine (Set.finite_singleton n).subset ?_
          intro m hm
          by_contra h
          have hmn : m ≠ n := by simpa using h
          exact hm (if_neg hmn)
        have hqe : q e = 0 := (Submodule.Quotient.mk_eq_zero _).mpr he
        have hsmul : e • q 1 = 0 := by
          rw [← q.map_smul, smul_eq_mul, mul_one, hqe]
        have hzero : e • s (q 1) = 0 := by
          rw [← s.map_smul, hsmul, map_zero]
        have hn := congrFun hzero n
        change e n * s (q 1) n = 0 at hn
        simpa [e] using hn
      rw [hz, map_zero] at hs₁
      have hone : (1 : ℕ → K) ∈ finSuppIdeal K :=
        (Submodule.Quotient.mk_eq_zero _).mp hs₁.symm
      change (Function.support (1 : ℕ → K)).Finite at hone
      apply Set.infinite_univ (α := ℕ)
      refine hone.subset ?_
      intro n _
      exact one_ne_zero
