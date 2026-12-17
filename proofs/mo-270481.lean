import OMAStatements.S_mo_270481

open OMA.S_mo_270481
open Polynomial

namespace OMA.P_mo_270481

lemma finite_inverse_locus (K : Type) [Field K] (p : ℕ) [CharP K p]
    (A B : K[X]) :
    {x : K | B.eval (x ^ p) ≠ 0 ∧ A.eval (x ^ p) = x * B.eval (x ^ p)}.Finite := by
  let T : K[X] := X ^ p
  let P : K[X] := A.comp T - X * B.comp T
  have hT : derivative T = 0 := by
    simp [T, derivative_X_pow, CharP.cast_eq_zero K p]
  have hd (Q : K[X]) : derivative (Q.comp T) = 0 := by
    rw [derivative_comp, hT, zero_mul]
  have hder : derivative P = -(B.comp T) := by
    simp [P, derivative_sub, derivative_mul, hd]
  by_cases hP : P = 0
  · have hB : B.comp T = 0 := by
      rw [hP, derivative_zero] at hder
      simpa using hder.symm
    refine Set.finite_empty.subset ?_
    intro x hx
    have hxB : B.eval (x ^ p) ≠ 0 := hx.1
    apply False.elim
    apply hxB
    simpa [T, eval_comp, eval_pow] using congrArg (eval x) hB
  · refine (finite_setOfPred_isRoot hP).subset ?_
    intro x hx
    change P.eval x = 0
    have hxA : A.eval (x ^ p) = x * B.eval (x ^ p) := hx.2
    simp [P, T, eval_comp, eval_pow, hxA]

end OMA.P_mo_270481

theorem OMA.solution : type_of% @OMA.S_mo_270481.main := by
  classical
  intro K _ _ p _ _
  refine ⟨⟨bijective_frobenius K p, OMA.P_mo_270481.finite_inverse_locus K p, ?_⟩, ?_⟩
  · intro n A B
    let S (i : Fin n) : Set K :=
      {x | (B i).eval (x ^ p) ≠ 0 ∧ (A i).eval (x ^ p) = x * (B i).eval (x ^ p)}
    have hS : (⋃ i, S i).Finite :=
      Set.finite_iUnion fun i => OMA.P_mo_270481.finite_inverse_locus K p (A i) (B i)
    obtain ⟨x, hx⟩ := hS.exists_notMem
    refine ⟨x, fun i => ?_⟩
    by_cases hB : (B i).eval (x ^ p) = 0
    · exact Or.inl hB
    · exact Or.inr fun hA => hx (Set.mem_iUnion.mpr ⟨i, hB, hA⟩)
  · intro hK
    obtain ⟨c, hc⟩ := exists_surjective_nat K
    refine ⟨c, fun a => ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hc (a 0)
      exact ⟨i, hi.symm⟩
    · intro s
      obtain ⟨x, hx⟩ := (s.image c).exists_notMem
      refine ⟨fun _ => x, fun i hi h => hx ?_⟩
      change x = c i at h
      rw [h]
      exact Finset.mem_image_of_mem c hi
    · refine ⟨fun _ => RatFunc.X, fun i hi => ?_⟩
      apply Polynomial.X_ne_C (c i)
      apply RatFunc.algebraMap_injective K
      simpa only [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using hi
