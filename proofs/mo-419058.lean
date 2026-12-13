import OMAStatements.S_mo_419058
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Degree.Domain

open OMA.S_mo_419058 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419058.main) := by
  intro h
  obtain ⟨e⟩ := h ℚ
  let g : Polynomial (Polynomial ℚ) := (e 1).val
  have hg : (g.eval 0).eval 0 = 0 := (e 1).property
  have hd (p : originIdeal ℚ) : g ∣ p.val := by
    obtain ⟨q, hq⟩ := e.surjective p
    refine ⟨q, ?_⟩
    have hm := congrArg Subtype.val (e.map_smul q (1 : Polynomial (Polynomial ℚ)))
    change (e (q * 1)).val = q * g at hm
    rw [mul_one, hq, mul_comm] at hm
    exact hm
  have hCX : (C (X : Polynomial ℚ) : Polynomial (Polynomial ℚ)) ∈ originIdeal ℚ := by
    change ((C (X : Polynomial ℚ)).eval 0).eval 0 = 0
    simp
  have hX : (X : Polynomial (Polynomial ℚ)) ∈ originIdeal ℚ := by
    change ((X : Polynomial (Polynomial ℚ)).eval 0).eval 0 = 0
    simp
  have hdeg : g.natDegree = 0 := by
    have hle := natDegree_le_of_dvd (hd ⟨_, hCX⟩) (C_ne_zero.mpr X_ne_zero)
    change g.natDegree ≤ (C (X : Polynomial ℚ)).natDegree at hle
    simpa using hle
  have hconst : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hzero : (g.coeff 0).eval 0 = 0 := by
    rw [hconst, eval_C] at hg
    exact hg
  obtain ⟨q, hq⟩ := hd ⟨_, hX⟩
  change X = g * q at hq
  rw [hconst] at hq
  have hc := congrArg (fun p : Polynomial (Polynomial ℚ) => p.coeff 1) hq
  have he : (1 : Polynomial ℚ) = g.coeff 0 * q.coeff 1 := by
    simpa only [coeff_X_one, coeff_C_mul] using hc
  have hz := congrArg (fun p : Polynomial ℚ => p.eval 0) he
  simpa [eval_mul, hzero] using hz
