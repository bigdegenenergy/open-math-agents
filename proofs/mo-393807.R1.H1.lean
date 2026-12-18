import OMAReductions.R_mo_393807_R1

/- Credit: @bigdegenenergy -/

open OMA.S_mo_393807 (IsInput outputMat)
open scoped BigOperators

namespace OMA.Mo393807Finite

-- Row zero pairs complementary bit strings. Each other row pairs strings
-- differing in its corresponding bit, from least to most significant.
private def col : Fin 4 → Fin 8 → Fin 4 :=
  ![![0, 1, 2, 3, 3, 2, 1, 0],
    ![0, 0, 1, 1, 2, 2, 3, 3],
    ![0, 1, 0, 1, 2, 3, 2, 3],
    ![0, 1, 2, 3, 0, 1, 2, 3]]

-- Row zero has constant sign, and each other row's sign records one bit.
-- Use the same signs as the coefficients of the sums.
private def bitSign : Fin 4 → Fin 8 → Bool :=
  ![![false, false, false, false, false, false, false, false],
    ![false, true, false, true, false, true, false, true],
    ![false, false, true, true, false, false, true, true],
    ![false, false, false, false, true, true, true, true]]

private def sgn (i : Fin 4) (t : Fin 8) : ℤ :=
  if bitSign i t then -1 else 1

private def entry (t : Fin 8) (r j : Fin 4) : ℤ :=
  if j = col r t then sgn r t else 0

private theorem table_identity (i r j : Fin 4) :
    (∑ t : Fin 8, sgn i t * entry t r j) = if r = i then 2 else 0 := by
  fin_cases i <;> fin_cases r <;> fin_cases j <;> decide

private noncomputable def gen {n : ℕ} (h : n ≤ 4) (t : Fin 8) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r j => (entry t (Fin.castLE h r) (Fin.castLE h j) : ℝ)

private theorem gen_input {n : ℕ} (h : n ≤ 4) (t : Fin 8) : IsInput (gen h t) := by
  constructor
  · intro r j
    change ((entry t (Fin.castLE h r) (Fin.castLE h j) : ℤ) : ℝ) = -1 ∨ _
    by_cases a : Fin.castLE h j = col (Fin.castLE h r) t
    · cases b : bitSign (Fin.castLE h r) t <;> simp [gen, entry, a, sgn, b]
    · simp [gen, entry, a]
  · intro r j j' hj hj'
    have a : Fin.castLE h j = col (Fin.castLE h r) t := by
      by_contra q
      exact hj (by simp [gen, entry, q])
    have b : Fin.castLE h j' = col (Fin.castLE h r) t := by
      by_contra q
      exact hj' (by simp [gen, entry, q])
    exact Fin.ext (congrArg (@Fin.val 4) (a.trans b.symm))

private theorem output_sum {n : ℕ} (h : n ≤ 4) (i : Fin n) :
    (∑ t : Fin 8, (sgn (Fin.castLE h i) t : ℝ) • gen h t) =
      (2 : ℝ) • outputMat i := by
  ext r j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gen, Matrix.of_apply,
    outputMat]
  have hh := congrArg (fun x : ℤ => (x : ℝ))
    (table_identity (Fin.castLE h i) (Fin.castLE h r) (Fin.castLE h j))
  push_cast at hh
  by_cases e : r = i
  · subst r
    simpa using hh
  · have ne : Fin.castLE h r ≠ Fin.castLE h i :=
      fun eq => e (Fin.ext (congrArg (@Fin.val 4) eq))
    simpa [e, ne] using hh

private theorem span_output {n : ℕ} (h : n ≤ 4) (i : Fin n) :
    outputMat i ∈ Submodule.span ℝ (Set.range (gen h)) := by
  let S := Submodule.span ℝ (Set.range (gen h))
  have hs : (∑ t : Fin 8, (sgn (Fin.castLE h i) t : ℝ) • gen h t) ∈ S := by
    apply Submodule.sum_mem
    intro t _
    exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self t))
  rw [output_sum h i] at hs
  have hh := S.smul_mem (2 : ℝ)⁻¹ hs
  simpa [smul_smul] using hh

end OMA.Mo393807Finite

open OMA.Mo393807Finite in
theorem OMA.solution : OMA.R_mo_393807_R1.H1 := by
  intro n _ h
  exact ⟨gen h, gen_input h, span_output h⟩
