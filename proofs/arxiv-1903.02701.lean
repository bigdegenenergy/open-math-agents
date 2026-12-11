import OMAStatements.S_arxiv_1903_02701

open OMA.S_arxiv_1903_02701
open scoped BigOperators ComplexConjugate

namespace OMA.P_arxiv_1903_02701

theorem outer_defect {n : ℕ} (R : Tensor n) (X Y : Fin n → ℂ) :
    cqb R (Matrix.vecMulVec X Y) = bisectionalDefect R X Y := by
  have hRicci :
      (∑ i, ∑ j, ∑ k, ricci R j k * (X i * Y j) * conj (X i * Y k)) =
        (↑(∑ i, Complex.normSq (X i)) : ℂ) *
          (∑ j, ∑ k, ricci R j k * Y j * conj (Y k)) := by
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Finset.mul_sum, ← Complex.mul_conj, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hCurv :
      (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * (X i * Y k) * conj (X j * Y l)) =
        (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * X i * conj (X j) * Y k * conj (Y l)) := by
    simp only [map_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp only [cqb, bisectionalDefect, Matrix.vecMulVec_apply, hRicci, hCurv,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem outer_ne_zero {n : ℕ} {X Y : Fin n → ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    Matrix.vecMulVec X Y ≠ 0 := by
  classical
  have hx : ∃ i, X i ≠ 0 := not_forall.mp (fun h => hX (funext h))
  have hy : ∃ j, Y j ≠ 0 := not_forall.mp (fun h => hY (funext h))
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  intro h
  have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) h
  exact (mul_ne_zero hi hj) (by simpa only [Matrix.vecMulVec_apply, Matrix.zero_apply] using hij)

end OMA.P_arxiv_1903_02701

open OMA.P_arxiv_1903_02701

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_02701.main := by
  intro n R
  constructor
  · constructor
    · intro h X Y
      rw [← outer_defect]
      exact h _ ⟨X, Y, rfl⟩
    · intro h A hA
      obtain ⟨X, Y, rfl⟩ := hA
      rw [outer_defect]
      exact h X Y
  · intro h X Y hX hY
    rw [← outer_defect]
    exact h _ ⟨X, Y, rfl⟩ (outer_ne_zero hX hY)
