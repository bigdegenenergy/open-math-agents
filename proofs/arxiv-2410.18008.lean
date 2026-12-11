import OMAStatements.S_arxiv_2410_18008

open OMA.S_arxiv_2410_18008

namespace OMA.P_arxiv_2410_18008

private theorem sum_indicator {s : ℕ} (K : Finset (Fin s)) :
    (∑ i : Fin s, if i ∈ K then (1 : ℤ) else 0) = (K.card : ℤ) := by
  have h : Finset.univ.filter (fun i => i ∈ K) = K := by
    ext i
    simp
  rw [Finset.sum_boole, h]

end OMA.P_arxiv_2410_18008

open OMA.P_arxiv_2410_18008

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18008.main := by
  intro n s hs I J t τ hI hJ hLinear
  have hSum :
      (∑ i : Fin s, multiplicity J τ i * multiplicity I t i) =
        (s : ℤ) * ((τ : ℤ) * t) + (τ : ℤ) * I.card + (t : ℤ) * J.card +
          ((I.card : ℤ) - (I \ J).card) := by
    calc
      _ = ∑ i : Fin s,
          ((τ : ℤ) * t + (τ : ℤ) * (if i ∈ I then 1 else 0) +
            (t : ℤ) * (if i ∈ J then 1 else 0) +
              ((if i ∈ I then 1 else 0) - (if i ∈ I \ J then 1 else 0))) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;>
          simp [OMA.S_arxiv_2410_18008.multiplicity, Finset.mem_sdiff, hi, hj] <;> ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [show (∑ _i : Fin s, (τ : ℤ) * t) = (s : ℤ) * ((τ : ℤ) * t) by
          simp [nsmul_eq_mul]]
        simp only [← Finset.mul_sum, sum_indicator]
  have hJz : (J.card : ℤ) = (n : ℤ) - 2 * (τ : ℤ) := by omega
  have hErr : ((s : ℤ) - n - 3) * (τ : ℤ) * t = 0 := by
    by_cases h : s < n + 3
    · simp [(hLinear h).1]
    · have heq : (s : ℤ) - n - 3 = 0 := by omega
      simp [heq]
  have hValue :
      negativeIntersection n I J t τ = (τ : ℤ) - t + 1 - ((I \ J).card : ℤ) := by
    unfold negativeIntersection
    rw [hSum, hJz]
    calc
      _ = (τ : ℤ) - t + 1 - ((I \ J).card : ℤ) +
          (((s : ℤ) - n - 3) * (τ : ℤ) * t) := by ring
      _ = _ := by rw [hErr, add_zero]
  refine ⟨hValue, ?_⟩
  rw [hValue]
  omega
