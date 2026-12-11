import OMAStatements.S_arxiv_1810_09760

open OMA.S_arxiv_1810_09760
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09760.main := by
  intro n R H u h j k
  have hs : (∑ i, R j i i k) = ∑ i, R i j k i :=
    Finset.sum_congr rfl (fun i _ => h i j k)
  refine ⟨?_, ?_, ?_⟩
  · unfold ricci liCurvature
    simp [Finset.sum_sub_distrib, metric, mul_ite]
    ring
  · unfold ricci wyCurvature
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, metric, mul_ite]
    ring
  · unfold ricci wyCurvature
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    by_cases hjk : j = k <;> simp [metric, mul_ite, hjk] <;> ring
