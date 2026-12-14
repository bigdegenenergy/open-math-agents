import OMAStatements.S_arxiv_2509_15018

open OMA.S_arxiv_2509_15018

namespace OMA.P_arxiv_2509_15018

lemma h_odd : homogeneous true h := by
  simp [homogeneous, signed, sigma, h]

end OMA.P_arxiv_2509_15018

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_15018.main) := by
  rintro ⟨d, _, _, _, _, graded⟩
  have hne : h ≠ 0 := by simp [h]
  have he : h * h = -(h * h) :=
    graded true true h h OMA.P_arxiv_2509_15018.h_odd OMA.P_arxiv_2509_15018.h_odd
  have hz : (2 : A) * (h * h) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he
  exact (mul_ne_zero (by norm_num) (mul_ne_zero hne hne)) hz
