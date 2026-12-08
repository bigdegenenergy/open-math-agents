import OMAStatements.S_arxiv_1902_10749
import Mathlib

open OMA.S_arxiv_1902_10749

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10749.main := by
  intro a s ha hs
  have hnon : 0 ≤ a * s - 2 := by
    have h := (div_le_iff₀ ha).mp hs
    linarith [mul_comm s a]
  have hsq := Real.sq_sqrt Real.pi_nonneg
  have hroot := Real.sqrt_nonneg Real.pi
  have hid : a * (perim a s - a * area a s) =
      Real.pi - (a * s - 2)^2 := by
    unfold perim area
    field_simp [ne_of_gt ha]
    <;> ring
  have hf : perim a s = a * area a s ↔ s = (2 + Real.sqrt Real.pi) / a := by
    constructor
    · intro h
      rw [h, sub_self, mul_zero] at hid
      have heq : (a * s - 2)^2 = (Real.sqrt Real.pi)^2 := by linarith
      have he : a * s - 2 = Real.sqrt Real.pi := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hh | hh
        · exact hh
        · linarith
      apply (eq_div_iff (ne_of_gt ha)).2
      linarith [mul_comm s a]
    · intro h
      have he := (eq_div_iff (ne_of_gt ha)).1 h
      have ht : a * s - 2 = Real.sqrt Real.pi := by
        linarith [mul_comm s a]
      rw [ht, hsq, sub_self] at hid
      rcases mul_eq_zero.mp hid with hz | hz
      · exact (ne_of_gt ha hz).elim
      · exact sub_eq_zero.mp hz
  refine ⟨hf, ?_⟩
  intro h
  rw [hf.mp h]
  ring
