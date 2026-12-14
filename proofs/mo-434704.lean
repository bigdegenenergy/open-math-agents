import OMAStatements.S_mo_434704

open OMA.S_mo_434704

namespace OMA.P_mo_434704

lemma pow_entry (R : Type) [Ring R] (n k : ℕ) (i j : Fin n) :
    ((subregularJordan R n) ^ (k + 1)) i j =
      if i.val + (k + 1) = j.val ∧ j.val < n - 1 then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.zero_add, pow_one, subregularJordan, Matrix.of_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [subregularJordan, Matrix.of_apply]
    by_cases h : i.val + (k + 1 + 1) = j.val ∧ j.val < n - 1
    · let t : Fin n := ⟨i.val + (k + 1), by have := j.isLt; omega⟩
      have ht₁ : i.val + (k + 1) = t.val ∧ t.val < n - 1 := by
        dsimp [t]
        omega
      have ht₂ : t.val + 1 = j.val ∧ j.val < n - 1 := by
        dsimp [t]
        omega
      rw [if_pos h, Finset.sum_eq_single t]
      · simp [ht₁, ht₂]
      · intro u _ hut
        have hu : ¬ (i.val + (k + 1) = u.val ∧ u.val < n - 1) := by
          intro hu
          exact hut (Fin.ext hu.1.symm)
        simp [hu]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : i.val + (k + 1) = u.val ∧ u.val < n - 1
      · have hu' : ¬ (u.val + 1 = j.val ∧ j.val < n - 1) := by
          intro hu'
          apply h
          omega
        simp [hu, hu']
      · simp [hu]

end OMA.P_mo_434704

open OMA.P_mo_434704

theorem OMA.solution : type_of% @OMA.S_mo_434704.main := by
  intro R _ _ n hn
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    have hk : n - 1 = (n - 2) + 1 := by omega
    have h : ¬ (i.val + ((n - 2) + 1) = j.val ∧ j.val < n - 1) := by omega
    calc
      ((subregularJordan R n) ^ (n - 1)) i j =
          ((subregularJordan R n) ^ ((n - 2) + 1)) i j :=
        congrArg (fun m : ℕ => ((subregularJordan R n) ^ m) i j) hk
      _ = (0 : Matrix (Fin n) (Fin n) R) i j := by rw [pow_entry, if_neg h, Matrix.zero_apply]
  · unfold Matrix.trace Matrix.diag
    apply Finset.sum_eq_zero
    intro i _
    have h : ¬ (i.val + 1 = i.val ∧ i.val < n - 1) := by omega
    simp [subregularJordan, h]
  · intro hn' heq
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨n - 2, by omega⟩
    have hk : n - 2 = (n - 3) + 1 := by omega
    have h : i.val + ((n - 3) + 1) = j.val ∧ j.val < n - 1 := by
      dsimp [i, j]
      omega
    have hz : ((subregularJordan R n) ^ ((n - 3) + 1)) i j = 0 := by
      rw [← hk, heq, Matrix.zero_apply]
    rw [pow_entry, if_pos h] at hz
    exact one_ne_zero hz
