import OMAStatements.S_mo_255704

open OMA.S_mo_255704

theorem OMA.solution : type_of% @OMA.S_mo_255704.main := by
  classical
  intro H _ _ p hp
  constructor
  · intro n t v ht hv s
    have value_bound (k : Fin n) : ‖v k‖ ≤ 1 := by
      have hpow : ‖v k‖ ^ p ≤ 1 :=
        (Finset.single_le_sum
          (f := fun j : Fin n => ‖v j‖ ^ p)
          (fun j _ => Real.rpow_nonneg (norm_nonneg (v j)) p)
          (Finset.mem_univ k)).trans hv
      by_contra! h
      exact (not_lt_of_ge hpow) (Real.one_lt_rpow h (zero_lt_one.trans_le hp))
    unfold upAtom
    by_cases h : ∃ k : Fin n, s ∈ Set.Ico (t k.castSucc) (t k.succ)
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k, Set.indicator_of_mem hk]
      · exact value_bound k
      · intro j _ hjk
        apply Set.indicator_of_notMem
        intro hj
        rcases lt_or_gt_of_ne hjk with hjk | hkj
        · have hend := ht.monotone (Fin.succ_le_castSucc_iff.mpr hjk)
          exact (not_lt_of_ge (hend.trans hk.1)) hj.2
        · have hend := ht.monotone (Fin.succ_le_castSucc_iff.mpr hkj)
          exact (not_lt_of_ge (hend.trans hj.1)) hk.2
      · simp
    · have hzero :
          (∑ k : Fin n, Set.indicator (Set.Ico (t k.castSucc) (t k.succ))
            (fun _ => v k) s) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        exact Set.indicator_of_notMem (fun hk => h ⟨k, hk⟩) _
      rw [hzero, norm_zero]
      exact zero_le_one
  · intro m c a ha s
    calc
      ‖∑ j : Fin m, c j • a j s‖ ≤ ∑ j : Fin m, ‖c j • a j s‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ‖c j‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (ha j s)
