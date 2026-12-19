import OMAStatements.S_mo_363469

open OMA.S_mo_363469

theorem OMA.solution : type_of% @OMA.S_mo_363469.main := by
  refine ⟨2, 2, by decide, by decide, ?_, ?_, ?_⟩
  · unfold cone
    exact isConnected_range (continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply i).comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd))
  · intro t p q hpq hsum
    unfold lineDim
    split_ifs <;> try simp <;> exfalso <;> omega
  · intro h
    let v : ℕ → ℕ → ℂ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
    have hv : homogeneous 2 2 (0 + 1) v := by
      intro i j hij
      by_cases he : i = 1 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := he
        decide
      · exact (hij (if_neg he)).elim
    obtain ⟨u, _, hu⟩ := h.1 0 (by decide) v hv
    have h10 := congrFun (congrFun hu 1) 0
    have h01 := congrFun (congrFun hu 0) 1
    norm_num [eulerCup, v] at h10 h01
    rw [h10] at h01
    norm_num at h01
