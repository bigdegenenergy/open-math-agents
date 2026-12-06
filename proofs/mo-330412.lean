import OMAStatements.S_mo_330412

open OMA.S_mo_330412

theorem OMA.solution : type_of% @OMA.S_mo_330412.main := by
  rintro n hn h2 ⟨A, hA⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let γ : ℝ → Fin n → ℝ := fun t i =>
    if i = i0 then Real.cos t else if i = i1 then Real.sin t else 0
  have hγc : Continuous γ := by
    apply continuous_pi
    intro i
    simp only [γ]
    split_ifs <;> fun_prop
  have hAc : Continuous A := LinearMap.continuous_of_finiteDimensional A
  let f : ℝ → ℝ := fun t => (A (γ t)).det
  have hfc : Continuous f := by
    show Continuous fun t => (A (γ t)).det
    exact (hAc.comp hγc).matrix_det
  have hneg : γ Real.pi = -γ 0 := by
    funext i
    simp only [γ, Pi.neg_apply]
    split_ifs <;> simp
  have hfpi : f Real.pi = -f 0 := by
    show (A (γ Real.pi)).det = -(A (γ 0)).det
    rw [hneg, map_neg, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow]
    ring
  have hmem : (0:ℝ) ∈ Set.uIcc (f 0) (f Real.pi) := by
    rw [hfpi, Set.mem_uIcc]
    rcases le_total (f 0) 0 with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hfc.continuousOn hmem
  have key := hA (γ t)
  have ht' : (A (γ t)).det = 0 := ht
  rw [ht'] at key
  have hs : ∑ i : Fin n, (γ t i) ^ 2 = 0 := by
    have hp : (∑ i : Fin n, (γ t i) ^ 2) ^ n = 0 := by
      rw [← key]; norm_num
    exact (pow_eq_zero_iff (by omega)).mp hp
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (γ t i))).mp hs
  have c0 := hall i0 (Finset.mem_univ _)
  have c1 := hall i1 (Finset.mem_univ _)
  simp only [γ, if_pos rfl, if_neg hne, if_true] at c0 c1
  nlinarith [Real.sin_sq_add_cos_sq t, c0, c1]
