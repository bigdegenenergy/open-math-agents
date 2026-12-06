import OMAStatements.S_mo_191899

open OMA.S_mo_191899

namespace OMA.P_mo_191899

lemma H_eq (n : ℕ) : H n = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc, H]
  push_cast
  simp [one_div]

lemma gamma_eq : eulerGamma = Real.eulerMascheroniConstant := by
  unfold eulerGamma
  have : (fun n : ℕ => H n - Real.log (n : ℝ)) = fun n : ℕ => (harmonic n : ℝ) - Real.log n := by
    funext n; rw [H_eq]
  rw [this]
  exact Real.tendsto_harmonic_sub_log.limUnder_eq

lemma H_gt (n : ℕ) (hn : n ≠ 0) : Real.log n + eulerGamma < H n := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq', if_neg hn] at h
  rw [gamma_eq, H_eq]
  linarith

lemma gamma_pos : 0 < eulerGamma := by
  rw [gamma_eq]; linarith [Real.one_half_lt_eulerMascheroniConstant]

lemma basics (n : ℕ) (h : 1 < Real.log (Real.log (n : ℝ))) :
    n ≠ 0 ∧ 0 < Real.log (n : ℝ) := by
  have hn : n ≠ 0 := by
    rintro rfl; simp at h; linarith
  refine ⟨hn, ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
  rcases h0.lt_or_eq with h0 | h0
  · exact h0
  · rw [← h0] at h; simp at h; linarith

end OMA.P_mo_191899

open OMA.P_mo_191899 in
theorem OMA.solution : type_of% @OMA.S_mo_191899.main := by
  refine ⟨?_, ?_⟩
  · intro n h hw
    obtain ⟨hn, hL⟩ := basics n h
    have hγ := gamma_pos
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hLL' : Real.log (Real.log n) ≤ Real.log (Real.log n + eulerGamma) :=
      Real.log_le_log hL (by linarith)
    have hL'pos : 0 < Real.log (Real.log n + eulerGamma) := by linarith
    have hD : 0 < (n : ℝ) * Real.log (Real.log n + eulerGamma) := mul_pos hnpos hL'pos
    unfold weakened at hw
    have h2 : (sigma n - (Real.log n + eulerGamma)) /
        ((n : ℝ) * Real.log (Real.log n + eulerGamma)) < Real.exp eulerGamma := by
      rw [sub_div]; linarith
    rw [div_lt_iff₀ hD] at h2
    have hH := H_gt n hn
    have hexp : (n : ℝ) * Real.exp eulerGamma ≤ Real.exp (H n) := by
      calc (n : ℝ) * Real.exp eulerGamma = Real.exp (Real.log n + eulerGamma) := by
            rw [Real.exp_add, Real.exp_log hnpos]
        _ ≤ Real.exp (H n) := Real.exp_le_exp.mpr hH.le
    have hlog : Real.log (Real.log n + eulerGamma) ≤ Real.log (H n) :=
      Real.log_le_log (by linarith) hH.le
    have hprod : (n : ℝ) * Real.exp eulerGamma * Real.log (Real.log n + eulerGamma) ≤
        Real.exp (H n) * Real.log (H n) :=
      mul_le_mul hexp hlog hL'pos.le (Real.exp_pos _).le
    unfold lagarias
    nlinarith
  · intro n h hr
    obtain ⟨hn, hL⟩ := basics n h
    have hγ := gamma_pos
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hLL' : Real.log (Real.log n) ≤ Real.log (Real.log n + eulerGamma) :=
      Real.log_le_log hL (by linarith)
    have hL'pos : 0 < Real.log (Real.log n + eulerGamma) := by linarith
    have hD : 0 < (n : ℝ) * Real.log (Real.log n + eulerGamma) := mul_pos hnpos hL'pos
    have hD0 : 0 < (n : ℝ) * Real.log (Real.log n) := mul_pos hnpos (by linarith)
    unfold robin at hr
    rw [div_lt_iff₀ hD0] at hr
    unfold weakened
    have h2 : sigma n / ((n : ℝ) * Real.log (Real.log n + eulerGamma)) < Real.exp eulerGamma := by
      rw [div_lt_iff₀ hD]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLL' hnpos.le)
        (Real.exp_pos eulerGamma).le
      linarith
    have h3 : 0 < (Real.log n + eulerGamma) / ((n : ℝ) * Real.log (Real.log n + eulerGamma)) :=
      div_pos (by linarith) hD
    linarith
