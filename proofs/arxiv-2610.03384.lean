import OMAStatements.S_arxiv_2610_03384

open OMA.S_arxiv_2610_03384

namespace OMA.P_arxiv_2610_03384

lemma denominator_pos {a : ℝ} (ha : 0 < a) :
    0 < 1 - Real.exp (-2 * a) := by
  apply sub_pos.mpr
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

lemma sinh_ratio_le {a x y : ℝ} (ha : 0 < a) (hxy : x + y = a) :
    Real.sinh x / Real.sinh a ≤ Real.exp (-y) / (1 - Real.exp (-2 * a)) := by
  have hd := denominator_pos ha
  have he : Real.exp a * Real.exp (-2 * a) = Real.exp (-a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hf : Real.sinh a = Real.exp a * (1 - Real.exp (-2 * a)) / 2 := by
    rw [Real.sinh_eq, mul_sub, mul_one, he]
  have hx : Real.sinh x ≤ Real.exp x / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-x)]
  have hex : Real.exp (-y) * Real.exp a = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    linarith
  apply (div_le_div_iff₀ (Real.sinh_pos_iff.mpr ha) hd).mpr
  calc
    Real.sinh x * (1 - Real.exp (-2 * a)) ≤
        (Real.exp x / 2) * (1 - Real.exp (-2 * a)) :=
      mul_le_mul_of_nonneg_right hx hd.le
    _ = Real.exp (-y) * Real.sinh a := by rw [hf, ← hex]; ring

end OMA.P_arxiv_2610_03384

open OMA.P_arxiv_2610_03384

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03384.main := by
  intro lam l dp dq hlam hl hdp hdq
  have ha := mul_pos hlam hl
  constructor
  · intro t _
    have hs : lam * (l - t) + lam * t = lam * l := by ring
    have h₁ := mul_le_mul_of_nonneg_right (sinh_ratio_le ha hs) hdp
    have h₂ := mul_le_mul_of_nonneg_right
      (sinh_ratio_le ha (by rw [add_comm, hs] :
        lam * t + lam * (l - t) = lam * l)) hdq
    unfold profile majorant
    rw [add_div]
    rw [mul_comm dp, mul_comm dq]
    simpa only [neg_mul, div_mul_eq_mul_div] using add_le_add h₁ h₂
  · intro δ _ _ t ht
    have ht' : δ * l ≤ l - t := by
      have hupper : t ≤ (1 - δ) * l := ht.2
      linarith [show (1 - δ) * l = l - δ * l by ring]
    have h₁ : Real.exp (-lam * t) ≤ Real.exp (-lam * (δ * l)) :=
      Real.exp_le_exp.mpr (by
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left ht.1 hlam.le))
    have h₂ : Real.exp (-lam * (l - t)) ≤ Real.exp (-lam * (δ * l)) :=
      Real.exp_le_exp.mpr (by
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left ht' hlam.le))
    unfold majorant
    apply (div_le_div_iff_of_pos_right (denominator_pos ha)).mpr
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hdp) (mul_le_mul_of_nonneg_left h₂ hdq)
