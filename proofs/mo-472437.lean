import OMAStatements.S_mo_472437

open OMA.S_mo_472437

namespace OMA.P_mo_472437

lemma sigmoid_lower (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    1 / 2 - 1 / (1 + p * q) ≤
      |1 / (1 + p) - 1 / 2| + |1 / (1 + q) - 1 / 2| := by
  have ap := neg_le_abs (1 / (1 + p) - (1 : ℝ) / 2)
  have aq := neg_le_abs (1 / (1 + q) - (1 : ℝ) / 2)
  by_cases h₁ : p ≤ 1
  · have h : p * q ≤ q := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hq.le]
    have hd : 1 / (1 + q) ≤ 1 / (1 + p * q) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [abs_nonneg (1 / (1 + p) - (1 : ℝ) / 2)]
  by_cases h₂ : q ≤ 1
  · have h : p * q ≤ p := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h₂)]
    have hd : 1 / (1 + p) ≤ 1 / (1 + p * q) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [abs_nonneg (1 / (1 + q) - (1 : ℝ) / 2)]
  have h₁' : 0 ≤ p - 1 := by linarith [lt_of_not_ge h₁]
  have h₂' : 0 ≤ q - 1 := by linarith [lt_of_not_ge h₂]
  have h₃ : 0 ≤ p * q - 1 := by nlinarith [mul_nonneg h₁' h₂']
  have hid :
      1 / 2 + 1 / (1 + p * q) - (1 / (1 + p) + 1 / (1 + q)) =
        (p - 1) * (q - 1) * (p * q - 1) /
          (2 * (1 + p) * (1 + q) * (1 + p * q)) := by
    have h4 : 1 + p ≠ 0 := by positivity
    have h5 : 1 + q ≠ 0 := by positivity
    have h6 : 1 + p * q ≠ 0 := by positivity
    field_simp
    <;> ring
  have hnon : 0 ≤ (p - 1) * (q - 1) * (p * q - 1) /
          (2 * (1 + p) * (1 + q) * (1 + p * q)) :=
    div_nonneg (mul_nonneg (mul_nonneg h₁' h₂') h₃) (by positivity)
  linarith

end OMA.P_mo_472437

theorem OMA.solution : type_of% @OMA.S_mo_472437.main := by
  classical
  intro X _ _ P _ _ _ hincomp hex δ hδ hgap a
  obtain ⟨i, j, k, hij, hik, hjk⟩ := hex
  let s (u v : X) : ℝ := 1 / (1 + Real.exp (-(a u - a v)))
  let e (u v : X) : ℝ := |s u v - P u v|
  let g : ℝ := ∑ u, ∑ v, e u v
  change δ / 16 ≤ g
  have he (u v : X) : e u v ≤ g := by
    have hrow : e u v ≤ ∑ w, e u w :=
      Finset.single_le_sum (fun w _ => abs_nonneg (s u w - P u w)) (Finset.mem_univ v)
    exact hrow.trans (Finset.single_le_sum (fun w _ => Finset.sum_nonneg
      (fun z _ => abs_nonneg (s w z - P w z))) (Finset.mem_univ u))
  have hik' : i ≠ k := fun h => hik.1 (h ▸ le_refl i)
  have hkj' : k ≠ j := fun h => hjk.2 (h ▸ le_refl k)
  have p1 : P i k = 1 / 2 := (hincomp i k hik').mp hik
  have p2 : P k j = 1 / 2 := (hincomp k j hkj').mp ⟨hjk.2, hjk.1⟩
  have hprod : Real.exp (-(a i - a k)) * Real.exp (-(a k - a j)) =
      Real.exp (-(a i - a j)) := by rw [← Real.exp_add]; congr 1; ring
  have hl := OMA.P_mo_472437.sigmoid_lower _ _
    (Real.exp_pos (-(a i - a k))) (Real.exp_pos (-(a k - a j)))
  rw [hprod] at hl
  change 1 / 2 - s i j ≤ |s i k - 1 / 2| + |s k j - 1 / 2| at hl
  have hsum : 1 / 2 - s i j ≤ e i k + e k j := by
    simpa only [e, p1, p2] using hl
  have h₁ : s i j - P i j ≤ e i j := le_abs_self _
  have h₂ := hgap i j hij
  have h₃ := he i k
  have h₄ := he k j
  have h₅ := he i j
  linarith
