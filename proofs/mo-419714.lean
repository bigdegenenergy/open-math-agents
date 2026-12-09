import OMAStatements.S_mo_419714

open OMA.S_mo_419714
open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_419714.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n σ
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      unfold permPlan
      split <;> norm_num
    · intro i
      simp [permPlan]
    · intro j
      have he (i : Fin n) : σ i = j ↔ i = σ.symm j := by
        constructor
        · intro h
          simpa using congrArg σ.symm h
        · intro h
          simp [h]
      simp [permPlan, he]
  · intro n k Y Z X Ω t
    unfold Fits
    simp only [abs_sub_le_iff]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, fun f => ⟨by linarith [(h f).2], by linarith [(h f).1]⟩⟩
    · rintro ⟨ht, h⟩
      exact ⟨ht, fun f => ⟨by linarith [(h f).2], by linarith [(h f).1]⟩⟩
  · intro n k Y Z X Ω H r s t hX hF hH hp
    have hrow : (∑ i, ∑ j, X i j * r i) = ∑ i, r i := by
      simp_rw [← Finset.sum_mul, hX.2.1, one_mul]
    have hcol : (∑ i, ∑ j, X i j * s j) = ∑ j, s j := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hX.2.2, one_mul]
    have hcost : (∑ i, ∑ j, X i j * prices Y Z H i j) =
        ∑ f, H f * cross Y Z X f := by
      unfold prices cross
      simp_rw [Finset.mul_sum]
      calc
        _ = ∑ i, ∑ j, ∑ f, H f * (X i j * (Y i f.1 * Z j f.2)) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro f hf
          ring
        _ = ∑ i, ∑ f, ∑ j, H f * (X i j * (Y i f.1 * Z j f.2)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    have hl : (∑ i, r i) + (∑ j, s j) ≤ ∑ f, H f * cross Y Z X f := by
      rw [← hrow, ← hcol, ← hcost, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hp i j) (hX.1 i j)
    have hb : (∑ f, H f * (cross Y Z X f - Ω f)) ≤ t := by
      calc
        _ ≤ ∑ f, |H f| * t := by
          apply Finset.sum_le_sum
          intro f hf
          calc
            _ ≤ |H f * (cross Y Z X f - Ω f)| := le_abs_self _
            _ = |H f| * |cross Y Z X f - Ω f| := abs_mul ..
            _ ≤ _ := mul_le_mul_of_nonneg_left (hF.2 f) (abs_nonneg _)
        _ = (∑ f, |H f|) * t := by rw [Finset.sum_mul]
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right hH hF.1
        _ = t := one_mul _
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hb
    unfold certificate
    linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · norm_num [Fin.sum_univ_two, demo]
    · norm_num [Fin.sum_univ_two, demo]
    · refine ⟨?_, ?_, ?_⟩ <;> intros <;> norm_num [Fin.sum_univ_two]
    · refine ⟨le_refl _, ?_⟩
      intro f
      norm_num [cross, Fin.sum_univ_two, demo]
    · intro σ t
      have hne : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
      have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
        generalize h0 : σ 0 = u at hne ⊢
        generalize h1 : σ 1 = v at hne ⊢
        fin_cases u <;> fin_cases v <;> simp_all
      have hc (f : Feature 1) : |cross demo demo (permPlan σ) f - 0| = 2 := by
        rcases hcases with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
          norm_num [cross, Fin.sum_univ_two, permPlan, demo, h0, h1]
      constructor
      · intro h
        simpa only [hc] using h.2 (0,0)
      · intro h
        exact ⟨by linarith, fun f => by simpa only [hc] using h⟩
  · intro n a b σ ha hb
    have hs : (∑ i, b (σ i)) = ∑ i, b i := Equiv.sum_comp σ b
    have he (i : Fin n) : (2*a i-1)*(2*b (σ i)-1) =
        4*(a i*b (σ i)) - 2*a i - 2*b (σ i) + 1 := by ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega
