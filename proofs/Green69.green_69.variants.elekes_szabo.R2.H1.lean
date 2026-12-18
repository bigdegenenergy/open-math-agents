import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R2

open Green69 MvPolynomial
open scoped Finset BigOperators

-- Credit: @bigdegenenergy.
-- A product of coordinate-linear factors vanishes on the selected fibers.
private lemma fibers_on_cubic (T : Finset (ℝ × ℝ)) (D : Finset ℝ) (i : Fin 2)
    (hD : #D ≤ 3) (hT : ∀ p ∈ T, (![p.1, p.2] : Fin 2 → ℝ) i ∈ D) :
    OnCubic T := by
  let f (d : ℝ) : MvPolynomial (Fin 2) ℝ := X i - C d
  refine ⟨D.prod f, Finset.prod_ne_zero_iff.mpr ?_, ?_, ?_⟩
  · intro d _ hz
    have he : (X i : MvPolynomial (Fin 2) ℝ) = C d := sub_eq_zero.mp hz
    have hdeg := congrArg totalDegree he
    rw [totalDegree_X, totalDegree_C] at hdeg
    exact Nat.one_ne_zero hdeg
  · calc
      (D.prod f).totalDegree ≤ ∑ d ∈ D, (f d).totalDegree := totalDegree_finsetProd D f
      _ ≤ ∑ _d ∈ D, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro d _
        exact (totalDegree_sub_C_le (X i) d).trans_eq (totalDegree_X i)
      _ = #D := by simp
      _ ≤ 3 := hD
  · intro p hp
    rw [eval_prod]
    exact Finset.prod_eq_zero (hT p hp) (by simp [f])

private lemma ten_of_cubic_subset {A T : Finset (ℝ × ℝ)}
    (hsub : T ⊆ A) (hcard : 10 ≤ #T) (hT : OnCubic T) :
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S := by
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨S, hS.trans hsub, hc, OnCubic.mono hS hT⟩

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R2.H1 := by
  intro B C h
  by_cases hB : #B ≤ 3
  · apply ten_of_cubic_subset (Finset.Subset.refl (B ×ˢ C)) h
    apply fibers_on_cubic (B ×ˢ C) B 0 hB
    intro p hp
    exact (Finset.mem_product.mp hp).1
  by_cases hC : #C ≤ 3
  · apply ten_of_cubic_subset (Finset.Subset.refl (B ×ˢ C)) h
    apply fibers_on_cubic (B ×ˢ C) C 1 hC
    intro p hp
    exact (Finset.mem_product.mp hp).2
  obtain ⟨D, hDB, hD⟩ := Finset.exists_subset_card_eq (s := B) (n := 3) (by omega)
  have hcard : 10 ≤ #(D ×ˢ C) := by
    rw [Finset.card_product, hD]
    omega
  apply ten_of_cubic_subset (Finset.product_subset_product_left hDB) hcard
  apply fibers_on_cubic (D ×ˢ C) D 0 hD.le
  intro p hp
  exact (Finset.mem_product.mp hp).1
