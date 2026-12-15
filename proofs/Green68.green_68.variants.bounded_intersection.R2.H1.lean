import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R2

-- Credit: @bigdegenenergy
open Green68 MvPolynomial

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R2.H1 := by
  classical
  intro k p hp A hlines hshear
  let B := A.filter (fun a => a 0 = 0)
  have hcol : Collinear (ZMod p) (B : Set (Fin 2 → ZMod p)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(0 : Fin 2 → ZMod p), ![0, 1], ?_⟩
    intro b hb
    have hb0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    refine ⟨b 1, ?_⟩
    funext i
    fin_cases i <;> simp [hb0, vadd_eq_add, Pi.smul_apply]
  have hB : B.card ≤ k := by
    by_contra! h
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ B.card by omega)
    exact hlines s (hs.trans (Finset.filter_subset _ _)) hcard
      (hcol.subset (Finset.coe_subset.mpr hs))
  let Q : (Fin 2 → ZMod p) → MvPolynomial (Fin 2) (ZMod p) :=
    fun b => X 1 - X 0 ^ 2 - C (b 1)
  have hQ (b : Fin 2 → ZMod p) : (Q b).totalDegree ≤ 2 := by
    apply (totalDegree_sub_C_le _ _).trans
    apply (totalDegree_sub _ _).trans
    simp [totalDegree_X, totalDegree_X_pow]
  refine ⟨∏ b ∈ B, Q b, ?_, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro b _ hb
    have he : eval (![0, b 1 + 1] : Fin 2 → ZMod p) (Q b) = 1 := by
      simp [Q, map_sub, map_pow]
    rw [hb, map_zero] at he
    exact zero_ne_one he
  · calc
      _ ≤ ∑ b ∈ B, (Q b).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum (fun b _ => hQ b)
      _ = 2 * B.card := by simp [Nat.mul_comm]
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hB
  · apply (numOffCurve_eq_zero_iff _ _).2
    intro a ha
    let b : Fin 2 → ZMod p := ![a 0 + (-a 0), a 1 + 2 * (-a 0) * a 0 + (-a 0) ^ 2]
    have hb : b ∈ B := Finset.mem_filter.mpr ⟨hshear a ha (-a 0), by simp [b]⟩
    have hb1 : b 1 = a 1 - a 0 ^ 2 := by
      change a 1 + 2 * (-a 0) * a 0 + (-a 0) ^ 2 = a 1 - a 0 ^ 2
      ring
    rw [eval_prod]
    exact Finset.prod_eq_zero hb (by simp [Q, map_sub, map_pow, hb1])
