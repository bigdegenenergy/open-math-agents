import OMAStatements.S_arxiv_2312_06076

open OMA.S_arxiv_2312_06076 Matrix Finset

namespace OMA.P_arxiv_2312_06076

lemma skew_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (ha : ∀ i j, A j i = - A i j) (hn : ∑ i, ∑ j, A i j ^ 2 = 2)
    (x : Fin m → ℝ) :
    ∑ i, (∑ j, A i j * x j) ^ 2 ≤ ∑ i, x i ^ 2 := by
  let y : Fin m → ℝ := fun i => ∑ j, A i j * x j
  let Y : ℝ := ∑ i, y i ^ 2
  let X : ℝ := ∑ i, x i ^ 2
  change Y ≤ X
  have hY : 0 ≤ Y := sum_nonneg fun i _ => sq_nonneg _
  have hX : 0 ≤ X := sum_nonneg fun i _ => sq_nonneg _
  have h1 : (∑ i, ∑ j, A i j * (y i * x j)) = Y := by
    unfold Y
    apply sum_congr rfl
    intro i _
    calc
      _ = ∑ j, y i * (A i j * x j) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← mul_sum, pow_two]
  have h2 : (∑ i, ∑ j, A i j * (y j * x i)) = -Y := by
    rw [sum_comm, ← h1, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [ha]
    ring
  have h3 : (∑ i, ∑ j, A i j * (y i * x j - y j * x i)) = 2 * Y := by
    simp_rw [mul_sub, sum_sub_distrib]
    linarith
  have h4 : (∑ i, ∑ j, (y i * x j - y j * x i)^2) =
      2 * Y * X - 2 * (∑ i, y i * x i)^2 := by
    have hleft : (∑ i, ∑ j, (y i * x j)^2) = Y * X := by
      simp_rw [mul_pow, ← mul_sum, ← sum_mul, Y, X]
    have hright : (∑ i, ∑ j, (y j * x i)^2) = Y * X := by
      rw [sum_comm]
      exact hleft
    have hcross : (∑ i, ∑ j, y i * x j * (y j * x i)) =
        (∑ i, y i * x i)^2 := by
      calc
        _ = ∑ i, ∑ j, (y i * x i) * (y j * x j) := by
          apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro j _
          ring
        _ = _ := by rw [pow_two, sum_mul]; simp_rw [mul_sum]
    calc
      _ = (∑ i, ∑ j, (y i * x j)^2) + (∑ i, ∑ j, (y j * x i)^2) -
          2 * (∑ i, ∑ j, y i * x j * (y j * x i)) := by
        calc
          _ = ∑ i, ∑ j, ((y i * x j)^2 + (y j * x i)^2 -
              2 * (y i * x j * (y j * x i))) := by
            apply sum_congr rfl; intro i _
            apply sum_congr rfl; intro j _
            ring
          _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
      _ = _ := by rw [hleft, hright, hcross]; ring
  have hc := sum_mul_sq_le_sq_mul_sq (R := ℝ) (univ : Finset (Fin m × Fin m))
    (fun p => A p.1 p.2) (fun p => y p.1 * x p.2 - y p.2 * x p.1)
  simp only [Fintype.sum_prod_type, h3, hn, h4] at hc
  by_contra! h
  have hp := mul_pos (lt_of_le_of_lt hX h) (sub_pos.mpr h)
  nlinarith [sq_nonneg (∑ i, y i * x i)]

lemma hs_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (ha : ∀ i j, A j i = - A i j) (hn : ∑ i, ∑ j, A i j ^ 2 = 2) :
    hsNorm (A ^ 2 + 1) ≤ Real.sqrt ((m : ℝ) - 2) := by
  have hsq : ∑ i, ∑ j, (A ^ 2) i j ^ 2 ≤ 2 := by
    calc
      _ = ∑ j, ∑ i, (A ^ 2) i j ^ 2 := sum_comm
      _ ≤ ∑ j, ∑ i, A i j ^ 2 := by
        apply sum_le_sum
        intro j _
        simpa only [pow_two A, Matrix.mul_apply] using skew_bound A ha hn (fun i => A i j)
      _ = 2 := sum_comm.trans hn
  have hd : ∀ i, (A ^ 2) i i = -(∑ j, A i j ^ 2) := by
    intro i
    rw [pow_two, Matrix.mul_apply, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [ha i j]
    ring
  have he : ∑ i, ∑ j, (A ^ 2 + 1 : Matrix (Fin m) (Fin m) ℝ) i j ^ 2 =
      (∑ i, ∑ j, (A ^ 2) i j ^ 2) - 2 * (∑ i, ∑ j, A i j ^ 2) + m := by
    calc
      _ = ∑ i, ((∑ j, (A ^ 2) i j ^ 2) + 2 * (A ^ 2) i i + 1) := by
        apply sum_congr rfl
        intro i _
        simp only [Matrix.add_apply, Matrix.one_apply, add_sq, sum_add_distrib]
        congr 2
        · simp [mul_ite]
        · simp
      _ = _ := by simp_rw [hd, sum_add_distrib, ← mul_sum]; simp; ring
  unfold hsNorm
  apply Real.sqrt_le_sqrt
  rw [he, hn]
  linarith

lemma gram_eq {m k : ℕ} (c : Fin m → Fin m → Fin k → ℝ)
    (B : Matrix (Fin m × Fin m) (Fin k) ℝ)
    (hb : ∀ p a, B p a = c p.2 p.1 a) (x : Fin k → ℝ) :
    x ⬝ᵥ (((1/2 : ℝ) • (Bᴴ * B)) *ᵥ x) =
      (∑ i, ∑ j, kaplan c x i j ^ 2) / 2 := by
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec]
  have hv : x ᵥ* Bᴴ = B *ᵥ x := by
    ext p
    simp [vecMul, mulVec, dotProduct, mul_comm]
  rw [hv]
  simp [dotProduct, mulVec, hb, Fintype.sum_prod_type, kaplan, pow_two, mul_comm, div_eq_mul_inv]

end OMA.P_arxiv_2312_06076

open OMA.P_arxiv_2312_06076

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06076.main := by
  intro m k hk c hc hs
  classical
  let B : Matrix (Fin m × Fin m) (Fin k) ℝ := Matrix.of fun p a => c p.2 p.1 a
  have hB : Function.Injective B.mulVec := by
    intro x y h
    have h0 : B *ᵥ (x - y) = 0 := by rw [mulVec_sub, h, sub_self]
    have horth : ∀ z ∈ Submodule.span ℝ (Set.range fun p : Fin m × Fin m => c p.1 p.2),
        (x - y) ⬝ᵥ z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨p, rfl⟩ := hz
        have hp := congrFun h0 (p.2, p.1)
        simpa [B, mulVec, dotProduct, mul_comm] using hp
      | zero => simp
      | add u v hu hv hU hV => simp [dotProduct_add, hU, hV]
      | smul a u hu hU => simp [dotProduct_smul, hU]
    have hz := horth (x-y) (by rw [hs]; trivial)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)
  let Q : Matrix (Fin k) (Fin k) ℝ := (1/2 : ℝ) • (Bᴴ * B)
  have hQ : Q.PosDef := (PosDef.conjTranspose_mul_self B hB).smul (by norm_num : (0:ℝ) < 1/2)
  unfold deviation
  apply le_trans (csInf_le (a := deviationAt c Q) ?_ (Set.mem_image_of_mem _ hQ))
  · unfold deviationAt
    rw [Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ m)]
    simp only [one_div, div_eq_mul_inv, one_mul]
    rw [mul_comm (Real.sqrt ((m : ℝ) - 2))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sSup_le _ (Real.sqrt_nonneg _)
    rintro _ ⟨x, hx, rfl⟩
    have h := gram_eq c B (fun p a => rfl) x
    change x ⬝ᵥ (Q *ᵥ x) = 1 at hx
    change x ⬝ᵥ (Q *ᵥ x) = _ at h
    rw [hx] at h
    apply hs_bound
    · intro i j
      simp [kaplan, hc i j, mul_neg, sum_neg_distrib]
    · linarith
  · refine ⟨0, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    unfold deviationAt
    apply mul_nonneg (by positivity)
    apply Real.sSup_nonneg
    rintro _ ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
