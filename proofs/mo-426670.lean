import OMAStatements.S_mo_426670

open OMA.S_mo_426670

open Matrix Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_426670.main := by
  intro m n k A S U V B hB P q hq0 hq1 hrow y x hx z hz C hC h0
  have hPx : P *ᵥ (y - A *ᵥ x) = 0 := by
    show precond A B *ᵥ _ = 0
    unfold precond
    dsimp only
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have hstep : ∀ r, z (r+1) - x = (1 - P * A) *ᵥ (z r - x) := by
    intro r
    rw [hz r]
    have e : y - A *ᵥ z r = (y - A *ᵥ x) - A *ᵥ (z r - x) := by
      rw [Matrix.mulVec_sub A (z r) x]; abel
    rw [e, Matrix.mulVec_sub P (y - A *ᵥ x) (A *ᵥ (z r - x)), hPx, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    abel
  have hbound : ∀ r i, |z r i - x i| ≤ q ^ r * C := by
    intro r
    induction r with
    | zero => intro i; simpa using h0 i
    | succ r ih =>
      intro i
      have e1 : z (r+1) i - x i = ∑ j, (1 - P * A : Mat n n) i j * (z r j - x j) := by
        show (z (r+1) - x) i = _
        rw [hstep r]
        rfl
      rw [e1]
      calc |∑ j, (1 - P * A : Mat n n) i j * (z r j - x j)|
          ≤ ∑ j, |(1 - P * A : Mat n n) i j * (z r j - x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |(1 - P * A : Mat n n) i j| * (q ^ r * C) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)
        _ = (∑ j, |(1 - P * A : Mat n n) i j|) * (q ^ r * C) := by rw [Finset.sum_mul]
        _ ≤ q * (q ^ r * C) :=
          mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg (pow_nonneg hq0 r) hC)
        _ = q ^ (r+1) * C := by ring
  refine ⟨hbound, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  have hlim : Tendsto (fun r : ℕ => q ^ r * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C
  have hlim' : Tendsto (fun r : ℕ => -(q ^ r * C)) atTop (𝓝 0) := by
    simpa using hlim.neg
  have h1 : Tendsto (fun r => z r i - x i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim' hlim
      (fun r => neg_le_of_abs_le (hbound r i)) (fun r => le_of_abs_le (hbound r i))
  have h2 := h1.add_const (x i)
  simpa using h2
