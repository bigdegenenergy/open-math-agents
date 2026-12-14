import OMAStatements.S_arxiv_2306_00274

open OMA.S_arxiv_2306_00274
open MeasureTheory Finset Set

private theorem pair_sum (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k * 2), g i = ∑ i ∈ range k, (g (2 * i) + g (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * 2 = (k * 2 + 1) + 1 by omega, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    rw [show k * 2 = 2 * k by omega]
    ring

private theorem cell_subset (k i : ℕ) (hi : i < 2 ^ k) :
    Icc ((i : ℝ) / 2 ^ k) (((i : ℝ) + 1) / 2 ^ k) ⊆ Icc 0 1 := by
  intro x hx
  have hi' : (i : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.succ_le_of_lt hi)
  exact ⟨le_trans (by positivity) hx.1,
    hx.2.trans ((div_le_one (by positivity)).2 hi')⟩

private theorem split_endpoint (n h b : ℕ) :
    ((↑(2 * h + b) : ℝ) / 2 ^ (n + 1)) = ((h : ℝ) + (b : ℝ) / 2) / 2 ^ n := by
  push_cast
  rw [pow_succ]
  ring

private theorem child_subset (n h b : ℕ) (hb : b < 2) :
    Ico ((↑(2 * h + b) : ℝ) / 2 ^ (n + 1)) ((↑(2 * h + b) + 1 : ℝ) / 2 ^ (n + 1))
      ⊆ Ico ((h : ℝ) / 2 ^ n) (((h : ℝ) + 1) / 2 ^ n) := by
  intro x hx
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast (show b ≤ 1 by omega)
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hr : ((↑(2 * h + b) + 1 : ℝ) / 2 ^ (n + 1)) =
      ((h : ℝ) + ((b : ℝ) + 1) / 2) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    ring
  refine ⟨?_, ?_⟩
  · exact le_trans ((div_le_div_iff_of_pos_right (by positivity)).2 (by linarith))
      ((split_endpoint n h b) ▸ hx.1)
  · rw [hr] at hx
    exact hx.2.trans_le ((div_le_div_iff_of_pos_right (by positivity)).2 (by linarith))

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_00274.main := by
  classical
  intro ξ lam f hξ hint hlam hcont hf n
  obtain ⟨z, hz, hzmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty from ⟨(0, 0), by norm_num⟩) hcont
  have hzpos := hf z.1 hz.1 z.2 hz.2
  have bounds k i j (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
      ∀ q ∈ dcell k i j, f z.1 z.2 ≤ f q.1 q.2 := by
    intro q hq
    exact hzmin ⟨cell_subset k i hi ⟨hq.1.1, hq.1.2.le⟩,
      cell_subset k j hj ⟨hq.2.1, hq.2.2.le⟩⟩
  have mu_pos k i j (hi : i < 2 ^ k) (hj : j < 2 ^ k) : 0 < muStar f k i j := by
    refine hzpos.trans_le (le_csInf ?_ ?_)
    · refine ⟨_, ⟨((i : ℝ) / 2 ^ k, (j : ℝ) / 2 ^ k), ?_, rfl⟩⟩
      constructor <;> exact ⟨le_rfl, (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact bounds k i j hi hj q hq
  have mu_le i j b c (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hb : b < 2) (hc : c < 2) :
      muStar f n i j ≤ muStar f (n+1) (2*i+b) (2*j+c) := by
    refine csInf_le_csInf ⟨f z.1 z.2, ?_⟩ ?_ (image_mono (Set.prod_mono (child_subset n i b hb) (child_subset n j c hc)))
    · rintro _ ⟨q, hq, rfl⟩
      exact bounds n i j hi hj q hq
    · refine ⟨_, ⟨((↑(2*i+b) : ℝ) / 2 ^ (n+1), (↑(2*j+c) : ℝ) / 2 ^ (n+1)), ?_, rfl⟩⟩
      constructor <;> exact ⟨le_rfl, (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)⟩
  have lam_pos k i (hi : i < 2 ^ k) : 0 ≤ cellLam ξ lam k i := by
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (by gcongr; linarith) (fun x hx => hlam x (cell_subset k i hi hx)))
  have scale : 2 ^ (n + 1) = (2 : ℕ) ^ n * 2 := pow_succ _ _
  have lam_split i (hi : i < 2 ^ n) :
      cellLam ξ lam (n+1) (2*i) + cellLam ξ lam (n+1) (2*i+1) = cellLam ξ lam n i := by
    have ep (b : ℕ) : (↑(2*i+b) + 1 : ℝ) / 2 ^ (n+1) = (↑(2*i+(b+1)) : ℝ) / 2 ^ (n+1) := by
      push_cast
      ring
    have integ (j : ℕ) (hj : j < 2 ^ (n+1)) :
        IntervalIntegrable lam volume ((j : ℝ) / 2 ^ (n+1)) (((j : ℝ)+1) / 2 ^ (n+1)) := by
      apply hint.mono_set
      simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num),
        uIcc_of_le (show (j : ℝ) / 2 ^ (n+1) ≤ ((j : ℝ)+1) / 2 ^ (n+1) by gcongr; linarith)]
        using cell_subset (n+1) j hj
    have ha := integ (2*i) (by rw [scale]; omega)
    have hb := integ (2*i+1) (by rw [scale]; omega)
    have e0 : ((↑(2*i) + 1 : ℝ) / 2 ^ (n+1)) = (↑(2*i+1) : ℝ) / 2 ^ (n+1) := ep 0
    have e1 : ((↑(2*i+1) + 1 : ℝ) / 2 ^ (n+1)) = ((i : ℝ) + 1) / 2 ^ n := by
      rw [ep 1, split_endpoint]
      norm_num
    have e2 : (↑(2*i) : ℝ) / 2 ^ (n+1) = (i : ℝ) / 2 ^ n := by
      simpa using split_endpoint n i 0
    rw [e0] at ha
    simp only [cellLam, ← mul_add, e0]
    rw [intervalIntegral.integral_add_adjacent_intervals ha hb, e1, e2]
  let peak (k : ℕ) (p : ℕ → ℕ → ℝ) :=
    (range (2 ^ k)).sup' (nonempty_range_iff.mpr (by positivity)) (rhoM ξ lam f k p)
  have low k : BddBelow (peak k '' P2 ξ lam f k) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hm : 0 ∈ range (2 ^ k) := mem_range.mpr (by positivity)
    refine le_trans ?_ (le_sup' _ hm)
    exact sum_nonneg fun i hi => div_nonneg
      (mul_nonneg (hp.1 i (mem_range.mp hi) 0 (mem_range.mp hm)).1 (lam_pos k i (mem_range.mp hi)))
      (by exact div_nonneg (mu_pos k i 0 (mem_range.mp hi) (mem_range.mp hm)).le (by positivity))
  have upper k : rhoN ξ lam f k ≤ 1 := by
    unfold rhoN
    split
    next hk =>
      obtain ⟨p, hp⟩ := hk
      exact (csInf_le (low k) (mem_image_of_mem (peak k) hp)).trans
        (sup'_le _ _ fun j hj => (hp.2.2 j (mem_range.mp hj)).le)
    next => exact le_rfl
  unfold rhoN at ⊢
  by_cases hn : (P2 ξ lam f n).Nonempty
  · rw [if_pos hn]
    apply le_csInf (hn.image (peak n))
    rintro _ ⟨p, hp, rfl⟩
    let q (i j : ℕ) := p (i / 2) (j / 2) / 2
    have half i (hi : i < 2 ^ (n+1)) : i / 2 < 2 ^ n := by rw [scale] at hi; omega
    have load j (hj : j < 2 ^ (n+1)) : rhoM ξ lam f (n+1) q j ≤ rhoM ξ lam f n p (j / 2) := by
      have term i (hi : i < 2 ^ n) b (hb : b < 2) :
          q (2*i+b) j * cellLam ξ lam (n+1) (2*i+b) / (muStar f (n+1) (2*i+b) j / 2 ^ (n+1))
          ≤ p i (j/2) * cellLam ξ lam (n+1) (2*i+b) / (muStar f n i (j/2) / 2 ^ n) := by
        have hk : 2*i+b < 2 ^ (n+1) := by rw [scale]; omega
        have hm := mu_le i (j/2) b (j%2) hi (half j hj) hb (by omega)
        rw [show 2*(j/2)+j%2 = j by omega] at hm
        simp only [q, show (2*i+b)/2 = i by omega]
        calc
          _ ≤ (p i (j/2) / 2 * cellLam ξ lam (n+1) (2*i+b)) / (muStar f n i (j/2) / 2 ^ (n+1)) :=
            div_le_div_of_nonneg_left (mul_nonneg (by linarith [(hp.1 i hi _ (half j hj)).1]) (lam_pos _ _ hk))
              (by exact div_pos (mu_pos _ _ _ hi (half j hj)) (by positivity))
              (by gcongr)
          _ = _ := by rw [pow_succ]; simp only [div_div_eq_mul_div]; ring
      unfold rhoM
      rw [scale, pair_sum]
      apply sum_le_sum
      intro i hi
      have ha := add_le_add (term i (mem_range.mp hi) 0 (by omega)) (term i (mem_range.mp hi) 1 (by omega))
      simp only [Nat.add_zero] at ha
      simpa only [← add_div, ← mul_add, lam_split i (mem_range.mp hi)] using ha
    have hq : q ∈ P2 ξ lam f (n+1) := by
      refine ⟨fun i hi j hj => ?_, fun i hi => ?_, fun j hj => (load j hj).trans_lt (hp.2.2 _ (half j hj))⟩
      · change 0 ≤ p (i/2) (j/2) / 2 ∧ p (i/2) (j/2) / 2 < 1
        obtain ⟨ha, hb⟩ := hp.1 _ (half i hi) _ (half j hj)
        constructor <;> linarith
      · rw [scale, pair_sum]
        simpa only [q, show ∀ j : ℕ, (2*j)/2 = j by omega,
          show ∀ j : ℕ, (2*j+1)/2 = j by omega, add_halves] using hp.2.1 _ (half i hi)
    rw [if_pos ⟨q, hq⟩]
    exact (csInf_le (low _) (mem_image_of_mem (peak _) hq)).trans
      (sup'_le _ _ fun j hj => (load j (mem_range.mp hj)).trans (le_sup' _ (mem_range.mpr (half j (mem_range.mp hj)))))
  · rw [if_neg hn]
    exact upper _
