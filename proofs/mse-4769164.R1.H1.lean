import OMAReductions.R_mse_4769164_R1

-- Credit: @bigdegenenergy

open OMA.S_mse_4769164

theorem OMA.solution : OMA.R_mse_4769164_R1.H1 := by
  intro d _ x hs ht
  obtain ⟨a, b, c, hn, he⟩ := ht
  let D : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  let M : ℝ := D * D
  let F (p : ℝ × ℝ) : ℝ :=
    D * ((b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1))
  have hM : 0 < M := mul_self_pos.mpr hn
  have ha : F a = 0 := by simp [F]
  have hb : F b = 0 := by dsimp [F]; ring
  have hc : F c = M := rfl
  have affine (p q : ℝ × ℝ) (u v : ℝ) (huv : u + v = 1) :
      F (u • p + v • q) = u * F p + v * F q := by
    have hv : v = 1 - u := by linarith
    rw [hv]
    change F (u * p.1 + (1 - u) * q.1, u * p.2 + (1 - u) * q.2) = _
    dsimp only [F]
    ring
  have along (q p : ℝ × ℝ) (hq : F q = 0) (hp : p ∈ segment ℝ q c) :
      0 ≤ F p ∧ F p ≤ M ∧ (F p = M → p = c) := by
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
    have hv1 : v ≤ 1 := by linarith
    rw [affine q c u v huv, hq, hc, mul_zero, zero_add]
    refine ⟨mul_nonneg hv hM.le, ?_, ?_⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hv1 hM.le
    · intro heq
      have hv' : v = 1 := by
        apply mul_right_cancel₀ (ne_of_gt hM)
        simpa only [one_mul] using heq
      have hu' : u = 0 := by linarith
      simp [hu', hv']
  have bound (p : ℝ × ℝ) (hp : p ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :
      0 ≤ F p ∧ F p ≤ M ∧ (F p = M → p = c) := by
    rcases hp with (hp | hp) | hp
    · obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
      rw [affine a b u v huv, ha, hb, mul_zero, mul_zero, add_zero]
      exact ⟨le_rfl, hM.le, fun h => (hM.ne h).elim⟩
    · exact along b p hb hp
    · rw [segment_symm ℝ c a] at hp
      exact along a p ha hp
  let r (p : ℝ × ℝ) := x + x - p
  have ref (p : ℝ × ℝ) (hp : p ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :
      r p ∈ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
    rw [← he] at hp ⊢
    exact hs p hp
  have ba := bound (r a) (ref a (Or.inl (Or.inl (left_mem_segment ℝ a b))))
  have bb := bound (r b) (ref b (Or.inl (Or.inl (right_mem_segment ℝ a b))))
  have bc := bound (r c) (ref c (Or.inr (left_mem_segment ℝ c a)))
  have reflect (p : ℝ × ℝ) : F (r p) + F p = F (r a) := by
    simp only [F, r, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have hra : F (r a) = M := by
    have h := reflect c
    rw [hc] at h
    linarith [ba.2.1, bc.1]
  have hrb : F (r b) = M := by
    simpa only [hb, add_zero, hra] using reflect b
  have habr : r a = r b := (ba.2.2 hra).trans (bb.2.2 hrb).symm
  have hab : a = b := sub_right_injective (b := x + x) habr
  exact hn (by rw [hab]; ring)
