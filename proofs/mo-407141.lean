import OMAStatements.S_mo_407141

open OMA.S_mo_407141
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_407141.main := by
  intro V X Y S _ _ _ _ _ _ _ _ _ q r hr hq hinj f hf
  let U : Set Y := q '' ball 0 r
  have hU : IsOpen U := hq _ isOpen_ball
  have hzero : (0 : Y) ∈ U := ⟨0, mem_ball_self hr, map_zero q⟩
  have hsmall (y : Y) (hy : ∀ n : ℕ, n • y ∈ U) : y = 0 := by
    obtain ⟨v, hv, hvy⟩ : y ∈ U := by simpa only [one_nsmul] using hy 1
    have hnorm : ‖v‖ < r := mem_ball_zero_iff.mp hv
    have hbound : ∀ n : ℕ, n • v ∈ ball (0 : V) r := by
      intro n
      induction n with
      | zero => simpa using (mem_ball_self hr : (0 : V) ∈ ball 0 r)
      | succ n ih =>
        obtain ⟨w, hw, hwy⟩ := hy (n + 1)
        have ha : (n + 1) • v ∈ ball (0 : V) (2 * r) := by
          rw [mem_ball_zero_iff, succ_nsmul]
          linarith [norm_add_le (n • v) v, mem_ball_zero_iff.mp ih]
        have hb : w ∈ ball (0 : V) (2 * r) :=
          mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hw])
        have heq : (n + 1) • v = w :=
          hinj ha hb (by rw [map_nsmul, hvy, hwy])
        simpa only [heq] using hw
    have hvzero : v = 0 := by
      by_contra hvne
      have hp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
      obtain ⟨n, hn⟩ := exists_nat_gt (r / ‖v‖)
      have hlt := mem_ball_zero_iff.mp (hbound n)
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hlt
      exact (not_lt_of_ge (le_of_lt ((div_lt_iff₀ hp).mp hn))) hlt
    simpa [hvzero] using hvy.symm
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open f).2
    intro s
    let D : S × X → Y := fun p => f p.1 p.2 - f s p.2
    have hD : Continuous D :=
      hf.sub (hf.comp (continuous_const.prodMk continuous_snd))
    have hslice : ({s} : Set S) ×ˢ (univ : Set X) ⊆ D ⁻¹' U := by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      have heq : t = s := ht
      subst t
      change f s x - f s x ∈ U
      simpa only [sub_self] using hzero
    obtain ⟨A, B, hA, _, hsA, hXB, hAB⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ (hU.preimage hD) hslice
    refine ⟨A, hA, hsA (mem_singleton s), ?_⟩
    intro t ht
    ext x
    apply sub_eq_zero.mp
    apply hsmall
    intro n
    have hmem : D (t, n • x) ∈ U := hAB ⟨ht, hXB (mem_univ _)⟩
    simpa only [D, map_nsmul, nsmul_sub] using hmem
  exact ⟨hloc, fun h => @IsLocallyConstant.apply_eq_of_preconnectedSpace _ _ _ h _ hloc⟩
