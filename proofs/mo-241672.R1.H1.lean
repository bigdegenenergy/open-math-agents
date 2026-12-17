import OMAReductions.R_mo_241672_R1

/-! Credit: @bigdegenenergy. -/

open UpperHalfPlane Matrix.SpecialLinearGroup OMA.S_mo_241672 Filter
open scoped MatrixGroups ModularForm ENNReal Topology

namespace TranslationExpansion

open Function.Periodic

private theorem exp_eq_q_zpow (N : ℕ) (z : ℂ) (j : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * z / (N : ℂ)) =
      qParam (N : ℝ) z ^ j := by
  simp only [qParam, Complex.ofReal_natCast, ← Complex.exp_int_mul]
  congr 1
  ring

-- Use a common lower Laurent bound, then clear the pole by multiplication.
private theorem scaled_sum (N d D : ℕ) (a : ℤ → ℂ) (z v : ℂ) (hd : d ≤ D)
    (ha : ∀ j : ℤ, j < -(d : ℤ) → a j = 0)
    (hs : HasSum (fun n : ℕ => let j := (n : ℤ) - d
      a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * z / (N : ℂ))) v) :
    HasSum (fun n : ℕ => a ((n : ℤ) - D) * qParam (N : ℝ) z ^ n)
      (qParam (N : ℝ) z ^ D * v) := by
  let q := qParam (N : ℝ) z
  let u : ℕ → ℂ := fun n => a ((n : ℤ) - D) * q ^ ((n : ℤ) - D)
  have hs' : HasSum (fun n : ℕ => u (n + (D - d))) v := by
    convert hs using 1
    funext n
    have he : ((n + (D - d) : ℕ) : ℤ) - (D : ℤ) = (n : ℤ) - d := by omega
    simp only [u, he, exp_eq_q_zpow, q]
  have hprefix : ∑ i ∈ Finset.range (D - d), u i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hj : (i : ℤ) - D < -(d : ℤ) := by omega
    simp [u, ha _ hj]
  have hu : HasSum u v := by
    simpa only [hprefix, add_zero] using (hasSum_nat_add_iff (D - d)).mp hs'
  have heq (n : ℕ) : q ^ D * u n = a ((n : ℤ) - D) * q ^ n := by
    change q ^ D * (a ((n : ℤ) - D) * q ^ ((n : ℤ) - D)) = a ((n : ℤ) - D) * q ^ n
    have hn : (D : ℤ) + ((n : ℤ) - D) = (n : ℤ) := by omega
    rw [mul_left_comm, ← zpow_natCast q D, ← zpow_add₀ (qParam_ne_zero z), hn, zpow_natCast]
  simpa only [heq] using hu.mul_left (q ^ D)

private theorem le_radius {c : ℕ → ℂ} {w v : ℂ}
    (h : HasSum (fun n : ℕ => c n * w ^ n) v) :
    (↑‖w‖₊ : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_cauchySeq h.tendsto_sum_nat.cauchySeq
  refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
  simpa only [FormalMultilinearSeries.ofScalars_norm, coe_nnnorm, ← norm_pow, ← norm_mul]
    using hC n

private theorem laurent_unique {N : ℕ} (hN : 0 < N) {f : UpperHalfPlane → ℂ}
    {a b : ℤ → ℂ} (ha : HasExpansion N f a) (hb : HasExpansion N f b) : a = b := by
  obtain ⟨d, A, ha₀, ha⟩ := ha
  obtain ⟨e, B, hb₀, hb⟩ := hb
  let D := max d e
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let Y := max (max A B) 0 + 1
  have hY : max (max A B) 0 < Y := by dsimp [Y]; linarith
  have hYA : A < Y := (le_max_left A B).trans_lt ((le_max_left _ _).trans_lt hY)
  have hYB : B < Y := (le_max_right A B).trans_lt ((le_max_left _ _).trans_lt hY)
  have hY₀ : 0 < Y := (le_max_right _ _).trans_lt hY
  let τ₀ : UpperHalfPlane := ⟨⟨0, Y⟩, hY₀⟩
  let q := qParam (N : ℝ)
  let w := q τ₀
  have hw : w ≠ 0 := qParam_ne_zero _
  let c : ℕ → ℂ := fun n => a ((n : ℤ) - D)
  let c' : ℕ → ℂ := fun n => b ((n : ℤ) - D)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let p' := FormalMultilinearSeries.ofScalars ℂ c'
  have sa (τ : UpperHalfPlane) (hτ : A < τ.im) :
      HasSum (fun n : ℕ => c n * q τ ^ n) (q τ ^ D * f τ) :=
    scaled_sum N d D a τ (f τ) (le_max_left _ _) ha₀ (ha τ hτ)
  have sb (τ : UpperHalfPlane) (hτ : B < τ.im) :
      HasSum (fun n : ℕ => c' n * q τ ^ n) (q τ ^ D * f τ) :=
    scaled_sum N e D b τ (f τ) (le_max_right _ _) hb₀ (hb τ hτ)
  have rp : (↑‖w‖₊ : ℝ≥0∞) ≤ p.radius := le_radius (sa τ₀ hYA)
  have rp' : (↑‖w‖₊ : ℝ≥0∞) ≤ p'.radius := le_radius (sb τ₀ hYB)
  have hwpos : (0 : ℝ≥0∞) < ↑‖w‖₊ := by simpa using hw
  have hp := p.hasFPowerSeriesOnBall (hwpos.trans_le rp)
  have hp' := p'.hasFPowerSeriesOnBall (hwpos.trans_le rp')
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ Metric.eball (0 : ℂ) (↑‖w‖₊ : ℝ≥0∞) :=
    nhdsWithin_le_nhds (Metric.eball_mem_nhds _ hwpos)
  have hnonzero : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ)) (a := (0 : ℂ))] with z hz
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz
  have heq : p.sum =ᶠ[𝓝[≠] 0] p'.sum := by
    filter_upwards [hsmall, hnonzero] with z hz hz₀
    let l := invQParam (N : ℝ) z
    have hl : q l = z := qParam_right_inv hN'.ne' hz₀
    have hz' : ‖z‖ < ‖w‖ := by
      simpa [Metric.mem_eball, edist_dist, dist_zero_right] using hz
    have hlY : Y < l.im := by
      apply (norm_qParam_lt_iff hN' Y l).mp
      have hw' : ‖w‖ = Real.exp (-2 * Real.pi * Y / (N : ℝ)) :=
        Function.Periodic.norm_qParam (N : ℝ) (τ₀ : ℂ)
      change ‖q l‖ < _
      rw [hl, ← hw']
      exact hz'
    let τ : UpperHalfPlane := ⟨l, hY₀.trans hlY⟩
    have hqτ : q τ = z := hl
    have hx := sa τ (hYA.trans hlY)
    have hx' := sb τ (hYB.trans hlY)
    rw [hqτ] at hx hx'
    change FormalMultilinearSeries.ofScalarsSum c z = FormalMultilinearSeries.ofScalarsSum c' z
    rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul, hx.tsum_eq, hx'.tsum_eq]
  have heq₀ := (hp.hasFPowerSeriesAt.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hp'.hasFPowerSeriesAt.continuousAt).mp heq
  have hcc' : c = c' := (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ c c').mp
    (hp.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hp'.hasFPowerSeriesAt heq₀)
  funext j
  by_cases hj : j < -(D : ℤ)
  · rw [ha₀ _ (by dsimp [D] at hj; omega), hb₀ _ (by dsimp [D] at hj; omega)]
  · have hj' : ((j + (D : ℤ)).toNat : ℤ) - D = j := by omega
    simpa only [c, c', hj'] using congr_fun hcc' (j + (D : ℤ)).toNat

private theorem slash_translate (f : UpperHalfPlane → ℂ) (k m : ℤ) (τ : UpperHalfPlane) :
    (f ∣[k] (ModularGroup.T ^ m)) τ = f ((m : ℝ) +ᵥ τ) := by
  rw [ModularForm.SL_slash_apply, modular_T_zpow_smul, ModularGroup.denom_apply]
  simp [ModularGroup.coe_T_zpow, Matrix.cons_val_zero, Matrix.cons_val_one]

end TranslationExpansion

open TranslationExpansion in
theorem OMA.solution : OMA.R_mo_241672_R1.H1 := by
  intro N k m hN f a b ha hb
  let c : ℤ → ℂ := fun j => a j * Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ))
  have hc : HasExpansion N (f ∣[k] (ModularGroup.T ^ m)) c := by
    obtain ⟨d, Y, hz, hs⟩ := ha
    refine ⟨d, Y, fun j hj => by simp [c, hz j hj], ?_⟩
    intro τ hτ
    rw [slash_translate]
    convert hs ((m : ℝ) +ᵥ τ) (by simpa only [vadd_im] using hτ) using 1
    funext n
    dsimp [c]
    rw [mul_add, add_div, Complex.exp_add, mul_assoc]
  intro j
  exact congr_fun (laurent_unique hN hb hc) j
