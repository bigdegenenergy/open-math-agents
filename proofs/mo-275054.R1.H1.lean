import OMAReductions.R_mo_275054_R1

/-! Credit: @bigdegenenergy. -/

open OMA.S_mo_275054
open Filter
open scoped Topology

private lemma spectrum_card_bound (G : Type) [Group G] [Fintype G] {p n : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hn : ElementOrderSpectrumWithin G n) :
    (elementOrderSpectrum G).card ≤ Nat.log 2 n + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsub : elementOrderSpectrum G ⊆
      (Finset.range (Nat.log 2 n + 1)).image (fun k => p ^ k) := by
    intro m hm
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow g
    have hkn : p ^ k ≤ n := hk ▸ (Finset.mem_Icc.mp (hn g)).2
    have hbase : 2 ≤ p := hp.two_le
    have hpow : (2 : ℕ) ^ k ≤ p ^ k := by gcongr
    have hlog : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (hpow.trans hkn)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hlog), hk.symm⟩
  calc
    (elementOrderSpectrum G).card ≤
        ((Finset.range (Nat.log 2 n + 1)).image (fun k => p ^ k)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.log 2 n + 1)).card := Finset.card_image_le
    _ = Nat.log 2 n + 1 := Finset.card_range _

theorem OMA.solution : OMA.R_mo_275054_R1.H1 := by
  intro ε hε
  have hlog : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 (by norm_num))
  have hlogNat : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / n) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => (Real.logb 2 (n : ℝ) + 1) / n) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hlogNat.add hinv
  have hsmall : ∀ᶠ n : ℕ in atTop, (Real.logb 2 (n : ℝ) + 1) / n < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N, ?_⟩
  intro n hn _ G _ _ p hp hG hwithin
  have hcard : ((elementOrderSpectrum G).card : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast spectrum_card_bound G hp hG hwithin
  have hreal : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using Real.natLog_le_logb n 2
  have hdensity : elementOrderDensity G n ≤ (Real.logb 2 (n : ℝ) + 1) / n :=
    div_le_div_of_nonneg_right (hcard.trans (add_le_add hreal le_rfl)) (Nat.cast_nonneg n)
  exact hdensity.trans_lt (hN n hn)
