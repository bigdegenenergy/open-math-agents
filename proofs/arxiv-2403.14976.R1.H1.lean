import OMAReductions.R_arxiv_2403_14976_R1

-- Credit: @bigdegenenergy

open OMA.S_arxiv_2403_14976 (fareyTriangle bcz μ)
open MeasureTheory Filter Topology Set
open scoped symmDiff ENNReal

private theorem bcz_measurable : Measurable bcz := by
  have h : Measurable (fun p : ℝ × ℝ => (1 + p.1) / p.2) :=
    (measurable_const.add measurable_fst).div measurable_snd
  have hc : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  exact measurable_snd.prodMk (((hc.comp h.floor).mul measurable_snd).sub measurable_fst)

-- Compare the two rigidity estimates by testing A and its one-step preimage.
private theorem one_step_null {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {T : X → X} (hT : Measurable T) {n : ℕ → ℕ}
    (hg : ∀ K : ℕ, ∃ k ≥ K, n (k + 1) = n k + 1)
    (hr : ∀ A : Set X, MeasurableSet A →
      Tendsto (fun k => ν ((T^[n k] ⁻¹' A) ∆ A)) atTop (𝓝 0))
    (A : Set X) (hA : MeasurableSet A) : ν ((T ⁻¹' A) ∆ A) = 0 := by
  let B := T ⁻¹' A
  have hlim : Tendsto (fun k => ν ((T^[n k] ⁻¹' B) ∆ B) +
      ν ((T^[n (k + 1)] ⁻¹' A) ∆ A)) atTop (𝓝 0) := by
    simpa only [zero_add, Function.comp_apply] using
      (hr B (hA.preimage hT)).add ((hr A hA).comp (tendsto_add_atTop_nat 1))
  by_contra hn
  have hpos : 0 < ν ((T ⁻¹' A) ∆ A) := pos_iff_ne_zero.mpr hn
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hpos)
  obtain ⟨k, hk, heq⟩ := hg K
  have hpre : T^[n (k + 1)] ⁻¹' A = T^[n k] ⁻¹' B := by
    ext x
    rw [heq]
    simp only [mem_preimage, Function.iterate_succ_apply']
    rfl
  have hbound : ν (B ∆ A) ≤ ν ((T^[n k] ⁻¹' B) ∆ B) +
      ν ((T^[n (k + 1)] ⁻¹' A) ∆ A) := by
    rw [hpre, symmDiff_comm (T^[n k] ⁻¹' B) B]
    exact (measure_mono (symmDiff_triangle B (T^[n k] ⁻¹' B) A)).trans (measure_union_le _ _)
  exact (not_lt_of_ge hbound) (hK k hk)

private theorem bcz_one_step_pos :
    ∃ A : Set (ℝ × ℝ), MeasurableSet A ∧ 0 < μ ((bcz ⁻¹' A) ∆ A) := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc (5/8 : ℝ) (3/4)
  let R := Ioc (5/8 : ℝ) (3/4) ×ˢ Ioc (7/8 : ℝ) 1
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have htriangle : R ⊆ fareyTriangle := by
    intro p hp
    rcases (show (5/8 : ℝ) < p.1 ∧ p.1 ≤ 3/4 ∧ 7/8 < p.2 ∧ p.2 ≤ 1 from
      ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩) with ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨by linarith, by linarith, by linarith, h₄, by linarith⟩
  have hvol : 0 < volume R := by
    dsimp only [R]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
      (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
  have hfin : volume fareyTriangle ≠ ∞ := by
    have hs : fareyTriangle ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
      intro p hp
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
    have hv : volume (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) = 1 := by
      simp [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hs) (by rw [hv]; exact ENNReal.one_lt_top))
  have hμR : 0 < μ R := by
    rw [μ, Measure.smul_apply, Measure.restrict_apply hR, inter_eq_left.mpr htriangle]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfin) (ne_of_gt hvol)
  refine ⟨A, measurableSet_Ioc.preimage measurable_fst, hμR.trans_le (measure_mono ?_)⟩
  intro p hp
  refine Or.inr ⟨hp.1, ?_⟩
  intro h
  have h₁ : (7/8 : ℝ) < p.2 := hp.2.1
  have h₂ : p.2 ≤ (3/4 : ℝ) := h.2
  linarith

theorem OMA.solution : OMA.R_arxiv_2403_14976_R1.H1 := by
  intro n _ hg hr
  obtain ⟨A, hA, hpos⟩ := bcz_one_step_pos
  exact (ne_of_gt hpos) (one_step_null bcz_measurable hg hr A hA)
