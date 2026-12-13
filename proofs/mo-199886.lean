import OMAStatements.S_mo_199886

open OMA.S_mo_199886
open MeasureTheory Set

namespace OMA.P_mo_199886

theorem nonpos_at_origin {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hzero : ∀ ε : ℝ, 0 < ε → ε < δ₀ →
      (∫ t in univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε), f t) = 0) :
    f 0 ≤ 0 := by
  by_contra! hpos
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt
    (f 0 / 2) (half_pos hpos)
  let ε := min r δ₀ / 2
  have hε : 0 < ε := half_pos (lt_min hr hδ₀)
  have hεr : ε < r :=
    (half_lt_self (lt_min hr hδ₀)).trans_le (min_le_left _ _)
  have hεδ : ε < δ₀ :=
    (half_lt_self (lt_min hr hδ₀)).trans_le (min_le_right _ _)
  let cube : Set (Fin m → ℝ) := univ.pi (fun _ => Icc 0 ε)
  have hcompact : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hbound : ∀ t ∈ cube, f 0 / 2 ≤ f t := by
    intro t ht
    have hd : dist t 0 < r := by
      refine (dist_pi_lt_iff hr).2 fun i => ?_
      have hi : t i ∈ Icc (0 : ℝ) ε := ht i (mem_univ i)
      simpa [Real.dist_eq, abs_of_nonneg hi.1] using hi.2.trans_lt hεr
    have h := hclose hd
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  have hmono := setIntegral_mono_on (μ := volume)
    (continuous_const.continuousOn.integrableOn_compact hcompact)
    (hf.continuousOn.integrableOn_compact hcompact) hcompact.measurableSet hbound
  have hz : (∫ t in cube, f t) = 0 := hzero ε hε hεδ
  rw [hz, setIntegral_const, smul_eq_mul] at hmono
  have hvol : 0 < volume.real cube := by
    change 0 < (volume (univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε))).toReal
    rw [pi_univ_Icc, Real.volume_Icc_pi_toReal (fun _ => hε.le)]
    simp only [sub_zero]
    exact Finset.prod_pos fun _ _ => hε
  exact (not_lt_of_ge hmono) (mul_pos hvol (half_pos hpos))

end OMA.P_mo_199886

theorem OMA.solution : type_of% @OMA.S_mo_199886.main := by
  intro n m α x₀ v hα
  rintro ⟨δ₀, hδ₀, hzero⟩
  let f : (Fin m → ℝ) → ℝ := fun t => α (x₀ + ∑ i, t i • v i) v
  have hf : Continuous f := hα.comp <| continuous_const.add <|
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have h₁ := OMA.P_mo_199886.nonpos_at_origin hf hδ₀ hzero
  have h₂ := OMA.P_mo_199886.nonpos_at_origin hf.neg hδ₀ (by
    intro ε hε hεδ
    change (∫ t in univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε), -f t) = 0
    rw [integral_neg, hzero ε hε hεδ, neg_zero])
  have hz : f 0 = 0 := le_antisymm h₁ (neg_nonpos.mp h₂)
  simpa [f] using hz
