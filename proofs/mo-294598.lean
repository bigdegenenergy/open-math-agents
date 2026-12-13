import OMAStatements.S_mo_294598

open OMA.S_mo_294598
open Set MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_294598.main := by
  intro a b ρ ρ' ha hab hρa hρb hρ hcρ
  let L := Real.log (b / a)
  change (1 / L ≤ ∫ t in a..b, t * (ρ' t) ^ 2) ∧
    ((∫ t in a..b, t * (ρ' t) ^ 2) = 1 / L ↔
      ∀ t ∈ Icc a b, ρ t = Real.log (b / t) / L)
  have hb : 0 < b := ha.trans hab
  have hL : L ≠ 0 := (Real.log_pos ((lt_div_iff₀ ha).2 (by simpa using hab))).ne'
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := ha.trans_le ht.1
  let g (t : ℝ) := (Real.log b - Real.log t) / L
  let d (t : ℝ) := ρ' t + t⁻¹ / L
  let E (t : ℝ) := t * (ρ' t) ^ 2
  let S (t : ℝ) := t * (d t) ^ 2
  have hg (t : ℝ) (ht : t ∈ Icc a b) : g t = Real.log (b / t) / L := by
    simp only [g, Real.log_div hb.ne' (hpos t ht).ne']
  have hga : g a = 1 := by
    rw [hg a ⟨le_rfl, hab.le⟩]
    exact div_self hL
  have hdg (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g (-t⁻¹ / L) t :=
    ((Real.hasDerivAt_log (hpos t ht).ne').const_sub (Real.log b)).div_const L
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun x => ρ x - g x) (d t) t := by
    simpa only [d, neg_div, sub_neg_eq_add] using (show HasDerivAt (fun x => ρ x - g x) (ρ' t - (-t⁻¹ / L)) t from
      (hρ t ht).sub (hdg t ht))
  have hcinv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne')
  have hcd : ContinuousOn d (Icc a b) := hcρ.add (hcinv.div_const L)
  have hcE : ContinuousOn E (Icc a b) := continuousOn_id.mul (hcρ.pow 2)
  have hcS : ContinuousOn S (Icc a b) := continuousOn_id.mul (hcd.pow 2)
  have intρ : (∫ t in a..b, ρ' t) = -1 := by
    rw [integral_eq_sub_of_hasDerivAt (by simpa only [uIcc_of_le hab.le] using hρ)
      (hcρ.intervalIntegrable_of_Icc hab.le), hρa, hρb, zero_sub]
  have intinv : (∫ t in a..b, t⁻¹) = L := by
    rw [integral_eq_sub_of_hasDerivAt (fun t ht =>
      Real.hasDerivAt_log (hpos t (uIcc_of_le hab.le ▸ ht)).ne')
      (hcinv.intervalIntegrable_of_Icc hab.le)]
    exact (Real.log_div hb.ne' ha.ne').symm
  have hsplit : (∫ t in a..b, S t) = (∫ t in a..b, E t) - 1 / L := by
    calc
      (∫ t in a..b, S t) =
          (∫ t in a..b, (E t + (2 / L) * ρ' t) + (1 / L ^ 2) * t⁻¹) := by
        apply integral_congr
        rw [uIcc_of_le hab.le]
        intro t ht
        have ht₀ := (hpos t ht).ne'
        dsimp only [S, E, d]
        field_simp <;> ring
      _ = (∫ t in a..b, E t) - 1 / L := by
        have h₁ : IntervalIntegrable (fun t => (2 / L) * ρ' t) volume a b := (continuousOn_const.mul hcρ :
          ContinuousOn (fun t => (2 / L) * ρ' t) (Icc a b)).intervalIntegrable_of_Icc hab.le
        have h₂ : IntervalIntegrable (fun t => (1 / L ^ 2) * t⁻¹) volume a b := (continuousOn_const.mul hcinv :
          ContinuousOn (fun t => (1 / L ^ 2) * t⁻¹) (Icc a b)).intervalIntegrable_of_Icc hab.le
        rw [integral_add ((hcE.intervalIntegrable_of_Icc hab.le).add h₁) h₂,
          integral_add (hcE.intervalIntegrable_of_Icc hab.le) h₁,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intρ, intinv]
        field_simp <;> ring
  have hnonneg (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ S t :=
    mul_nonneg (hpos t ht).le (sq_nonneg _)
  refine ⟨sub_nonneg.mp (hsplit ▸ integral_nonneg hab.le hnonneg), ?_⟩
  change ((∫ t in a..b, E t) = 1 / L) ↔ _
  constructor
  · intro heq
    have hz : (∫ t in a..b, S t) = 0 := by rw [hsplit, heq, sub_self]
    have hdz (t : ℝ) (ht : t ∈ Icc a b) : d t = 0 := by
      by_contra hne
      have hpositive := integral_pos hab hcS
        (fun x hx => hnonneg x ⟨hx.1.le, hx.2⟩)
        ⟨t, ht, mul_pos (hpos t ht) (sq_pos_of_ne_zero hne)⟩
      rw [hz] at hpositive
      exact (lt_irrefl 0) hpositive
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
    have hFTC : (∫ x in a..t, d x) = (ρ t - g t) - (ρ a - g a) := by
      refine integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hsub ?_))
        ((hcd.mono hsub).intervalIntegrable_of_Icc ht.1)
      simpa only [uIcc_of_le ht.1] using hx
    have hzero : (∫ x in a..t, d x) = 0 := by
      calc
        (∫ x in a..t, d x) = ∫ _ in a..t, (0 : ℝ) := by
          apply integral_congr
          rw [uIcc_of_le ht.1]
          exact fun x hx => hdz x (hsub hx)
        _ = 0 := by simp
    rw [hzero, hρa, hga, sub_self, sub_zero] at hFTC
    exact (sub_eq_zero.mp hFTC.symm).trans (hg t ht)
  · intro heq
    have hmatch : EqOn (fun x => ρ x - g x) (fun _ => (0 : ℝ)) (Icc a b) := by
      intro t ht
      exact sub_eq_zero.mpr ((heq t ht).trans (hg t ht).symm)
    have hz : (∫ t in a..b, S t) = 0 := by
      calc
        (∫ t in a..b, S t) = ∫ _ in a..b, (0 : ℝ) := by
          apply integral_congr
          rw [uIcc_of_le hab.le]
          intro t ht
          have huniq := uniqueDiffOn_Icc hab t ht
          have hconst : HasDerivWithinAt (fun x => ρ x - g x) 0 (Icc a b) t :=
            (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_mem hmatch ht
          have hdz : d t = 0 :=
            ((hd t ht).hasDerivWithinAt.derivWithin huniq).symm.trans
              (hconst.derivWithin huniq)
          simp [S, hdz]
        _ = 0 := by simp
    exact sub_eq_zero.mp (hsplit.symm.trans hz)
