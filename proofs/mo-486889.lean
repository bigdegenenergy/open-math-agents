import OMAStatements.S_mo_486889
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set

theorem OMA.solution : type_of% @OMA.S_mo_486889.main := by
  intro f hf x
  have hanti : Antitone f :=
    antitone_of_hasDerivAt_nonpos hf (fun t => neg_nonpos.mpr (sq_nonneg (f t)))
  have hstep {a b : ℝ} (hab : a < b)
      (hnz : ∀ t ∈ Icc a b, f t ≠ 0) : (f b)⁻¹ - (f a)⁻¹ = b - a := by
    have hcont : ContinuousOn f (Icc a b) :=
      fun t _ => (hf t).continuousAt.continuousWithinAt
    have hinv (t : ℝ) (ht : t ∈ Ioo a b) :
        HasDerivAt (fun y => (f y)⁻¹) 1 t := by
      have ht0 := hnz t ⟨ht.1.le, ht.2.le⟩
      simpa [ht0] using (hf t).fun_inv ht0
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t => (f t)⁻¹) (fun _ => 1) hab
        (hcont.inv₀ hnz) hinv
    have hdiff := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
    simpa using hdiff.symm
  rcases lt_trichotomy (f x) 0 with hx | hx | hx
  · let b := x - (f x)⁻¹
    have hneg : (f x)⁻¹ < 0 := inv_lt_zero.mpr hx
    have hb : x < b := by
      dsimp [b]
      linarith
    have hnz (t : ℝ) (ht : t ∈ Icc x b) : f t ≠ 0 :=
      ne_of_lt ((hanti ht.1).trans_lt hx)
    have hdiff := hstep hb hnz
    dsimp [b] at hdiff
    have hzero : (f b)⁻¹ = 0 := by
      change (f b)⁻¹ - (f x)⁻¹ = x - (f x)⁻¹ - x at hdiff
      linarith
    exact (inv_ne_zero (hnz b ⟨hb.le, le_rfl⟩) hzero).elim
  · exact hx
  · let a := x - (f x)⁻¹
    have hpos : 0 < (f x)⁻¹ := inv_pos.mpr hx
    have ha : a < x := by
      dsimp [a]
      linarith
    have hnz (t : ℝ) (ht : t ∈ Icc a x) : f t ≠ 0 :=
      ne_of_gt (hx.trans_le (hanti ht.2))
    have hdiff := hstep ha hnz
    have hzero : (f a)⁻¹ = 0 := by
      change (f x)⁻¹ - (f a)⁻¹ = x - (x - (f x)⁻¹) at hdiff
      linarith
    exact (inv_ne_zero (hnz a ⟨le_rfl, ha.le⟩) hzero).elim
