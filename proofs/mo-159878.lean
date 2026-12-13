import OMAStatements.S_mo_159878
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Floor.Ring

open OMA.S_mo_159878
open Filter Set
open scoped Topology

namespace OMA.P_mo_159878

noncomputable def amp (t : ℝ) : ℝ :=
  if t⁻¹ = (⌊t⁻¹⌋ : ℝ) then 0 else ((⌊t⁻¹⌋ : ℝ) + 1) * Real.exp (-t)

noncomputable def u (t x : ℝ) : ℝ := amp t * Real.cos x

lemma on_band {t : ℝ} {n : ℤ} (hl : (n : ℝ) < t⁻¹)
    (hr : t⁻¹ < (n : ℝ) + 1) (x : ℝ) :
    u t x = ((n : ℝ) + 1) * Real.exp (-t) * Real.cos x := by
  have hf : ⌊t⁻¹⌋ = n := Int.floor_eq_iff.mpr ⟨hl.le, hr⟩
  simp [u, amp, hf, ne_of_gt hl]

lemma dx (t : ℝ) :
    (fun r => deriv (fun y => u t y) r) = fun r => amp t * (-Real.sin r) := by
  funext r
  exact ((Real.hasDerivAt_cos r).const_mul (amp t)).deriv

lemma dxx (t x : ℝ) :
    deriv (fun r => deriv (fun y => u t y) r) x = -(amp t * Real.cos x) := by
  rw [dx]
  simpa only [Pi.neg_apply, mul_neg] using ((Real.hasDerivAt_sin x).neg.const_mul (amp t)).deriv

lemma dt (t x : ℝ) (ht : 0 < t) :
    deriv (fun s => u s x) t = -(amp t * Real.cos x) := by
  let n : ℤ := ⌊t⁻¹⌋
  have hr : t⁻¹ < (n : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases he : t⁻¹ = (n : ℝ)
  · have hz : amp t = 0 := if_pos he
    rw [hz, zero_mul, neg_zero]
    by_cases hx : Real.cos x = 0
    · simp [u, hx]
    · apply deriv_zero_of_not_differentiableAt
      intro hd
      have htinv : t⁻¹ ≠ 0 := inv_ne_zero ht.ne'
      have hleft : Tendsto (fun z : ℝ => u z⁻¹ x) (𝓝[>] t⁻¹) (𝓝 (u t x)) := by
        have hi : Tendsto (fun z : ℝ => z⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
          simpa only [inv_inv] using tendsto_inv₀ htinv
        exact (hd.continuousAt.tendsto.comp hi).mono_left nhdsWithin_le_nhds
      have hright : Tendsto (fun z : ℝ => ((n : ℝ) + 1) * Real.exp (-z⁻¹) * Real.cos x)
          (𝓝[>] t⁻¹) (𝓝 (((n : ℝ) + 1) * Real.exp (-t) * Real.cos x)) := by
        have hc : ContinuousAt
            (fun z : ℝ => ((n : ℝ) + 1) * Real.exp (-z⁻¹) * Real.cos x) t⁻¹ := by
          fun_prop (disch := exact htinv)
        simpa only [inv_inv] using hc.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi t⁻¹))
      have heq : (fun z : ℝ => u z⁻¹ x) =ᶠ[𝓝[>] t⁻¹]
          (fun z : ℝ => ((n : ℝ) + 1) * Real.exp (-z⁻¹) * Real.cos x) := by
        filter_upwards [Ioo_mem_nhdsGT hr] with z hz'
        exact on_band (by simpa only [inv_inv, ← he] using hz'.1)
          (by simpa only [inv_inv] using hz'.2) x
      have hzero := tendsto_nhds_unique_of_eventuallyEq hleft hright heq
      rw [u, hz, zero_mul] at hzero
      have hn : 0 < (n : ℝ) + 1 := by rw [← he]; positivity
      exact (mul_ne_zero (mul_ne_zero hn.ne' (Real.exp_pos _).ne') hx) hzero.symm
  · have hl : (n : ℝ) < t⁻¹ := lt_of_le_of_ne (Int.floor_le _) (Ne.symm he)
    have heq : (fun s => u s x) =ᶠ[𝓝 t]
        (fun s => ((n : ℝ) + 1) * Real.exp (-s) * Real.cos x) := by
      filter_upwards [(tendsto_inv₀ ht.ne') (Ioo_mem_nhds hl hr)] with s hs
      exact on_band hs.1 hs.2 x
    have hd := ((hasDerivAt_neg' (x := t)).exp.const_mul ((n : ℝ) + 1)).mul_const
      (Real.cos x)
    have h := (hd.congr_of_eventuallyEq heq).deriv
    simpa [amp, show t⁻¹ ≠ (⌊t⁻¹⌋ : ℝ) from he] using h

end OMA.P_mo_159878

open OMA.P_mo_159878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159878.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 1 zero_lt_one u
    ⟨0, fun x _ => by simp [u, amp]⟩
    (fun t ht x _ => by rw [dt t x ht.1, dxx, sub_self])
    (fun t _ => by simp [congrFun (dx t), Real.sin_pi])
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 * M / Real.exp (-1)))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnM : 2 * M < (n : ℝ) * Real.exp (-1) :=
    (div_lt_iff₀ (Real.exp_pos _)).mp ((le_max_right _ _).trans_lt hn)
  let t : ℝ := ((n : ℝ) + 1 / 2)⁻¹
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hx : Real.pi / 3 ∈ Ioo (0 : ℝ) Real.pi := by
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hband := on_band (t := t) (n := (n : ℤ))
    (by simp only [t, inv_inv, Int.cast_natCast]; linarith)
    (by simp only [t, inv_inv, Int.cast_natCast]; linarith) (Real.pi / 3)
  have hb := hM t ht (Real.pi / 3) hx
  rw [dt t _ ht.1, abs_neg] at hb
  change |u t (Real.pi / 3)| ≤ M at hb
  rw [hband, Int.cast_natCast, Real.cos_pi_div_three, abs_of_nonneg (by positivity)] at hb
  have hexp : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
  have hprod : (n : ℝ) * Real.exp (-1) ≤ ((n : ℝ) + 1) * Real.exp (-t) :=
    mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
  linarith
