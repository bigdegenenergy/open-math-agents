import OMAStatements.S_mo_132990
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_132990
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_132990.main := by
  constructor
  · intro lam hlam
    let a := Real.sqrt lam
    have ha : a ≠ 0 := Real.sqrt_ne_zero'.2 hlam
    have haa : a * a = lam := Real.mul_self_sqrt hlam.le
    let S : ℝ → ℝ := fun t => Real.sin (a * t) / a
    let C : ℝ → ℝ := fun t => Real.cos (a * t)
    let G : ℝ → ℝ := fun t => if 0 ≤ t then S t else 0
    let D : ℝ → ℝ := fun t => if 0 ≤ t then C t else 0
    change G 0 = 0 ∧
      (∀ t, 0 < t → HasDerivAt G (D t) t ∧ HasDerivAt D (-lam * G t) t) ∧
      (∀ t, t < 0 → HasDerivAt G (D t) t ∧ HasDerivAt D (-lam * G t) t) ∧
      Tendsto D (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto D (nhdsWithin 0 (Set.Iio 0)) (nhds 0)
    have hC (t : ℝ) : HasDerivAt C (-Real.sin (a * t) * a) t :=
      (Real.hasDerivAt_cos (a * t)).comp t (hasDerivAt_const_mul a)
    have hS (t : ℝ) : HasDerivAt S (C t) t := by
      have h := ((Real.hasDerivAt_sin (a * t)).comp t (hasDerivAt_const_mul a)).div_const a
      have hc : Real.cos (a * t) * a / a = C t := by
        dsimp [C]
        field_simp [ha]
      rw [hc] at h
      exact h
    refine ⟨by simp [G, S], ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hG : G =ᶠ[nhds t] S := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact if_pos (show 0 < s from hs).le
      have hD : D =ᶠ[nhds t] C := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact if_pos (show 0 < s from hs).le
      have hd : D t = C t := if_pos ht.le
      have hg : G t = S t := if_pos ht.le
      rw [hd, hg]
      refine ⟨(hS t).congr_of_eventuallyEq hG, ?_⟩
      have he : -Real.sin (a * t) * a = -lam * S t := by
        change -Real.sin (a * t) * a = -lam * (Real.sin (a * t) / a)
        rw [← haa]
        field_simp [ha]
        <;> ring
      rw [← he]
      exact (hC t).congr_of_eventuallyEq hD
    · intro t ht
      have hG : G =ᶠ[nhds t] (0 : ℝ → ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact if_neg (not_le.mpr (show s < 0 from hs))
      have hD : D =ᶠ[nhds t] (0 : ℝ → ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact if_neg (not_le.mpr (show s < 0 from hs))
      have hd : D t = 0 := if_neg (not_le.mpr ht)
      have hg : G t = 0 := if_neg (not_le.mpr ht)
      rw [hd, hg, mul_zero]
      have hz : HasDerivAt (0 : ℝ → ℝ) 0 t := hasDerivAt_zero t
      exact ⟨hz.congr_of_eventuallyEq hG, hz.congr_of_eventuallyEq hD⟩
    · have hD : C =ᶠ[nhdsWithin 0 (Set.Ioi 0)] D := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (if_pos (show 0 < s from hs).le).symm
      apply Tendsto.congr' hD
      have h : Tendsto C (nhdsWithin 0 (Set.Ioi 0)) (nhds (C 0)) :=
        (hC 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [C, mul_zero, Real.cos_zero] using h
    · have hD : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhdsWithin 0 (Set.Iio 0)] D := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (if_neg (not_le.mpr (show s < 0 from hs))).symm
      exact Tendsto.congr' hD tendsto_const_nhds
  · intro lam t ψ ψ' ψ'' hlam hψ hψ'
    let a := Real.sqrt lam
    have ha : a * a = lam := Real.mul_self_sqrt hlam.le
    constructor
    · change HasDerivAt (fun s => ψ (a * s)) (a * ψ' (a * t)) t
      rw [mul_comm a (ψ' (a * t))]
      exact hψ.comp t (hasDerivAt_const_mul a)
    · refine ⟨?_, by ring⟩
      have h := (hψ'.comp t (hasDerivAt_const_mul a)).const_mul a
      have he : a * (ψ'' (a * t) * a) = lam * ψ'' (a * t) := by
        rw [← ha]
        ring
      rw [he] at h
      exact h
