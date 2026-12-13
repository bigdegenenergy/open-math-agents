import OMAStatements.S_mo_224470
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open OMA.S_mo_224470
open Set MeasureTheory

namespace OMA.P_mo_224470

lemma join_deriv {v p n : ℝ → ℝ} {x d : ℝ}
    (ep : ∀ y, 0 ≤ y → v y = p y) (en : ∀ y, y ≤ 0 → v y = n y)
    (hp : 0 ≤ x → HasDerivAt p d x) (hn : x ≤ 0 → HasDerivAt n d x) :
    HasDerivAt v d x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : HasDerivWithinAt v d (Iio 0) x :=
      (hn hx.le).hasDerivWithinAt.congr_of_mem
        (fun y hy => en y (mem_Iio.mp hy).le) hx
    exact h.hasDerivAt (Iio_mem_nhds hx)
  · have p0 : HasDerivWithinAt v d (Ici 0) 0 :=
      (hp le_rfl).hasDerivWithinAt.congr_of_mem ep (mem_Ici.mpr le_rfl)
    have n0 : HasDerivWithinAt v d (Iic 0) 0 :=
      (hn le_rfl).hasDerivWithinAt.congr_of_mem en (mem_Iic.mpr le_rfl)
    exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := (0 : ℝ)) ▸ n0.union p0)
  · have h : HasDerivWithinAt v d (Ioi 0) x :=
      (hp hx.le).hasDerivWithinAt.congr_of_mem
        (fun y hy => ep y (mem_Ioi.mp hy).le) hx
    exact h.hasDerivAt (Ioi_mem_nhds hx)

lemma reflect_deriv {g : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt g d (-x)) :
    HasDerivAt (fun y => g (-y)) (-d) x := by
  have hn : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' (x := x)).neg
  simpa [Function.comp_def] using h.comp x hn

end OMA.P_mo_224470

open OMA.P_mo_224470

theorem OMA.solution : type_of% @OMA.S_mo_224470.main := by
  intro L f u u' u'' hL hc hu hu' h0 hL' heq
  constructor
  · have cu : ContinuousOn u (Icc 0 L) :=
      fun x hx => (hu x hx).continuousAt.continuousWithinAt
    have cu' : ContinuousOn u' (Icc 0 L) :=
      fun x hx => (hu' x hx).continuousAt.continuousWithinAt
    have hcross :
        (∫ x in (0 : ℝ)..L, u x * u'' x) = -(∫ x in (0 : ℝ)..L, u' x ^ 2) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        (a := (0 : ℝ)) (b := L) (u := u) (v := u') (u' := u') (v' := u'')
        (fun x hx => (hu x (uIcc_of_le hL.le ▸ hx)).hasDerivWithinAt)
        (fun x hx => (hu' x (uIcc_of_le hL.le ▸ hx)).hasDerivWithinAt)
        (cu'.intervalIntegrable_of_Icc (μ := volume) hL.le) (hc.intervalIntegrable_of_Icc (μ := volume) hL.le)
      simpa [h0, hL', pow_two] using h
    have hdd : IntervalIntegrable (fun x => u'' x ^ 2) volume 0 L :=
      (hc.pow 2).intervalIntegrable_of_Icc hL.le
    have huu : IntervalIntegrable (fun x => u x ^ 2) volume 0 L :=
      (cu.pow 2).intervalIntegrable_of_Icc hL.le
    have hs : IntervalIntegrable (fun x => u'' x ^ 2 + u x ^ 2) volume 0 L := hdd.add huu
    have hm : IntervalIntegrable (fun x => 2 * (u x * u'' x)) volume 0 L :=
      ((cu.mul hc).const_mul 2).intervalIntegrable_of_Icc hL.le
    symm
    calc
      (∫ x in (0 : ℝ)..L, f x ^ 2) =
          ∫ x in (0 : ℝ)..L, (u'' x ^ 2 + u x ^ 2) - 2 * (u x * u'' x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        change f x ^ 2 = _
        rw [← heq x (uIcc_of_le hL.le ▸ hx)]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub hs hm,
          intervalIntegral.integral_add hdd huu, intervalIntegral.integral_const_mul, hcross]
        ring
  · dsimp only
    intro x hx
    have hpos (hx0 : 0 ≤ x) : x ∈ Icc 0 L := ⟨hx0, hx.2.le⟩
    have hneg (hx0 : x ≤ 0) : -x ∈ Icc 0 L := ⟨neg_nonneg.mpr hx0, by linarith [hx.1]⟩
    refine ⟨?_, ?_, heq |x| ⟨abs_nonneg x, (abs_lt.mpr hx).le⟩⟩
    · apply join_deriv (p := u) (n := fun y => u (-y))
      · intro y hy
        rw [abs_of_nonneg hy]
      · intro y hy
        rw [abs_of_nonpos hy]
      · intro hx0
        simpa only [if_pos hx0] using hu x (hpos hx0)
      · intro hx0
        have h := reflect_deriv (hu (-x) (hneg hx0))
        rcases hx0.lt_or_eq with hx0 | rfl
        · simpa only [if_neg (not_le.mpr hx0)] using h
        · simpa [h0] using h
    · apply join_deriv (p := u') (n := fun y => -u' (-y))
      · intro y hy
        exact if_pos hy
      · intro y hy
        rcases hy.lt_or_eq with hy | rfl
        · exact if_neg (not_le.mpr hy)
        · simp [h0]
      · intro hx0
        simpa only [abs_of_nonneg hx0] using hu' x (hpos hx0)
      · intro hx0
        simpa only [abs_of_nonpos hx0, neg_neg] using
          (reflect_deriv (hu' (-x) (hneg hx0))).fun_neg
