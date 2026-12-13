import OMAStatements.S_mo_473015
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

-- Credit: @bigdegenenergy

open MeasureTheory Set

private lemma periodic_parts (f : ℝ → ℝ) (a : ℝ)
    (hp : ∀ t, f (t + 1) = f t) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ (deriv f)) (hc : Continuous (deriv (deriv f))) :
    (∫ t in a..a + 1, f t * deriv (deriv f) t) =
      -(∫ t in a..a + 1, (deriv f t) ^ 2) := by
  have hshift : (fun t => f (t + 1)) = f := funext hp
  have hdp : deriv f (a + 1) = deriv f a := by
    rw [← deriv_comp_add_const (f := f) (x := a) (a := 1), hshift]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := a + 1)
    (fun t _ => (hf t).hasDerivAt) (fun t _ => (hg t).hasDerivAt)
    (hg.continuous.intervalIntegrable a (a + 1)) (hc.intervalIntegrable a (a + 1))
  simpa only [hp a, hdp, sub_self, zero_sub, pow_two] using h

private lemma zero_of_double_integral (g : ℝ → ℝ → ℝ) (a b : ℝ)
    (hc : Continuous g.uncurry) (hn : ∀ x y, 0 ≤ g x y)
    (hz : (∫ y in b..b + 1, ∫ x in a..a + 1, g x y) = 0) : g a b = 0 := by
  have ha : a < a + 1 := lt_add_of_pos_right a zero_lt_one
  have hb : b < b + 1 := lt_add_of_pos_right b zero_lt_one
  by_contra hne
  have hx : 0 < ∫ x in a..a + 1, g x b :=
    intervalIntegral.integral_pos ha
      (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun x _ => hn x b) ⟨a, ⟨le_rfl, ha.le⟩, lt_of_le_of_ne (hn a b) (Ne.symm hne)⟩
  have hcont : Continuous (fun y => ∫ x in a..a + 1, g x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x => g x y) (hc.comp continuous_swap) a (a + 1)
  have hy : 0 < ∫ y in b..b + 1, ∫ x in a..a + 1, g x y :=
    intervalIntegral.integral_pos hb hcont.continuousOn
      (fun y _ => intervalIntegral.integral_nonneg_of_forall ha.le (fun x => hn x y))
      ⟨b, ⟨le_rfl, hb.le⟩, hx⟩
  exact (ne_of_gt hy) hz

private lemma fiber_deriv_zero (v : ℝ → ℝ → ℝ)
    (px : ∀ x y, v (x + 1) y = v x y) (py : ∀ x y, v x (y + 1) = v x y)
    (dx : ∀ y, Differentiable ℝ (fun x => v x y))
    (dxx : ∀ y, Differentiable ℝ (deriv (fun x => v x y)))
    (dy : ∀ x, Differentiable ℝ (v x))
    (dyy : ∀ x, Differentiable ℝ (deriv (v x)))
    (cv : Continuous v.uncurry)
    (cx : Continuous (fun p : ℝ × ℝ => deriv (fun t => v t p.2) p.1))
    (cxx : Continuous (fun p : ℝ × ℝ => deriv (deriv (fun t => v t p.2)) p.1))
    (cyy : Continuous (fun p : ℝ × ℝ => deriv (deriv (v p.1)) p.2))
    (lap : ∀ x y, deriv (deriv (fun t => v t y)) x + deriv (deriv (v x)) y = 0)
    (a b : ℝ) : deriv (fun x => v x b) a = 0 := by
  let A := fun x y => v x y * deriv (deriv (fun t => v t y)) x
  let B := fun x y => v x y * deriv (deriv (v x)) y
  let G := fun x y => deriv (fun t => v t y) x ^ 2
  let H := fun x y => deriv (v x) y ^ 2
  have hAB (x y : ℝ) : A x y = -B x y := by
    dsimp [A, B]
    rw [eq_neg_of_add_eq_zero_left (lap x y), mul_neg]
  have hIx (y : ℝ) : (∫ x in a..a + 1, A x y) = -(∫ x in a..a + 1, G x y) :=
    periodic_parts (fun x => v x y) a (fun x => px x y) (dx y) (dxx y)
      (cxx.comp (continuous_id.prodMk continuous_const))
  have hIy (x : ℝ) : (∫ y in b..b + 1, B x y) = -(∫ y in b..b + 1, H x y) :=
    periodic_parts (v x) b (py x) (dy x) (dyy x)
      (cyy.comp (continuous_const.prodMk continuous_id))
  have hB : IntegrableOn B.uncurry (uIoc a (a + 1) ×ˢ uIoc b (b + 1)) :=
    ((cv.mul cyy).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  -- Harmonicity and integration by parts make the two nonnegative energies negatives of one another.
  have henergy : (∫ y in b..b + 1, ∫ x in a..a + 1, G x y) =
      -(∫ x in a..a + 1, ∫ y in b..b + 1, H x y) := by
    calc
      _ = -(∫ y in b..b + 1, ∫ x in a..a + 1, A x y) := by
        simp only [hIx, intervalIntegral.integral_neg, neg_neg]
      _ = ∫ y in b..b + 1, ∫ x in a..a + 1, B x y := by
        simp only [hAB, intervalIntegral.integral_neg, neg_neg]
      _ = ∫ x in a..a + 1, ∫ y in b..b + 1, B x y :=
        (intervalIntegral_intervalIntegral_swap hB).symm
      _ = _ := by simp only [hIy, intervalIntegral.integral_neg]
  have ha : a ≤ a + 1 := le_add_of_nonneg_right zero_le_one
  have hb : b ≤ b + 1 := le_add_of_nonneg_right zero_le_one
  have hg : ∀ x y, 0 ≤ G x y := fun x y => sq_nonneg _
  have hG : 0 ≤ ∫ y in b..b + 1, ∫ x in a..a + 1, G x y :=
    intervalIntegral.integral_nonneg_of_forall hb fun y =>
      intervalIntegral.integral_nonneg_of_forall ha fun x => hg x y
  have hH : 0 ≤ ∫ x in a..a + 1, ∫ y in b..b + 1, H x y :=
    intervalIntegral.integral_nonneg_of_forall ha fun x =>
      intervalIntegral.integral_nonneg_of_forall hb fun y => sq_nonneg _
  have hzero := zero_of_double_integral G a b (cx.pow 2) hg
    (le_antisymm (henergy.le.trans (neg_nonpos.mpr hH)) hG)
  simpa only [G, pow_two, mul_eq_zero, or_self] using hzero

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473015.main) := by
  rintro ⟨s₀, u, px, py, reg, lap, hmix⟩
  have hconst (x s : ℝ) : u x 0 s = u 0 0 s := by
    obtain ⟨dx, dxx, dy, dyy, cv, cx, _, cxx, cyy⟩ := reg s
    refine is_const_of_deriv_eq_zero (dx 0) (fun a => ?_) x 0
    exact fiber_deriv_zero (fun x y => u x y s) (fun x y => px x y s)
      (fun x y => py x y s) dx dxx dy dyy cv cx cxx cyy (fun x y => lap x y s) a 0
  have heq : (fun x => deriv (fun s => u x 0 s) s₀) =
      (fun _ : ℝ => deriv (fun s => u 0 0 s) s₀) := by
    funext x
    rw [show (fun s => u x 0 s) = (fun s => u 0 0 s) from funext (hconst x)]
  rw [heq, deriv_const] at hmix
  exact zero_ne_one hmix
