import OMAStatements.S_mo_201925
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas

open OMA.S_mo_201925

namespace OMA.P_mo_201925

lemma periodic_iterated {g : ℝ → ℝ} {T : ℝ} (hg : Function.Periodic g T) (j : ℕ) :
    Function.Periodic (iteratedDeriv j g) T := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [iteratedDeriv_succ]
    intro x
    have he : (fun y => iteratedDeriv j g (y + T)) = iteratedDeriv j g := funext ih
    rw [← deriv_comp_add_const, he]

lemma uniform_bound {g : ℝ → ℝ} {T : ℝ} (hT : T ≠ 0)
    (hp : Function.Periodic g T) (k : ℕ)
    (hc : ∀ j ≤ k, Continuous (iteratedDeriv j g)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ k, ∀ x, |iteratedDeriv j g x| ≤ B := by
  have single (j : ℕ) (hj : Continuous (iteratedDeriv j g)) :
      ∃ C : ℝ, ∀ x, |iteratedDeriv j g x| ≤ C := by
    obtain ⟨C, hC⟩ := ((periodic_iterated hp j).isBounded_of_continuous hT hj).exists_norm_le
    exact ⟨C, fun x => by simpa only [Real.norm_eq_abs] using hC _ (Set.mem_range_self x)⟩
  induction k with
  | zero =>
    obtain ⟨C, hlast⟩ := single 0 (hc 0 le_rfl)
    refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
    intro j hj x
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact (hlast x).trans (le_max_right ..)
  | succ k ih =>
    obtain ⟨C, hlast⟩ := single (k + 1) (hc _ le_rfl)
    obtain ⟨D, hD, hb⟩ := ih (fun j hj => hc j (hj.trans (Nat.le_succ k)))
    refine ⟨max D C, hD.trans_le (le_max_left ..), ?_⟩
    intro j hj x
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (hb j (Nat.le_of_lt_succ hj) x).trans (le_max_left ..)
    · exact (hlast x).trans (le_max_right ..)

end OMA.P_mo_201925

open OMA.P_mo_201925

theorem OMA.solution : type_of% @OMA.S_mo_201925.main := by
  intro k f σ hf hfC hσ hσC
  let T : ℝ := 2 * Real.pi
  let g : ℝ → ℝ := fun x => f x - avg f
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  have hT : T ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  have gC {n : WithTop ℕ∞} (hn : ContDiff ℝ n f) : ContDiff ℝ n g :=
    hn.sub contDiff_const
  have gc : Continuous g := (gC hfC).continuous
  have gInt (a b : ℝ) : IntervalIntegrable g MeasureTheory.volume a b := gc.intervalIntegrable a b
  have gp : Function.Periodic g T := fun x => congrArg (fun z => z - avg f) (hf x)
  have hzero : (∫ t in (0 : ℝ)..T, g t) = 0 := by
    change (∫ t in (0 : ℝ)..T, f t - avg f) = 0
    rw [intervalIntegral.integral_sub (hfC.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    change (∫ t in (0 : ℝ)..T, f t) - T * (T⁻¹ * ∫ t in (0 : ℝ)..T, f t) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hT, one_mul, sub_self]
  have Fp : Function.Periodic F T := by
    intro x
    change (∫ t in (0 : ℝ)..x + T, g t) = ∫ t in (0 : ℝ)..x, g t
    simpa only [zero_add, hzero, add_zero] using gp.intervalIntegral_add_eq_add 0 x gInt
  have hD (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (gInt 0 x)
      gc.aestronglyMeasurable.stronglyMeasurableAtFilter gc.continuousAt
  have hder : deriv F = g := funext fun x => (hD x).deriv
  have Fd : Differentiable ℝ F := fun x => (hD x).differentiableAt
  have Fc : ContDiff ℝ ((k : WithTop ℕ∞) + 1) F := by
    apply contDiff_succ_iff_deriv.mpr
    exact ⟨Fd, by simp, hder ▸ gC hfC⟩
  have Fnat : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F := by
    simpa only [Nat.cast_add, Nat.cast_one] using Fc
  have σnat (j : ℕ) : ContDiff ℝ (j : WithTop ℕ∞) σ :=
    contDiff_infty.mp hσC j
  have smooth {n : WithTop ℕ∞} (ε : ℝ) (hs : ContDiff ℝ n σ) (hF : ContDiff ℝ n F) :
      ContDiff ℝ n (petruninSmooth σ ε f) :=
    hs.add (contDiff_const.mul hF)
  constructor
  · intro ε hε
    refine ⟨?_, smooth ε (σnat _) Fnat, ?_, ?_⟩
    · intro x
      change σ (x + T) + ε * F (x + T) = σ x + ε * F x
      rw [hσ x, Fp x]
    · intro h
      have he : (fun x => ε⁻¹ * (petruninSmooth σ ε f x - σ x)) = F := by
        funext x
        change ε⁻¹ * (σ x + ε * F x - σ x) = F x
        rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]
      have hF : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) F :=
        he ▸ contDiff_const.mul (h.sub (σnat _))
      have hF' : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) F := by
        exact_mod_cast hF
      have hg : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g := hder ▸ hF'.deriv'
      have he' : (fun x => g x + avg f) = f := funext fun x => sub_add_cancel (f x) _
      exact he' ▸ hg.add contDiff_const
    · intro h
      apply smooth ε hσC
      exact contDiff_infty_iff_deriv.mpr ⟨Fd, hder ▸ gC h⟩
  · intro δ hδ hclose
    have hjn (j : ℕ) (hj : j ≤ k) : (j : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast hj.trans (Nat.le_succ k)
    obtain ⟨B, hB, hb⟩ := uniform_bound hT Fp k
      (fun j hj => Fnat.continuous_iteratedDeriv j (hjn j hj))
    refine ⟨δ / 2 / B, div_pos (by linarith) hB, ?_⟩
    intro ε hε hsmall j hj x
    have hFj := Fnat.of_le (hjn j hj)
    have hid : iteratedDeriv j (petruninSmooth σ ε f) x =
        iteratedDeriv j σ x + ε * iteratedDeriv j F x := by
      change iteratedDeriv j (fun y => σ y + ε * F y) x = _
      rw [iteratedDeriv_fun_add (σnat j).contDiffAt
        (contDiff_const.mul hFj).contDiffAt, iteratedDeriv_const_mul_field]
    have hprod : |ε * iteratedDeriv j F x| < δ / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb j hj x) hε.le).trans_lt
        ((lt_div_iff₀ hB).mp hsmall)
    rw [hid]
    calc
      |iteratedDeriv j σ x + ε * iteratedDeriv j F x - iteratedDeriv j f x| =
          |(iteratedDeriv j σ x - iteratedDeriv j f x) + ε * iteratedDeriv j F x| := by ring_nf
      _ ≤ |iteratedDeriv j σ x - iteratedDeriv j f x| +
          |ε * iteratedDeriv j F x| := abs_add_le _ _
      _ < δ := by linarith [hclose j hj x]
