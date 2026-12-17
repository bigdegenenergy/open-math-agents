import OMAReductions.R_mo_402126_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Lower speed bound for the star guardian with `n ≥ 3` stars.

Let `u i` be the outward direction of star `i` and `p i` its position. Put
`Φ = ∑ i, ⟪p i, u i⟫`. The directions are the `n`-th roots of unity, so `∑ i, u i = 0`. At the
reunion time all `p i` are equal, hence `Φ = 0`. At time `0` we have `p i = u i`, hence `Φ = n`.
A free star adds `⟪u i, u i⟫ = 1` to the derivative of `Φ`. The carried star adds
`⟪v, u i⟫ ≥ -g`. At most one star is carried, so the derivative is at least `n - 1 - g`.
If `g < n - 1` the derivative is nonnegative, and `Φ` cannot go from `n` to `0`.
-/

open OMA.S_mo_402126 (Plane outwardDirection starVelocity starPosition guardianPosition canReunite)
open MeasureTheory
open scoped Interval

namespace StarGuardianLower

/-- First coordinate of the outward direction of star `i`. -/
private noncomputable def cx (n : ℕ) (i : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ))

/-- Second coordinate of the outward direction of star `i`. -/
private noncomputable def sx (n : ℕ) (i : Fin n) : ℝ :=
  Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ))

private theorem dir_eq (n : ℕ) (i : Fin n) : outwardDirection i = (cx n i, sx n i) := rfl

private theorem unit_dir (n : ℕ) (i : Fin n) : cx n i ^ 2 + sx n i ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- The outward directions add up to zero. -/
private theorem dir_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ i : Fin n, cx n i = 0 ∧ ∑ i : Fin n, sx n i = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hsum := (Complex.isPrimitiveRoot_exp n hn0).geom_sum_eq_zero (by omega : 1 < n)
  have hterm : ∀ i : ℕ, Complex.exp (2 * Real.pi * Complex.I / n) ^ i =
      ((Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ)) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * (i : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    intro i
    rw [← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_range] at hsum
  have hsplit : (((∑ i : Fin n, cx n i : ℝ) : ℂ)) + ((∑ i : Fin n, sx n i : ℝ) : ℂ) * Complex.I
      = 0 := by
    rw [← hsum, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => rfl)
  have hre := congrArg Complex.re hsplit
  have him := congrArg Complex.im hsplit
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, mul_one, add_zero, Complex.zero_re, Complex.add_im,
    Complex.mul_im, zero_add, Complex.zero_im, sub_self] at hre him
  exact ⟨hre, him⟩

/-- Cauchy-Schwarz in the plane, for a unit vector and a vector of length `g`. -/
private theorem dot_lower (c s a b g : ℝ) (h1 : c ^ 2 + s ^ 2 = 1) (h2 : a ^ 2 + b ^ 2 = g ^ 2)
    (hg : 0 ≤ g) : -g ≤ c * a + s * b := by
  have key : (c * a + s * b) ^ 2 = (c ^ 2 + s ^ 2) * (a ^ 2 + b ^ 2) - (c * b - s * a) ^ 2 := by
    ring
  rw [h1, h2, one_mul] at key
  have hsq : (c * a + s * b) ^ 2 ≤ g ^ 2 := by
    rw [key]
    linarith [sq_nonneg (c * b - s * a)]
  exact (abs_le_of_sq_le_sq' hsq hg).1

/-- The projection of a plane vector on the outward direction of star `i`. -/
private noncomputable def proj (n : ℕ) (i : Fin n) : Plane →L[ℝ] ℝ :=
  cx n i • ContinuousLinearMap.fst ℝ ℝ ℝ + sx n i • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem proj_apply (n : ℕ) (i : Fin n) (p : Plane) :
    proj n i p = cx n i * p.1 + sx n i * p.2 := rfl

private theorem proj_dir (n : ℕ) (i : Fin n) : proj n i (outwardDirection i) = 1 := by
  rw [proj_apply, dir_eq, ← unit_dir n i]
  ring

theorem lower_bound (n : ℕ) (hn : 3 ≤ n) (g : ℝ) (hr : canReunite n g) : (n : ℝ) - 1 ≤ g := by
  obtain ⟨hg, T, v, c, hT, _, hint, hspeed, _, P, hP⟩ := hr
  by_contra! hlt
  obtain ⟨hc0, hs0⟩ := dir_sum n (by omega)
  let f : Fin n → ℝ → ℝ := fun i t => proj n i (starVelocity v c i t)
  have hi : ∀ i, IntervalIntegrable (f i) volume 0 T := fun i =>
    ⟨(proj n i).integrable_comp (hint i).1, (proj n i).integrable_comp (hint i).2⟩
  have hproj : ∀ i, (∫ t in (0 : ℝ)..T, f i t) =
      proj n i (∫ t in (0 : ℝ)..T, starVelocity v c i t) :=
    fun i => (proj n i).intervalIntegral_comp_comm (hint i)
  have hmeet : ∀ i, proj n i P = 1 + ∫ t in (0 : ℝ)..T, f i t := by
    intro i
    rw [hproj i, ← hP i, starPosition, map_add, proj_dir]
  have hsumP : ∑ i : Fin n, proj n i P = 0 := by
    simp only [proj_apply]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hc0, hs0]
    ring
  have htot : (∫ t in (0 : ℝ)..T, ∑ i : Fin n, f i t) = -(n : ℝ) := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    have h0 : ∑ i : Fin n, (1 + ∫ t in (0 : ℝ)..T, f i t) = 0 :=
      (Finset.sum_congr rfl (fun i _ => (hmeet i).symm)).trans hsumP
    rw [Finset.sum_add_distrib] at h0
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
    linarith
  have hpt : 0 ≤ᵐ[volume.restrict (Set.Icc 0 T)] fun t => ∑ i : Fin n, f i t := by
    filter_upwards [hspeed] with t ht
    change (0 : ℝ) ≤ ∑ i : Fin n, f i t
    have hb : ∀ i : Fin n, (1 : ℝ) - (if c t = some i then 1 + g else 0) ≤ f i t := by
      intro i
      by_cases h : c t = some i
      · have hfi : f i t = cx n i * (v t).1 + sx n i * (v t).2 := by
          simp only [f, starVelocity, h, if_true, proj_apply]
        rw [hfi, if_pos h]
        linarith [dot_lower (cx n i) (sx n i) (v t).1 (v t).2 g (unit_dir n i) ht hg]
      · have hfi : f i t = 1 := by
          simp only [f, starVelocity, h, if_false]
          exact proj_dir n i
        rw [hfi, if_neg h]
        linarith
    have hcarry : ∑ i : Fin n, (if c t = some i then 1 + g else 0) ≤ 1 + g := by
      cases hct : c t with
      | none =>
        simp only [reduceCtorEq, if_false, Finset.sum_const_zero]
        linarith
      | some j =>
        simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        exact le_refl _
    calc (0 : ℝ) ≤ ∑ i : Fin n, ((1 : ℝ) - (if c t = some i then 1 + g else 0)) := by
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          linarith
      _ ≤ ∑ i : Fin n, f i t := Finset.sum_le_sum (fun i _ => hb i)
  have hnonneg := intervalIntegral.integral_nonneg_of_ae_restrict hT.le hpt
  rw [htot] at hnonneg
  have hnpos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith

end StarGuardianLower

theorem OMA.solution : OMA.R_mo_402126_R1.H2 :=
  fun n hn g hr => StarGuardianLower.lower_bound n hn g hr
