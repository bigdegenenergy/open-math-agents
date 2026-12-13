import OMAStatements.S_mo_396510
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic

open OMA.S_mo_396510
open scoped ContDiff BigOperators Topology
open Filter

namespace OMA.P_mo_396510

theorem affineDeriv (c d x : ℝ) : HasDerivAt (fun y => c * y + d) c x :=
  (hasDerivAt_const_mul c).add_const d

theorem affineProduct (c d : ℝ) (n : ℕ) (g : ℝ → ℝ) (x : ℝ)
    (hg : ContDiffAt ℝ (n + 1 : ℕ) g x) :
    iteratedDeriv (n + 1) (fun y => (c * y + d) * g y) x =
      (c * x + d) * iteratedDeriv (n + 1) g x + (n + 1 : ℝ) * c * iteratedDeriv n g x := by
  have ha : ContDiffAt ℝ (n + 1 : ℕ) (fun y => c * y + d) x := by fun_prop
  have hd : deriv (fun y => c * y + d) = fun _ : ℝ => c :=
    funext fun y => (affineDeriv c d y).deriv
  rw [iteratedDeriv_fun_mul ha hg, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∀ i : ℕ, iteratedDeriv (1 + (i + 1)) (fun y => c * y + d) x = 0 := by
    intro i
    rw [show 1 + (i + 1) = i + 1 + 1 by omega, iteratedDeriv_succ', hd, iteratedDeriv_const]
    simp
  simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  simp [iteratedDeriv_one, hd, Nat.choose_one_right] <;> ring_nf
  have hz (i : ℕ) : iteratedDeriv (2 + i) (fun y => c * y + d) x = 0 := by
    rw [show 2 + i = 1 + (i + 1) by omega, hzero]
  simp [hz]

theorem smoothZpow {g : ℝ → ℝ} {x : ℝ} {r : ℕ∞ω}
    (hg : ContDiffAt ℝ r g x) (hx : g x ≠ 0) (k : ℤ) :
    ContDiffAt ℝ r (fun y => g y ^ k) x := by
  cases k with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hg.pow m
  | negSucc m =>
    rw [show (fun y => g y ^ (Int.negSucc m)) = (fun y => g y ^ (m + 1))⁻¹ from
      funext fun y => zpow_negSucc (g y) m]
    exact (hg.pow (m + 1)).inv (pow_ne_zero _ hx)

theorem mulZpow {x : ℝ} (hx : x ≠ 0) (k : ℤ) : x * x ^ (k - 1) = x ^ k := by
  calc
    x * x ^ (k - 1) = x ^ (1 : ℤ) * x ^ (k - 1) := by rw [zpow_one]
    _ = x ^ (1 + (k - 1)) := (zpow_add₀ hx _ _).symm
    _ = x ^ k := by congr 1 <;> omega

end OMA.P_mo_396510

open OMA.P_mo_396510

theorem OMA.solution : type_of% @OMA.S_mo_396510.main := by
  intro a b c d hab f hf n
  let L (x : ℝ) := c * x + d
  let G (x : ℝ) := (a * x + b) / L x
  let T (m : ℕ) (x : ℝ) := L x ^ ((m : ℤ) - 1) * f (G x)
  let U (m : ℕ) (x : ℝ) := L x ^ (-(m : ℤ) - 1) * iteratedDeriv m f (G x)
  change ∀ x, L x ≠ 0 → iteratedDeriv n (T n) x = U n x
  have hL : ContDiff ℝ ⊤ L := by dsimp [L]; fun_prop
  induction n with
  | zero => intro x hx; simp [T, U]
  | succ n ih =>
    intro x hx
    have hnz := hL.continuous.continuousAt.eventually_ne hx
    have hdL : HasDerivAt L c x := affineDeriv c d x
    have hdG : HasDerivAt G (L x ^ (-2 : ℤ)) x := by
      have hnum : a * L x - (a * x + b) * c = 1 := by
        dsimp [L]
        linear_combination hab
      have h := (affineDeriv a b x).fun_div hdL hx
      rw [hnum, one_div] at h
      rw [show L x ^ (-2 : ℤ) = (L x ^ (2 : ℕ))⁻¹ from zpow_negSucc (L x) 1]
      exact h
    have hG : ContDiffAt ℝ ⊤ G x := by
      have hN : ContDiffAt ℝ ⊤ (fun y => a * y + b) x := by fun_prop
      exact hN.div hL.contDiffAt hx
    have hT : ContDiffAt ℝ (n + 1 : ℕ) (T n) x :=
      ((smoothZpow hL.contDiffAt hx _).mul (hf.contDiffAt.comp x hG)).of_le le_top
    have hstep : T (n + 1) =ᶠ[𝓝 x] (fun y => (c * y + d) * T n y) := by
      filter_upwards [hnz] with y hy
      change L y ^ ((↑(n + 1) : ℤ) - 1) * f (G y) =
        L y * (L y ^ ((n : ℤ) - 1) * f (G y))
      rw [← mul_assoc, mulZpow hy]
      simp
    have hlocal : iteratedDeriv n (T n) =ᶠ[𝓝 x] U n := by
      filter_upwards [hnz] with y hy
      exact ih y hy
    let k : ℤ := -(n : ℤ) - 1
    have hdP := (hasDerivAt_zpow k (L x) (Or.inl hx)).comp x hdL
    have hdF : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (G x)) (G x) := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv n (by simp) (G x)).hasDerivAt
    have hdU : HasDerivAt (U n)
        ((k : ℝ) * L x ^ (k - 1) * c * iteratedDeriv n f (G x) +
          L x ^ k * (iteratedDeriv (n + 1) f (G x) * L x ^ (-2 : ℤ))) x := by
      exact hdP.fun_mul (hdF.comp x hdG)
    have hdT := (hdU.congr_of_eventuallyEq hlocal).deriv
    rw [hstep.iteratedDeriv_eq (n + 1), affineProduct c d n (T n) x hT, ih x hx]
    rw [iteratedDeriv_succ, hdT]
    change L x * ((k : ℝ) * L x ^ (k - 1) * c * iteratedDeriv n f (G x) +
        L x ^ k * (iteratedDeriv (n + 1) f (G x) * L x ^ (-2 : ℤ))) +
      (n + 1 : ℝ) * c * (L x ^ k * iteratedDeriv n f (G x)) =
      L x ^ (-(↑(n + 1) : ℤ) - 1) * iteratedDeriv (n + 1) f (G x)
    have hp : L x * (L x ^ k * L x ^ (-2 : ℤ)) = L x ^ (-(↑(n + 1) : ℤ) - 1) := by
      rw [← zpow_add₀ hx, show k + (-2 : ℤ) = (k - 1) - 1 by omega, mulZpow hx]
      congr 1
      simp [k] <;> omega
    rw [show (L x * ((k : ℝ) * L x ^ (k - 1) * c * iteratedDeriv n f (G x) +
          L x ^ k * (iteratedDeriv (n + 1) f (G x) * L x ^ (-2 : ℤ)))) =
        (L x * L x ^ (k - 1)) * ((k : ℝ) * c * iteratedDeriv n f (G x)) +
          (L x * (L x ^ k * L x ^ (-2 : ℤ))) * iteratedDeriv (n + 1) f (G x) by ring]
    rw [mulZpow hx, hp]
    simp only [k, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    ring
