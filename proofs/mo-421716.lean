import OMAStatements.S_mo_421716
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

open OMA.S_mo_421716
open Filter Set
open scoped Topology

namespace OMA.P_mo_421716

theorem pick {M : Type*} [AddCommGroup M] [Module ℝ M]
    {d : ℝ} (hd : d ≠ 0) {x y b c : M}
    (hx : d • x + b + c = 0) (hy : d • y + b + c = 0) : x = y :=
  smul_right_injective M hd (add_right_cancel (add_right_cancel (hx.trans hy.symm)))

theorem recursion (m : ℕ) (c : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    ∃! A : ℕ → Matrix (Fin m) (Fin m) ℝ, A 0 = 0 ∧
      ∀ k : ℕ, ((k + 3 : ℕ) : ℝ) • A (k + 1) +
        (∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k = 0 := by
  let M := Matrix (Fin m) (Fin m) ℝ
  let F (n : ℕ) (prev : ∀ j < n, M) : M := match n with
    | 0 => 0
    | k + 1 => (-(((k + 3 : ℕ) : ℝ)⁻¹)) •
      ((∑ j ∈ Finset.range (k + 1), if h : j < k + 1 then
          prev j h * prev (k - j) (by omega) else 0) + c k)
  let A (n : ℕ) : M := Nat.strongRec F n
  have step (n : ℕ) : A n = F n (fun j _ => A j) := Nat.strongRec_eq F n
  have h0 : A 0 = 0 := step 0
  have hk (k : ℕ) : ((k + 3 : ℕ) : ℝ) • A (k + 1) +
      (∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k = 0 := by
    have hn : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have he : A (k + 1) = (-(((k + 3 : ℕ) : ℝ)⁻¹)) •
        ((∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k) := by
      rw [step (k + 1)]
      dsimp only [F]
      congr 2
      exact Finset.sum_congr rfl fun j hj => dif_pos (Finset.mem_range.mp hj)
    rw [he, smul_smul, mul_neg, mul_inv_cancel₀ hn, neg_smul, one_smul, add_assoc, neg_add_cancel]
  refine ⟨A, ⟨h0, hk⟩, fun B ⟨b0, bk⟩ => ?_⟩
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact b0.trans h0.symm
    | succ k =>
      apply pick (by positivity : ((k + 3 : ℕ) : ℝ) ≠ 0) _ (hk k)
      have hs : (∑ j ∈ Finset.range (k + 1), B j * B (k - j)) =
          ∑ j ∈ Finset.range (k + 1), A j * A (k - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [ih j hj', ih (k - j) (by omega)]
      rw [← hs]
      exact bk k

theorem quotientSeries (a : ℝ) (u v : ℝ → ℝ)
    (u0 : u 0 = 0) (v0 : v 0 = 1)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : ∀ x, HasDerivAt v (a * u x) x)
    (su : ContDiff ℝ 5 u) (sv : ContDiff ℝ 4 v) :
    (∀ x, u x ≠ 0 → HasDerivAt (fun t => v t / u t) (-(v x / u x)^2 + a) x) ∧
    Tendsto (fun x => (v x / u x - (x⁻¹ + a / 3 * x)) / x^3)
      (𝓝[({0} : Set ℝ)ᶜ] 0) (𝓝 (-(a^2 / 45))) := by
  constructor
  · intro x hx
    convert (hv x).div (hu x) hx using 1
    <;> first | rfl | (field_simp [hx] <;> ring)
  have du : deriv u = v := funext fun x => (hu x).deriv
  have dv : deriv v = fun x => a * u x := funext fun x => (hv x).deriv
  let P := fun x : ℝ => x + a*x^3/6 + a^2*x^5/120
  let Q := fun x : ℝ => 1 + a*x^2/2 + a^2*x^4/24
  let B := fun x : ℝ => 1 + a/3*x^2
  have hp (x : ℝ) : taylorWithinEval u 5 univ 0 x = P x := by
    simp only [taylorWithinEval_succ u 4, taylorWithinEval_succ u 3, taylorWithinEval_succ u 2,
      taylorWithinEval_succ u 1, taylorWithinEval_succ u 0, taylor_within_zero_eval, sub_zero,
      iteratedDerivWithin_univ, iteratedDeriv_succ' (n := 4), iteratedDeriv_succ' (n := 3),
      iteratedDeriv_succ' (n := 2), iteratedDeriv_succ' (n := 1), iteratedDeriv_succ' (n := 0),
      du, dv, iteratedDeriv_const_mul_field, iteratedDeriv_zero, u0, v0, smul_eq_mul, P]
    norm_num [Nat.factorial] <;> ring
  have hq (x : ℝ) : taylorWithinEval v 4 univ 0 x = Q x := by
    simp only [taylorWithinEval_succ v 3, taylorWithinEval_succ v 2, taylorWithinEval_succ v 1,
      taylorWithinEval_succ v 0, taylor_within_zero_eval, sub_zero, iteratedDerivWithin_univ,
      iteratedDeriv_succ' (n := 3), iteratedDeriv_succ' (n := 2), iteratedDeriv_succ' (n := 1),
      iteratedDeriv_succ' (n := 0), du, dv, iteratedDeriv_const_mul_field, iteratedDeriv_zero,
      u0, v0, smul_eq_mul, Q]
    norm_num [Nat.factorial] <;> ring
  let L := 𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ)
  have ep : Tendsto (fun x => (u x - P x) / x^5) L (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [hp, sub_zero, nhdsWithin_univ] using
      Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ)) su.contDiffOn
  have eq' : Tendsto (fun x => (v x - Q x) / x^4) L (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [hq, sub_zero, nhdsWithin_univ] using
      Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ)) sv.contDiffOn
  have eu : Tendsto (fun x => u x / x) L (𝓝 1) := by
    have h := (hu 0).tendsto_slope
    change Tendsto (fun x => (x - 0)⁻¹ • (u x - u 0)) L (𝓝 (v 0)) at h
    simpa [div_eq_inv_mul, u0, v0] using h
  have eb : Tendsto B L (𝓝 1) := by
    have hb : Continuous B := by dsimp [B]; fun_prop
    simpa [B] using (show Tendsto B L (𝓝 (B 0)) from hb.continuousAt.continuousWithinAt)
  let C := fun x : ℝ => -(a^2 / 45) - a^3 / 360 * x^2
  have ec : Tendsto C L (𝓝 (-(a^2 / 45))) := by
    have hc : Continuous C := by dsimp [C]; fun_prop
    simpa [C] using (show Tendsto C L (𝓝 (C 0)) from hc.continuousAt.continuousWithinAt)
  have he := ((eq'.sub (eb.mul ep)).add ec).div eu one_ne_zero
  simp only [mul_zero, sub_zero, zero_add, div_one] at he
  apply he.congr'
  have ex : ∀ᶠ x in L, x ≠ 0 := by
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (show ∀ᶠ x in L, x ∈ ({0} : Set ℝ)ᶜ from self_mem_nhdsWithin)
  filter_upwards [ex, eu.eventually_ne one_ne_zero] with x hx hux
  have hun : u x ≠ 0 := fun h => hux (by simp [h])
  dsimp [P, Q, B, C]
  field_simp [hx, hun]
  <;> ring

end OMA.P_mo_421716

open OMA.P_mo_421716

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_421716.main := by
  refine ⟨?_, ?_, recursion, ?_⟩
  · intro m R₀ R₁ R₂ R₃ A₀ A₁ A₂ A₃ A₄
    have a0 : (2 : ℝ) • A₀ = 0 ↔ A₀ = 0 := smul_eq_zero_iff_right (by norm_num)
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      have h0' := a0.mp h0
      subst A₀
      have h1' : A₁ = -(1 / 3 : ℝ) • R₀ := by
        apply pick (by norm_num : (3 : ℝ) ≠ 0) h1
        simp
        <;> module
      subst A₁
      have h2' : A₂ = -(1 / 4 : ℝ) • R₁ := by
        apply pick (by norm_num : (4 : ℝ) ≠ 0) h2
        simp
        <;> module
      subst A₂
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · apply pick (by norm_num : (5 : ℝ) ≠ 0) h3
        simp [smul_mul_assoc, mul_smul_comm, smul_smul]
        <;> module
      · apply pick (by norm_num : (6 : ℝ) ≠ 0) h4
        simp [smul_mul_assoc, mul_smul_comm, smul_smul]
        <;> module
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;>
        simp [smul_mul_assoc, mul_smul_comm, smul_smul] <;> module
  · intro m R₀ R₁ R₂
    dsimp only
    intro r hr
    constructor
    · intro i j
      let e : Matrix (Fin m) (Fin m) ℝ := 1
      let w := (1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)
      have d₀ := (hasDerivAt_inv hr).mul_const (e i j)
      have d₁ := ((hasDerivAt_id' r).mul_const (R₀ i j)).const_mul (1 / 3 : ℝ)
      have d₂ := ((hasDerivAt_pow 2 r).mul_const (R₁ i j)).const_mul (1 / 4 : ℝ)
      have d₃ := (hasDerivAt_pow 3 r).mul_const (w i j)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      convert ((d₀.sub d₁).sub d₂).sub d₃ using 1
      <;> first | rfl | (simp [e, w, Matrix.smul_apply, smul_eq_mul] <;> ring)
    · simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_smul, add_mul, mul_add]
      match_scalars <;> field_simp [hr] <;> ring
  · intro lam hlam
    let f := fun x : ℝ => lam * x
    have hf (x : ℝ) : HasDerivAt f lam x := by
      simpa [f] using (hasDerivAt_id' x).const_mul lam
    have sf : ∀ n : WithTop ℕ∞, ContDiff ℝ n f := by intro n; dsimp [f]; fun_prop
    let u := fun x => Real.sin (f x) / lam
    let v := fun x => Real.cos (f x)
    let U := fun x => Real.sinh (f x) / lam
    let V := fun x => Real.cosh (f x)
    have hu (x) : HasDerivAt u (v x) x := by
      simpa [u, v, hlam.ne', mul_div_cancel_right₀] using
        ((Real.hasDerivAt_sin (f x)).comp x (hf x)).div_const lam
    have hv (x) : HasDerivAt v (-(lam^2) * u x) x := by
      convert (Real.hasDerivAt_cos (f x)).comp x (hf x) using 1
      <;> first | rfl | (dsimp [u]; field_simp [hlam.ne'] <;> ring)
    have hU (x) : HasDerivAt U (V x) x := by
      simpa [U, V, hlam.ne', mul_div_cancel_right₀] using
        ((Real.hasDerivAt_sinh (f x)).comp x (hf x)).div_const lam
    have hV (x) : HasDerivAt V (lam^2 * U x) x := by
      convert (Real.hasDerivAt_cosh (f x)).comp x (hf x) using 1
      <;> first | rfl | (dsimp [U]; field_simp [hlam.ne'] <;> ring)
    have hp := quotientSeries (-(lam^2)) u v (by simp [u, f]) (by simp [v, f]) hu hv
      ((Real.contDiff_sin.comp (sf _)).div_const _) (Real.contDiff_cos.comp (sf _))
    have hn := quotientSeries (lam^2) U V (by simp [U, f]) (by simp [V, f]) hU hV
      ((Real.contDiff_sinh.comp (sf _)).div_const _) (Real.contDiff_cosh.comp (sf _))
    have p (x) : v x / u x = lam * Real.cos (lam*x) / Real.sin (lam*x) := by
      simp [u, v, f, div_eq_mul_inv, mul_comm, mul_left_comm] <;> ring
    have n (x) : V x / U x = lam * (Real.exp (lam*x) + Real.exp (-(lam*x))) /
        (Real.exp (lam*x) - Real.exp (-(lam*x))) := by
      rw [show V x = _ from Real.cosh_eq _, show U x = _ from congrArg (· / lam) (Real.sinh_eq _)]
      simp [f, div_eq_mul_inv, mul_comm, mul_left_comm] <;> ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simpa only [p, sub_eq_add_neg] using hp.1 x (div_ne_zero hx hlam.ne')
    · simpa only [p, ← sub_eq_add_neg, neg_div, neg_mul, neg_sq, ← pow_mul] using hp.2
    · intro x hx
      simpa only [n] using hn.1 x (div_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero hlam.ne' hx)) hlam.ne')
    · simpa only [n, ← pow_mul] using hn.2
