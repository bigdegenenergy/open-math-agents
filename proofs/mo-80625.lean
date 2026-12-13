import OMAStatements.S_mo_80625
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_80625
open scoped ContDiff

namespace OMA.P_mo_80625

lemma linear_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x :=
  (hasDerivAt_id' (x := x)).div_const 2

lemma quadratic_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 / 4) (x / 2) x := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2 / 4)
      (((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 4) x :=
    ((hasDerivAt_id' (x := x)).pow 2).div_const 4
  convert h using 1 <;> ring

lemma ground_deriv (x : ℝ) :
    HasDerivAt psi0 (-(x / 2) * psi0 x) x := by
  have h : HasDerivAt (fun t : ℝ => -t ^ 2 / 4) (-(x / 2)) x := by
    rw [show (fun t : ℝ => -t ^ 2 / 4) = (fun t : ℝ => -(t ^ 2 / 4)) by
      funext t
      ring]
    exact (quadratic_deriv x).neg
  rw [mul_comm]
  exact h.exp

lemma ground (x : ℝ) : H psi0 x = (1 / 2) * psi0 x := by
  have h : deriv psi0 = fun t => -(t / 2) * psi0 t :=
    funext fun t => (ground_deriv t).deriv
  unfold H
  have h' : deriv (fun t : ℝ => -(t / 2) * psi0 t) x =
      -(1 / 2) * psi0 x + -(x / 2) * (-(x / 2) * psi0 x) :=
    ((linear_deriv x).neg.mul (ground_deriv x)).deriv
  rw [h, h']
  ring

lemma commutator (f : ℝ → ℝ) (h : ContDiff ℝ 3 f) (x : ℝ) :
    H (A f) x - A (H f) x = A f x := by
  have h1 : ContDiff ℝ 2 (deriv f) := h.deriv'
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := h1.deriv'
  have d0 (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (h.differentiable (by norm_num) t).hasDerivAt
  have d1 (t : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    (h1.differentiable (by norm_num) t).hasDerivAt
  have d2 : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
    (h2.differentiable_one x).hasDerivAt
  have da : deriv (A f) = fun t =>
      (1 / 2) * f t + (t / 2) * deriv f t - deriv (deriv f) t := by
    funext t
    exact (((linear_deriv t).mul (d0 t)).sub (d1 t)).deriv
  have dda := (((d0 x).const_mul (1 / 2)).add
    ((linear_deriv x).mul (d1 x))).sub d2
  have dh := d2.neg.add ((quadratic_deriv x).mul (d0 x))
  change -deriv (deriv (A f)) x + (x ^ 2 / 4) * A f x -
      ((x / 2) * H f x - deriv (H f) x) = A f x
  have dda' : deriv (fun t : ℝ =>
      (1 / 2) * f t + (t / 2) * deriv f t - deriv (deriv f) t) x = _ := dda.deriv
  rw [da, dda']
  have dh' : deriv (H f) x = _ := dh.deriv
  rw [dh']
  unfold H A
  ring

lemma smooth_ground : ContDiff ℝ ∞ psi0 := by
  exact Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 4)

lemma smooth_create {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (A f) :=
  ((contDiff_id.div_const 2).mul hf).sub (contDiff_infty_iff_deriv.mp hf).2

lemma smooth_iterate (n : ℕ) : ContDiff ℝ ∞ (A^[n] psi0) := by
  induction n with
  | zero => exact smooth_ground
  | succ n ih => rw [Function.iterate_succ_apply']; exact smooth_create ih

lemma create_scale {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    A (fun t => c * f t) x = c * A f x := by
  unfold A
  rw [((hf x).hasDerivAt.const_mul c).deriv]
  ring

lemma eigen (n : ℕ) (x : ℝ) :
    H (A^[n] psi0) x = ((n : ℝ) + 1 / 2) * (A^[n] psi0) x := by
  induction n generalizing x with
  | zero => simpa using ground x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hs : ContDiff ℝ 3 (A^[n] psi0) := contDiff_infty.mp (smooth_iterate n) 3
    have hc := commutator _ hs x
    have he : H (A^[n] psi0) = fun t => ((n : ℝ) + 1 / 2) * (A^[n] psi0) t :=
      funext ih
    rw [he, create_scale (hs.differentiable (by norm_num))] at hc
    push_cast
    linarith

end OMA.P_mo_80625

open OMA.P_mo_80625

theorem OMA.solution : type_of% @OMA.S_mo_80625.main :=
  ⟨ground, commutator, eigen⟩
