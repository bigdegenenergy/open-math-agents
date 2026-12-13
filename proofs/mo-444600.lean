import OMAStatements.S_mo_444600
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open OMA.S_mo_444600 MeasureTheory

namespace OMA.P_mo_444600

theorem form_symm (a b fa fb : ℝ) (q u v : ℝ → ℝ) :
    robinForm a b fa fb q u v = robinForm a b fa fb q v u := by
  have h : (fun x => deriv u x * deriv v x + q x * u x * v x) =
      (fun x => deriv v x * deriv u x + q x * v x * u x) := by
    funext x
    ring
  unfold robinForm
  rw [h]
  ring

theorem green {a b fa fb : ℝ} {q u v : ℝ → ℝ}
    (hq : ContinuousOn q (Set.uIcc a b)) (hu : RegularOn a b u)
    (hv : RegularOn a b v) (hbc : RobinBC a b fa fb u) :
    (∫ x in a..b, schrodingerOp q u x * v x) = robinForm a b fa fb q u v := by
  rcases hu with ⟨_, hdu, hcu, hcdu, hcdd⟩
  rcases hv with ⟨hdv, _, hcv, hcdv, _⟩
  rcases hbc with ⟨hb, ha⟩
  have hpotential : IntervalIntegrable (fun x => q x * u x * v x) volume a b :=
    ((hq.mul hcu).mul hcv).intervalIntegrable
  have hsecond : IntervalIntegrable (fun x => deriv (deriv u) x * v x) volume a b :=
    (hcdd.mul hcv).intervalIntegrable
  have hfirst : IntervalIntegrable (fun x => deriv u x * deriv v x) volume a b :=
    (hcdu.mul hcdv).intervalIntegrable
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hdu x hx).hasDerivAt) (fun x hx => (hdv x hx).hasDerivAt)
    hcdd.intervalIntegrable hcdv.intervalIntegrable
  rw [intervalIntegral.integral_add hsecond hfirst, hb] at hparts
  have hsplit : (∫ x in a..b, schrodingerOp q u x * v x) =
      (∫ x in a..b, q x * u x * v x) - ∫ x in a..b, deriv (deriv u) x * v x := by
    rw [← intervalIntegral.integral_sub hpotential hsecond]
    apply intervalIntegral.integral_congr
    intro x _
    unfold schrodingerOp
    ring
  rw [hsplit, robinForm, intervalIntegral.integral_add hfirst hpotential]
  linear_combination -hparts - ha * v a

theorem eigen_integral {a b lam : ℝ} {q u v : ℝ → ℝ}
    (he : ∀ x ∈ Set.uIcc a b, schrodingerOp q u x = lam * u x) :
    (∫ x in a..b, schrodingerOp q u x * v x) = lam * ∫ x in a..b, u x * v x := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  change schrodingerOp q u x * v x = lam * (u x * v x)
  rw [he x hx, mul_assoc]

end OMA.P_mo_444600

open OMA.P_mo_444600

theorem OMA.solution : type_of% @OMA.S_mo_444600.main := by
  intro a b fa fb q hq
  refine ⟨form_symm a b fa fb q, fun u v hu hv hbc => green hq hu hv hbc, ?_, ?_⟩
  · intro u lam hu hbc he hn
    apply (eq_div_iff hn).2
    simpa only [pow_two] using (eigen_integral (v := u) he).symm.trans (green hq hu hu hbc)
  · intro u v lam₁ lam₂ hu hv hbu hbv heu hev hne
    have hswap : (∫ x in a..b, v x * u x) = ∫ x in a..b, u x * v x := by
      apply intervalIntegral.integral_congr
      intro x _
      exact mul_comm _ _
    have heq : lam₁ * (∫ x in a..b, u x * v x) =
        lam₂ * (∫ x in a..b, u x * v x) := calc
      _ = (∫ x in a..b, schrodingerOp q u x * v x) := (eigen_integral heu).symm
      _ = robinForm a b fa fb q u v := green hq hu hv hbu
      _ = robinForm a b fa fb q v u := form_symm a b fa fb q u v
      _ = (∫ x in a..b, schrodingerOp q v x * u x) := (green hq hv hu hbv).symm
      _ = _ := by rw [eigen_integral hev, hswap]
    have hz : (lam₁ - lam₂) * (∫ x in a..b, u x * v x) = 0 := by
      rw [sub_mul, heq, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
