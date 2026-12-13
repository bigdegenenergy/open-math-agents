import OMAStatements.S_mo_377008
import Mathlib

open OMA.S_mo_377008

namespace OMA.P_mo_377008

def form {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v w : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * v i * w j

lemma form_mul {N : ℕ} (P A : Matrix (Fin N) (Fin N) ℝ) (v w : Fin N → ℝ) :
    (∑ i, ∑ j, P i j * v i * (∑ k, A j k * w k)) = form (P * A) v w := by
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma form_symmetrize {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    form (M + M.transpose) v v = 2 * form M v v := by
  have h : form M.transpose v v = form M v v := by
    unfold form
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.transpose_apply]
    ring
  have hadd : form (M + M.transpose) v v = form M v v + form M.transpose v v := by
    simp only [form, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hadd, h, two_mul]

lemma form_continuous {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v w : Fin N → ℝ → ℝ) (hv : ∀ i, Continuous (v i)) (hw : ∀ i, Continuous (w i)) :
    Continuous (fun x => form M (fun i => v i x) (fun j => w j x)) := by
  unfold form
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_const.mul (hv i)).mul (hw j)

end OMA.P_mo_377008

open OMA.P_mo_377008

theorem OMA.solution : type_of% @OMA.S_mo_377008.main := by
  constructor
  · dsimp only
    constructor
    · norm_num [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · intro ξ
      norm_num [Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (9 * ξ 0 + 20 * ξ 1), sq_nonneg (ξ 1)]
  · intro N A P c a b u hc hab hP hco hu hv hw ha hb
    let M := P * A
    let v := fun i => deriv (u i)
    let w := fun i => deriv (v i)
    let g := fun x => form M (fun i => v i x) (fun i => v i x)
    let f := fun x => form M (fun i => u i x) (fun i => w i x)
    let q := fun x => form (P * A + A.transpose * P) (fun i => v i x) (fun i => v i x)
    let s := fun x => ∑ i, (v i x) ^ 2
    have hmul : (fun x => ∑ i, ∑ j, P i j * u i x * (∑ k, A j k * w k x)) = f :=
      funext fun x => form_mul P A (fun i => u i x) (fun i => w i x)
    have hq : q = fun x => 2 * g x := by
      have ht : M.transpose = A.transpose * P := by
        change (P * A).transpose = _
        rw [Matrix.transpose_mul, hP]
      funext x
      change form (M + A.transpose * P) _ _ = _
      rw [← ht]
      exact form_symmetrize M _
    have hg : Continuous g :=
      form_continuous M v v (fun i => (hv i).continuous) (fun i => (hv i).continuous)
    have hf : Continuous f := form_continuous M u w (fun i => (hu i).continuous) hw
    have hs : Continuous s :=
      continuous_finsetSum _ fun i _ => (hv i).continuous.pow 2
    have hqcont : Continuous q := by rw [hq]; exact continuous_const.mul hg
    have hdiff (x : ℝ) :
        HasDerivAt (fun y => form M (fun i => u i y) (fun i => v i y)) (g x + f x) x := by
      have hsum :
          HasDerivAt (fun y => ∑ i, ∑ j, M i j * u i y * v j y)
            (∑ i, ∑ j, (M i j * v i x * v j x + M i j * u i x * w j x)) x :=
        HasDerivAt.fun_sum fun i _ =>
          HasDerivAt.fun_sum fun j _ =>
            (((hu i x).hasDerivAt).const_mul (M i j)).mul (hv j x).hasDerivAt
      simpa only [g, f, form, Finset.sum_add_distrib] using hsum
    have hzero : (∫ x in a..b, g x + f x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hdiff x) ((hg.add hf).intervalIntegrable a b)]
      simp [form, ha, hb]
    rw [intervalIntegral.integral_add (hg.intervalIntegrable a b)
      (hf.intervalIntegrable a b)] at hzero
    have hqIntegral : (∫ x in a..b, q x) = 2 * (∫ x in a..b, g x) := by
      rw [hq, intervalIntegral.integral_const_mul]
    have hidentity : 2 * (∫ x in a..b, f x) = -(∫ x in a..b, q x) := by
      rw [hqIntegral]
      linarith only [hzero]
    have hbound : c * (∫ x in a..b, s x) ≤ ∫ x in a..b, q x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono hab
        ((continuous_const.mul hs).intervalIntegrable a b) (hqcont.intervalIntegrable a b)
        (fun x => hco (fun i => v i x))
    change (2 * (∫ x in a..b, ∑ i, ∑ j, P i j * u i x *
        (∑ k, A j k * w k x)) = -(∫ x in a..b, q x)) ∧
      (2 * (∫ x in a..b, ∑ i, ∑ j, P i j * u i x *
        (∑ k, A j k * w k x)) ≤ -c * (∫ x in a..b, s x))
    have hmulIntegral : (∫ x in a..b, ∑ i, ∑ j, P i j * u i x *
        (∑ k, A j k * w k x)) = ∫ x in a..b, f x :=
      congrArg (fun k : ℝ → ℝ => ∫ x in a..b, k x) hmul
    rw [hmulIntegral]
    exact ⟨hidentity, by linarith only [hidentity, hbound]⟩
