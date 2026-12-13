import OMAStatements.S_mo_280712
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic

open OMA.S_mo_280712

namespace OMA.P_mo_280712

lemma natAbs_sq_int (n : ℤ) : (n.natAbs : ℤ) ^ 2 = n ^ 2 := by
  apply (Int.natAbs_eq_iff_sq_eq).mp
  exact Int.natAbs_natCast n.natAbs

lemma power_derivative (m : ℕ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ) ^ m) ((m : ℂ) * (r : ℂ) ^ (m - 1)) r := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
    (Complex.ofRealCLM.hasDerivAt (x := r)).fun_pow m

lemma radial_derivative (a b : ℂ) (m : ℕ) (r : ℝ) :
    deriv (fun s : ℝ => a * (s : ℂ) ^ m * b) r =
      a * (m : ℂ) * (r : ℂ) ^ (m - 1) * b := by
  simpa only [mul_assoc] using (((power_derivative m r).const_mul a).mul_const b).deriv

lemma radial_identity (a b : ℂ) (m : ℕ) (r : ℝ) :
    (r : ℂ) ^ 2 * deriv (fun s => deriv (fun ρ : ℝ => a * (ρ : ℂ) ^ m * b) s) r +
        (r : ℂ) * deriv (fun ρ : ℝ => a * (ρ : ℂ) ^ m * b) r =
      a * (r : ℂ) ^ m * b * (m : ℂ) ^ 2 := by
  simp only [radial_derivative]
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp <;> ring
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

lemma angular_derivative (a n : ℂ) (θ : ℝ) :
    deriv (fun φ : ℝ => a * Complex.exp (n * (φ : ℂ) * Complex.I)) θ =
      (a * Complex.exp (n * (θ : ℂ) * Complex.I)) * (n * Complex.I) := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul n).mul_const Complex.I).cexp
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_assoc] using
    (h.const_mul a).deriv

lemma angular_identity (a n : ℂ) (θ : ℝ) :
    deriv (fun s => deriv (fun φ : ℝ => a * Complex.exp (n * (φ : ℂ) * Complex.I)) s) θ =
      -(a * Complex.exp (n * (θ : ℂ) * Complex.I) * n ^ 2) := by
  simp only [angular_derivative]
  have h : deriv (fun s : ℝ => a * Complex.exp (n * (s : ℂ) * Complex.I) * (n * Complex.I)) θ =
      (a * Complex.exp (n * (θ : ℂ) * Complex.I)) * (n * Complex.I) * (n * Complex.I) := by
    have hExp := (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul n).mul_const Complex.I).cexp
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_assoc] using
      (((hExp.const_mul a).mul_const (n * Complex.I))).deriv
  rw [h]
  calc
    _ = (a * Complex.exp (n * (θ : ℂ) * Complex.I) * n ^ 2) *
      (Complex.I * Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I, mul_neg_one]

end OMA.P_mo_280712

open OMA.P_mo_280712

theorem OMA.solution : type_of% @OMA.S_mo_280712.main := by
  constructor
  · intro n a r θ
    dsimp only
    constructor
    · rw [radial_identity, angular_identity]
      have h : (n.natAbs : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
        simpa only [Int.cast_pow, Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : ℂ)) (natAbs_sq_int n)
      rw [h, add_neg_cancel]
    · simpa using (power_derivative n.natAbs 1).deriv
  · intro c h
    have hs (n : ℤ) : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      simpa only [Int.cast_pow, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) (natAbs_sq_int n)
    have hd : (fun n : ℤ => ((n.natAbs : ℝ) * ‖c n‖) ^ 2) =
        (fun n : ℤ => (n : ℝ) ^ 2 * ‖c n‖ ^ 2) := by
      funext n
      rw [mul_pow, hs]
    have h0 : Summable (fun n : ℤ => ‖c n‖ ^ 2) := by
      apply h.of_nonneg_of_le (fun n => sq_nonneg _)
      intro n
      calc
        ‖c n‖ ^ 2 = 1 * ‖c n‖ ^ 2 := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
          (sq_nonneg _)
    constructor
    · rw [hd]
      constructor
      · intro h1
        apply h1.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        intro n
        gcongr
        linarith
      · intro h2
        convert h0.add h2 using 1
        ext n
        ring
    · intro h1
      have h2 := h1.mul_left (2 : ℝ)
      have hb (n : ℤ) : (1 + (n.natAbs : ℝ)) ^ 2 * ‖c n‖ ^ 2 ≤
          2 * ((1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2) := by
        rw [← hs n, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [sq_nonneg ((n.natAbs : ℝ) - 1)]
      have h3 := h2.of_nonneg_of_le
        (fun n => mul_nonneg (sq_nonneg (1 + (n.natAbs : ℝ))) (sq_nonneg ‖c n‖)) hb
      refine ⟨h3, ?_⟩
      rw [← h1.tsum_mul_left 2]
      exact h3.tsum_le_tsum hb h2
