import OMAStatements.S_mo_187424
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped Matrix
open Matrix OMA.S_mo_187424

namespace OMA.P_mo_187424

noncomputable def mon (m : ℤ) (a : ℝ) : ℤ →₀ ℂ := Finsupp.single m (a : ℂ)

noncomputable def mat (i j k l : ℤ) (a b c d : ℝ) : Loop :=
  !![mon i a, mon j b; mon k c, mon l d]

lemma evalMon (m : ℤ) (a : ℝ) (z : ℂ) :
    (mon m a).sum (fun j x => x * z ^ j) = (a : ℂ) * z ^ m := by
  apply Finsupp.sum_single_index
  simp

lemma evalMat (i j k l : ℤ) (a b c d : ℝ) (z : ℂ) :
    value (mat i j k l a b c d) z =
      !![(a : ℂ) * z ^ i, (b : ℂ) * z ^ j; (c : ℂ) * z ^ k, (d : ℂ) * z ^ l] := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [value, mat, evalMon]

noncomputable def wt (s : ℝ) (m : ℤ) : ℝ := (1 + (m : ℝ)^2)^s

lemma normMon (s : ℝ) (m : ℤ) (a : ℝ) :
    (mon m a).sum (fun k x => (1 + (k : ℝ)^2)^s * ‖x‖^2) = wt s m * a^2 := by
  rw [mon, Finsupp.sum_single_index]
  · simp [wt, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp

lemma normMat (s : ℝ) (i j k l : ℤ) (a b c d : ℝ) :
    hnorm s (mat i j k l a b c d) =
      Real.sqrt (wt s i * a^2 + wt s j * b^2 + (wt s k * c^2 + wt s l * d^2)) := by
  simp [hnorm, mat, Fin.sum_univ_two, normMon]

lemma posMat (i j k l : ℤ) (a b c d : ℝ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    PositiveLoop (mat i j k l a b c d) := by
  intro x y m hm
  fin_cases x <;> fin_cases y <;>
    simp [mat, mon, Finsupp.single_apply, show i ≠ m by omega,
      show j ≠ m by omega, show k ≠ m by omega, show l ≠ m by omega]

end OMA.P_mo_187424

open OMA.P_mo_187424

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_187424.main := by
  intro s hs C hC
  let r : ℝ := 1 / (2 * (C + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hcr : C * r < 1/2 := by
    dsimp [r]
    rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < 2 * (C+1))]
    linarith
  let D : ℝ := 5 / (3*r)
  have hD : 0 < D := by dsimp [D]; positivity
  have hrD : r * D = 5/3 := by dsimp [D]; field_simp <;> ring
  obtain ⟨n, hn⟩ := exists_nat_gt (C^2 * (r^2 + D^2))
  let W := wt s (n : ℤ)
  have hW : 0 ≤ W := by dsimp [W, wt]; positivity
  have hbig : C^2 * (r^2 + D^2) < W := by
    apply hn.trans_le
    calc
      (n : ℝ) ≤ Real.sqrt (1 + (n : ℝ)^2) := Real.le_sqrt_of_sq_le (by linarith)
      _ ≤ W := by
        rw [Real.sqrt_eq_rpow]
        dsimp [W, wt]
        push_cast
        exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) hs.le
  let g := mat 0 0 (-(n : ℤ)) 0 (3*r/5) 0 (4*r/5) D
  let k := mat 0 (n : ℤ) (-(n : ℤ)) 0 (3/5) (-4/5) (4/5) (3/5)
  let b := mat 0 (n : ℤ) 0 0 r (4*D/5) 0 (3*D/5)
  let bi := mat 0 (n : ℤ) 0 0 (3*D/5) (-4*D/5) 0 r
  refine ⟨g,k,b,⟨bi,?_,?_,?_⟩,?_,?_⟩
  · exact posMat _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · exact posMat _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    let q := z ^ (n : ℤ)
    have hqeq : z ^ (n : ℤ) = q := rfl
    have hq : q ≠ 0 := zpow_ne_zero _ hz0
    have hqn : ‖q‖ = 1 := by simp [q, Complex.norm_zpow, hz]
    have hqc : star q = q⁻¹ := by
      have hh : q * star q = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hqn]
        norm_num
      apply mul_left_cancel₀ hq
      rw [hh, mul_inv_cancel₀ hq]
    have hqci : star (q⁻¹) = q := by rw [star_inv₀, hqc, inv_inv]
    have hcq : (starRingEnd ℂ) q = q⁻¹ := hqc
    have hcqi : (starRingEnd ℂ) (q⁻¹) = q := hqci
    have hc3 : (starRingEnd ℂ) 3 = 3 := star_ofNat 3
    have hc4 : (starRingEnd ℂ) 4 = 4 := star_ofNat 4
    have hc5 : (starRingEnd ℂ) 5 = 5 := star_ofNat 5
    have hRD : (r : ℂ) * (D : ℂ) = 5/3 := by
      have hh := congrArg (fun x : ℝ => (x : ℂ)) hrD
      push_cast at hh
      exact hh
    simp only [g,k,b,bi,evalMat,zpow_zero,zpow_neg,mul_one,hqeq]
    change !![((3*r/5 : ℝ) : ℂ), 0; ((4*r/5 : ℝ) : ℂ)*q⁻¹, (D : ℂ)] =
      _ ∧ _ ∧ _ ∧ _
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply, Complex.ofReal_mul, Complex.ofReal_div,
          -Complex.star_def, star_div₀, star_ofNat, hqc, hqci, hcq, hcqi, hc3, hc4, hc5] <;>
        field_simp [hq] <;> (first | (ring; done) | linear_combination (3 : ℂ) * hRD | linear_combination (-3 : ℂ) * hRD)
  · intro z hz
    have hRD : (r : ℂ) * (D : ℂ) = 5/3 := by
      have hh := congrArg (fun x : ℝ => (x : ℂ)) hrD
      push_cast at hh
      exact hh
    have hd : (value g z).det = 1 := by
      simp [g, evalMat, Matrix.det_fin_two, Complex.ofReal_mul, Complex.ofReal_div]
      linear_combination (3/5 : ℂ) * hRD
    simp [hd]
  · have hw0 : wt s 0 = 1 := by simp [wt]
    have hwn : wt s (-(n : ℤ)) = W := by simp [W, wt]
    simp only [g,k,normMat,hw0,hwn,mul_one,one_mul]
    change C * Real.sqrt ((3*r/5)^2 + 0^2 + (W*(4*r/5)^2 + D^2)) <
      Real.sqrt ((3/5:ℝ)^2 + W*(-4/5)^2 + (W*(4/5)^2 + (3/5)^2))
    have hA : 0 ≤ (3*r/5)^2 + 0^2 + (W*(4*r/5)^2 + D^2) := by positivity
    have hB : 0 ≤ (3/5:ℝ)^2 + W*(-4/5)^2 + (W*(4/5)^2 + (3/5)^2) := by positivity
    have hcr2 : C^2*r^2 ≤ 1/4 := by nlinarith [mul_nonneg hC.le hr.le]
    have hprod := mul_le_mul_of_nonneg_right hcr2 hW
    have hlow := mul_nonneg (sq_nonneg C) (sq_nonneg r)
    have hL : 0 ≤ C*Real.sqrt ((3*r/5)^2 + 0^2 + (W*(4*r/5)^2 + D^2)) := by positivity
    have hR : 0 ≤ Real.sqrt ((3/5:ℝ)^2 + W*(-4/5)^2 + (W*(4/5)^2 + (3/5)^2)) := by positivity
    by_contra! h
    have hh := mul_le_mul h h hR hL
    simp only [← pow_two, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] at hh
    nlinarith
