import OMAStatements.S_arxiv_2008_10661

open OMA.S_arxiv_2008_10661 PowerSeries

namespace OMA.P_arxiv_2008_10661

lemma branchFactor (x : Coeff) (hx : x.denom.coeff 0 ≠ 0) :
    1 + q - q * x ≠ 0 := by
  intro h
  let a := algebraMap (Polynomial ℚ) Coeff
  have ha : a x.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  have hn : a x.num = x * a x.denom :=
    (div_eq_iff ha).mp (RatFunc.num_div_denom x)
  have hp : (1 + Polynomial.X) * x.denom - Polynomial.X * x.num = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    change a _ = a 0
    simp only [map_sub, map_add, map_mul, map_one, map_zero, a, RatFunc.algebraMap_X]
    change (1 + q) * a x.denom - q * a x.num = 0
    rw [hn]
    linear_combination a x.denom * h
  apply hx
  simpa [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_add] using
    congrArg (fun p : Polynomial ℚ => p.coeff 0) hp

lemma secondProduct (a b : PowerSeries Coeff) :
    coeff 2 (a * b) =
      constantCoeff a * coeff 2 b + coeff 1 a * coeff 1 b +
        coeff 2 a * constantCoeff b := by
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  simp [coeff_mul, h, coeff_zero_eq_constantCoeff_apply] <;> ring

end OMA.P_arxiv_2008_10661

open OMA.P_arxiv_2008_10661

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_10661.main := by
  intro u v hu hv eu ev
  have cu := congrArg (constantCoeff (R := Coeff)) eu
  have cv := congrArg (constantCoeff (R := Coeff)) ev
  simp only [map_mul, map_sub, map_add, map_one, constantCoeff_C, constantCoeff_X,
    zero_add, sub_zero, one_mul, mul_one] at cu cv
  have hu0 : constantCoeff u = 0 := by
    have h : constantCoeff u * (1 + q - q * constantCoeff u) = 0 := by
      linear_combination cu
    exact (mul_eq_zero.mp h).resolve_right (branchFactor _ (by simpa only [coeff_zero_eq_constantCoeff_apply] using (hu 0).1))
  have hv0 : constantCoeff v = 0 := by
    have h : constantCoeff v * (1 + q - q * constantCoeff v) = 0 := by
      linear_combination cv
    exact (mul_eq_zero.mp h).resolve_right (branchFactor _ (by simpa only [coeff_zero_eq_constantCoeff_apply] using (hv 0).1))
  have hq : 1 + q ≠ 0 := by
    simpa using branchFactor 0 (by simp)
  have eu1 := congrArg (fun w : PowerSeries Coeff => coeff 1 w) eu
  have ev1 := congrArg (fun w : PowerSeries Coeff => coeff 1 w) ev
  simp [coeff_one_mul, hu0, hv0] at eu1 ev1
  have hu1 : coeff 1 u = -q / (1 + q) := by
    apply (eq_div_iff hq).2
    linear_combination eu1
  have hv1 : coeff 1 v = q / (1 + q) := by
    apply (eq_div_iff hq).2
    linear_combination ev1
  have eu2 := congrArg (fun w : PowerSeries Coeff => coeff 2 w) eu
  have ev2 := congrArg (fun w : PowerSeries Coeff => coeff 2 w) ev
  simp [secondProduct, coeff_one_mul, coeff_X, hu0, hv0] at eu2 ev2
  refine ⟨hu0, hv0, hu1, ?_, hv1, ?_⟩
  · have h : (1 + q) * coeff 2 u = q * (2 * coeff 1 u + (coeff 1 u) ^ 2) := by
      linear_combination eu2
    apply (eq_div_iff (pow_ne_zero 3 hq)).2
    calc
      _ = ((1 + q) * coeff 2 u) * (1 + q) ^ 2 := by ring
      _ = _ := by rw [h, hu1]; field_simp <;> ring
  · have h : (1 + q) * coeff 2 v = (1 - q) * coeff 1 v + q * (coeff 1 v) ^ 2 := by
      linear_combination ev2
    apply (eq_div_iff (pow_ne_zero 3 hq)).2
    calc
      _ = ((1 + q) * coeff 2 v) * (1 + q) ^ 2 := by ring
      _ = _ := by rw [h, hv1]; field_simp <;> ring
