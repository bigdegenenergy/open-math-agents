import OMAStatements.S_mo_131566
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

open OMA.S_mo_131566
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_131566.main := by
  classical
  constructor
  · intro M _ μ n τ f hτ u hu hfu hmass
    let a : ℝ := 4 * Real.pi * τ
    let c : ℝ := (n : ℝ) / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have hlog (x : M) : Real.log (u x) = -c * Real.log a - f x := by
      change Real.log (a ^ (-(n : ℝ) / 2) * Real.exp (-f x)) = _
      rw [Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.exp_pos _).ne',
        Real.log_rpow ha, Real.log_exp]
      dsimp [c]
      ring
    have hleft : (fun x => (-f x + c) * u x) =
        (fun x => c * u x - f x * u x) := by ext x; ring
    have hright : (fun x => u x * Real.log (u x)) =
        (fun x => (-c * Real.log a) * u x - f x * u x) := by
      ext x
      rw [hlog]
      ring
    change (∫ x, (-f x + c) * u x ∂μ) =
      -(-(∫ x, u x * Real.log (u x) ∂μ)) + c * (1 + Real.log a)
    rw [hleft, hright, integral_sub (hu.const_mul c) hfu,
      integral_sub (hu.const_mul (-c * Real.log a)) hfu]
    simp only [integral_const_mul, hmass, mul_one]
    ring
  · intro n τ hτ f u
    let a : ℝ := 4 * Real.pi * τ
    let b : ℝ := 4 * τ
    let v : NNReal := ⟨2 * τ, by positivity⟩
    let g : ℝ → ℝ := gaussianPDFReal 0 v
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have hv : v ≠ 0 := by
      intro h
      have hz : (v : ℝ) = 0 := by rw [h]; rfl
      change 2 * τ = 0 at hz
      linarith
    have hg (x : ℝ) : g x = (Real.sqrt a)⁻¹ * Real.exp (-(x ^ 2 / b)) := by
      change (Real.sqrt (2 * Real.pi * (2 * τ)))⁻¹ *
        Real.exp (-((x - 0) ^ 2) / (2 * (2 * τ))) = _
      rw [show 2 * Real.pi * (2 * τ) = a by dsimp [a]; ring,
        show 2 * (2 * τ) = b by dsimp [b]; ring, sub_zero, neg_div]
    have hgInt : Integrable g := integrable_gaussianPDFReal _ _
    have hgMass : (∫ x, g x) = 1 := integral_gaussianPDFReal_eq_one _ hv
    have hn : a ^ (-(n : ℝ) / 2) = ((Real.sqrt a)⁻¹) ^ n := by
      rw [show -(n : ℝ) / 2 = -(1 / 2 * (n : ℝ)) by ring,
        Real.rpow_neg ha.le, Real.rpow_mul ha.le, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow, inv_pow]
    have huProd : u = fun x => ∏ i, g (x i) := by
      funext x
      change a ^ (-(n : ℝ) / 2) * Real.exp (-((∑ i, (x i) ^ 2) / b)) = _
      have hexp : -((∑ i, (x i) ^ 2) / b) = ∑ i, -((x i) ^ 2 / b) := by
        rw [Finset.sum_div, Finset.sum_neg_distrib]
      rw [hn, hexp, Real.exp_sum]
      simp_rw [hg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hu : Integrable u := by
      rw [huProd]
      exact Integrable.fin_nat_prod (f := fun _ => g) (fun _ => hgInt)
    have hmass : (∫ x, u x) = 1 := by
      rw [huProd, integral_fintype_prod_volume_eq_pow, hgMass, one_pow]
    let q : ℝ → ℝ := fun y => y ^ 2 / b * g y
    have hqInt : Integrable q := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := b⁻¹) (inv_pos.mpr hb)
        (s := 2) (by norm_num)
      have h' := h.const_mul (b⁻¹ * (Real.sqrt a)⁻¹)
      convert h' using 1
      ext x
      dsimp [q]
      rw [hg, Real.rpow_two, show -(x ^ 2 / b) = -b⁻¹ * x ^ 2 by ring, div_eq_mul_inv]
      ring
    have hqMass : (∫ x, q x) = 1 / 2 := by
      have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
      simp only [integral_id_gaussianReal, sub_zero] at hvar
      rw [integral_gaussianReal_eq_integral_smul hv] at hvar
      have heq : q = fun x => b⁻¹ * (g x • x ^ 2) := by
        ext x
        dsimp [q]
        rw [div_eq_mul_inv]
        ring
      rw [heq, integral_const_mul, hvar]
      change (4 * τ)⁻¹ * (2 * τ) = 1 / 2
      field_simp [hτ.ne']
      <;> ring
    let w : Fin n → Fin n → ℝ → ℝ := fun i j y => if j = i then q y else g y
    have hw (i : Fin n) (x : Fin n → ℝ) :
        (∏ j, w i j (x j)) = (x i) ^ 2 / b * u x := by
      rw [huProd]
      calc
        _ = ∏ j : Fin n, (if j = i then (x j) ^ 2 / b else 1) * g (x j) := by
          apply Finset.prod_congr rfl
          intro j _
          by_cases h : j = i <;> simp [w, q, h]
        _ = _ := by rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    have hwInt (i : Fin n) : Integrable (fun x : Fin n → ℝ => ∏ j, w i j (x j)) := by
      apply Integrable.fin_nat_prod
      intro j
      by_cases h : j = i <;> simp [w, h, hqInt, hgInt]
    have hwMass (i : Fin n) : (∫ x : Fin n → ℝ, ∏ j, w i j (x j)) = 1 / 2 := by
      rw [integral_fin_nat_prod_volume_eq_prod]
      have hwOne (j : Fin n) : (∫ y, w i j y) = if j = i then 1 / 2 else 1 := by
        by_cases h : j = i <;> simp [w, h, hqMass, hgMass]
      simp_rw [hwOne]
      exact Fintype.prod_ite_eq' i (fun _ => 1 / 2)
    have hfProd : (fun x => f x * u x) =
        fun x : Fin n → ℝ => ∑ i, ∏ j, w i j (x j) := by
      ext x
      simp_rw [hw, ← Finset.sum_mul, ← Finset.sum_div]
      rfl
    have hfu : Integrable (fun x => f x * u x) := by
      rw [hfProd]
      exact integrable_finsetSum _ (fun i _ => hwInt i)
    have hmoment : (∫ x, f x * u x) = (n : ℝ) / 2 := by
      rw [hfProd, integral_finsetSum _ (fun i _ => hwInt i)]
      simp [hwMass, nsmul_eq_mul, div_eq_mul_inv]
    refine ⟨hmass, hmoment, ?_⟩
    have heq : (fun x => (-f x + (n : ℝ) / 2) * u x) =
        fun x => (n : ℝ) / 2 * u x - f x * u x := by ext x; ring
    rw [heq, integral_sub (hu.const_mul _) hfu, integral_const_mul, hmass, hmoment]
    ring
