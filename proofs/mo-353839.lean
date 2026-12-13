import OMAStatements.S_mo_353839
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_353839

theorem OMA.solution : type_of% @OMA.S_mo_353839.main := by
  intro a b u u' v v' v'' φ φ' hab hp hu hv hv' hφ cu' cv' cv'' cφ'
  let w (x : ℝ) := u x / v x
  let ψ (x : ℝ) := φ x / v x
  let γ (x : ℝ) := v x ^ 2
  let W (x : ℝ) := (u' x * v x - u x * v' x) / v x ^ 2
  let P (x : ℝ) := (φ' x * v x - φ x * v' x) / v x ^ 2
  let F (x : ℝ) := v' x * w x * φ x
  let D (x : ℝ) := (v'' x * w x + v' x * W x) * φ x + v' x * w x * φ' x
  let C (x : ℝ) := γ x * W x * P x
  let B (x : ℝ) := (1 / 2 : ℝ) * (γ x)⁻¹ * deriv γ x * u x * φ x
  have hn x (hx : x ∈ Set.Icc a b) : v x ≠ 0 := (hp x hx).ne'
  have hw x (hx : x ∈ Set.Icc a b) : HasDerivAt w (W x) x :=
    (hu x hx).fun_div (hv x hx) (hn x hx)
  have hψ x (hx : x ∈ Set.Icc a b) : HasDerivAt ψ (P x) x :=
    (hφ x hx).fun_div (hv x hx) (hn x hx)
  have hF x (hx : x ∈ Set.Icc a b) : HasDerivAt F (D x) x :=
    ((hv' x hx).mul (hw x hx)).mul (hφ x hx)
  have cu : ContinuousOn u (Set.Icc a b) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Set.Icc a b) := fun x hx =>
    (hv x hx).continuousAt.continuousWithinAt
  have cφ : ContinuousOn φ (Set.Icc a b) := fun x hx =>
    (hφ x hx).continuousAt.continuousWithinAt
  have cγ : ContinuousOn γ (Set.Icc a b) := cv.pow 2
  have hγ x (hx : x ∈ Set.Icc a b) : γ x ≠ 0 := pow_ne_zero 2 (hn x hx)
  have cw : ContinuousOn w (Set.Icc a b) := cu.div cv hn
  have cW : ContinuousOn W (Set.Icc a b) :=
    ((cu'.mul cv).sub (cu.mul cv')).div cγ hγ
  have cP : ContinuousOn P (Set.Icc a b) :=
    ((cφ'.mul cv).sub (cφ.mul cv')).div cγ hγ
  have cC : ContinuousOn C (Set.Icc a b) := (cγ.mul cW).mul cP
  have cD : ContinuousOn D (Set.Icc a b) :=
    (((cv''.mul cw).add (cv'.mul cW)).mul cφ).add ((cv'.mul cw).mul cφ')
  have hFTC : (∫ x in a..b, D x) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [Set.uIcc_of_le hab] using hF) (cD.intervalIntegrable_of_Icc hab)
  have hB x (hx : x ∈ Set.Icc a b) : F x = B x := by
    have hd : deriv γ x = 2 * v x * v' x := by
      simpa [γ] using ((hv x hx).fun_pow 2).deriv
    dsimp only [F, B, w]
    rw [hd]
    dsimp only [γ]
    field_simp [hn x hx]
    <;> ring
  change (∫ x in a..b, (u' x * φ' x + (v'' x / v x) * u x * φ x)) =
    (∫ x in a..b, γ x * deriv w x * deriv ψ x) + (B b - B a)
  calc
    _ = (∫ x in a..b, C x + D x) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab]
      intro x hx
      dsimp only [C, D, γ, W, P, w]
      field_simp [hn x hx]
      <;> ring
    _ = (∫ x in a..b, C x) + (∫ x in a..b, D x) :=
      intervalIntegral.integral_add (cC.intervalIntegrable_of_Icc hab)
        (cD.intervalIntegrable_of_Icc hab)
    _ = (∫ x in a..b, γ x * deriv w x * deriv ψ x) + (B b - B a) := by
      rw [hFTC, hB b ⟨hab, le_rfl⟩, hB a ⟨le_rfl, hab⟩]
      congr 1
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab]
      intro x hx
      change C x = γ x * deriv w x * deriv ψ x
      rw [(hw x hx).deriv, (hψ x hx).deriv]
