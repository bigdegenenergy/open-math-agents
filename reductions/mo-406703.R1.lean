import OMAStatements.S_mo_406703

/- Reduction credited to @bigdegenenergy. -/

namespace OMA.R_mo_406703_R1

open Real
open OMA.S_mo_406703 (transform)

/-- The transform on the horizontal axis for positive radial quadratics. -/
def H1 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 ≤ b → ∀ x : ℝ,
    transform (fun p _ => a + b * p ^ 2) x 0 =
      a ^ 2 + a * b * x ^ 2 + 5 * b ^ 2 * x ^ 4 / 24

/-- The rigidity direction for functions not represented by a positive radial quadratic. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ → ℝ,
    Continuous (fun q : ℝ × ℝ => f q.1 q.2) →
    (∀ p θ, f p (θ + 2 * π) = f p θ) →
    (∀ p θ, 0 < f p θ) →
    (∀ p θ, f (-p) (θ + π) = f p θ) →
    (¬ ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ p θ : ℝ, f p θ = a + b * p ^ 2) →
    (∃ c : ℝ, ∀ x y : ℝ, transform f x y = c) →
    ∀ p q θ : ℝ, f p θ = f q θ

lemma innerQuadratic (a d θ : ℝ) :
    (∫ φ in (0 : ℝ)..θ, sin (θ - φ) * (a + d * sin φ ^ 2)) =
      a * (1 - cos θ) + d / 3 * (1 - cos θ) ^ 2 := by
  let P (t : ℝ) := sin θ * (a * sin t + (d / 3) * sin t ^ 3) +
    cos θ * ((a + d) * cos t - (d / 3) * cos t ^ 3)
  have hP (t : ℝ) : HasDerivAt P (sin (θ - t) * (a + d * sin t ^ 2)) t := by
    have hs := (hasDerivAt_sin t).const_mul a
    have hs3 := ((hasDerivAt_sin t).pow 3).const_mul (d / 3)
    have hc := (hasDerivAt_cos t).const_mul (a + d)
    have hc3 := ((hasDerivAt_cos t).pow 3).const_mul (d / 3)
    have h := ((hs.add hs3).const_mul (sin θ)).add ((hc.sub hc3).const_mul (cos θ))
    refine (show HasDerivAt P _ t from h).congr_deriv ?_
    rw [sin_sub]
    linear_combination (d * cos θ * sin t) * (sin_sq_add_cos_sq t)
  have hint : Continuous (fun t : ℝ => sin (θ - t) * (a + d * sin t ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP t)
    (hint.intervalIntegrable 0 θ)]
  dsimp only [P]
  rw [sin_zero, cos_zero]
  linear_combination (a + d / 3 * (sin θ ^ 2 + 1 - cos θ ^ 2)) * (sin_sq_add_cos_sq θ)

private lemma outerQuadratic (a d : ℝ) :
    (∫ t in (0 : ℝ)..(2 * π),
      (a * (1 - cos t) + d / 3 * (1 - cos t) ^ 2) * (a + d * sin t ^ 2)) =
      (2 * π) * (a ^ 2 + a * d + 5 * d ^ 2 / 24) := by
  let A := (a + d) * (a + d / 3)
  let B := -(a + d) * (a + 2 * d / 3)
  let C := -(2 * a * d / 3)
  let D := d * (a + 2 * d / 3)
  let E := -(d ^ 2 / 3)
  let P (t : ℝ) := A * t + B * sin t +
    C * ((t + sin t * cos t) / 2) +
    D * (sin t - sin t ^ 3 / 3) +
    E * ((3 / 8 : ℝ) * t + (3 / 8 : ℝ) * (sin t * cos t) + sin t * cos t ^ 3 / 4)
  have hP (t : ℝ) : HasDerivAt P
      ((a * (1 - cos t) + d / 3 * (1 - cos t) ^ 2) * (a + d * sin t ^ 2)) t := by
    have hi := hasDerivAt_id t
    have hs := hasDerivAt_sin t
    have hc := hasDerivAt_cos t
    have hsc := hs.mul hc
    have hm2 : HasDerivAt (fun u : ℝ => (u + sin u * cos u) / 2) (cos t ^ 2) t := by
      refine ((hi.add hsc).div_const 2).congr_deriv ?_
      linear_combination (-1 / 2 : ℝ) * (sin_sq_add_cos_sq t)
    have hm3 : HasDerivAt (fun u : ℝ => sin u - sin u ^ 3 / 3) (cos t ^ 3) t := by
      refine (hs.sub ((hs.pow 3).div_const 3)).congr_deriv ?_
      linear_combination -cos t * (sin_sq_add_cos_sq t)
    have hm4 : HasDerivAt
        (fun u : ℝ => (3 / 8 : ℝ) * u + (3 / 8 : ℝ) * (sin u * cos u) +
          sin u * cos u ^ 3 / 4) (cos t ^ 4) t := by
      refine (((hi.const_mul (3 / 8 : ℝ)).add (hsc.const_mul (3 / 8 : ℝ))).add
        ((hs.mul (hc.pow 3)).div_const 4)).congr_deriv ?_
      simp only [Pi.pow_apply]
      linear_combination (-(3 / 8 + 3 / 4 * cos t ^ 2)) * (sin_sq_add_cos_sq t)
    have h := ((((hi.const_mul A).add (hs.const_mul B)).add (hm2.const_mul C)).add
      (hm3.const_mul D)).add (hm4.const_mul E)
    refine (show HasDerivAt P _ t from h).congr_deriv ?_
    dsimp [A, B, C, D, E]
    linear_combination (-d * (a * (1 - cos t) + d / 3 * (1 - cos t) ^ 2)) *
      (sin_sq_add_cos_sq t)
  have hint : Continuous (fun t : ℝ =>
      (a * (1 - cos t) + d / 3 * (1 - cos t) ^ 2) * (a + d * sin t ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP t)
    (hint.intervalIntegrable 0 (2 * π))]
  dsimp [P, A, B, C, D, E]
  rw [sin_two_pi, cos_two_pi, sin_zero, cos_zero]
  ring

/-- Direct evaluation proves the quadratic step without using the open remainder. -/
lemma radial_quadratic_formula : H1 := by
  intro a b _ _ x
  let d := b * x ^ 2
  have harg (t : ℝ) : a + b * (0 * cos t - x * sin t) ^ 2 = a + d * sin t ^ 2 := by
    dsimp [d]
    ring
  have hrewrite :
      transform (fun p _ => a + b * p ^ 2) x 0 =
        (1 / (2 * π)) * ∫ t in (0 : ℝ)..(2 * π),
          (a * (1 - cos t) + d / 3 * (1 - cos t) ^ 2) * (a + d * sin t ^ 2) := by
    unfold transform
    apply congrArg ((1 / (2 * π)) * ·)
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    simp_rw [harg]
    rw [intervalIntegral.integral_mul_const, innerQuadratic]
  rw [hrewrite, outerQuadratic]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, one_div_mul_cancel hπ, one_mul]
  dsimp [d]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_406703.main := by
  intro h1 h2 f hc hp hpos he
  constructor
  · intro hconst
    by_cases hquad : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ p θ : ℝ, f p θ = a + b * p ^ 2
    · obtain ⟨a, b, ha, hb, hf⟩ := hquad
      have hfun : f = fun p _ => a + b * p ^ 2 := funext (fun p => funext (hf p))
      obtain ⟨c, hc'⟩ := hconst
      have h01 := (hc' 0 0).trans (hc' 1 0).symm
      rw [hfun, h1 a b ha hb 0, h1 a b ha hb 1] at h01
      have hb0 : b = 0 := by
        by_contra hne
        have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
        have hab : 0 < a * b := mul_pos ha hbpos
        have hbb : 0 ≤ b ^ 2 := sq_nonneg b
        norm_num at h01
        linarith
      intro p q θ
      rw [hf p θ, hf q θ, hb0]
      simp
    · exact h2 f hc hp hpos he hquad hconst
  · intro hind
    refine ⟨transform f 0 0, fun x y => ?_⟩
    unfold transform
    apply congrArg ((1 / (2 * π)) * ·)
    apply intervalIntegral.integral_congr
    intro θ _
    apply intervalIntegral.integral_congr
    intro φ _
    dsimp only
    rw [hind (y * cos φ - x * sin φ) (0 * cos φ - 0 * sin φ) φ,
      hind (y * cos θ - x * sin θ) (0 * cos θ - 0 * sin θ) θ]

end OMA.R_mo_406703_R1
