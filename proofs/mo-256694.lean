import OMAStatements.S_mo_256694
import Mathlib.Tactic

open OMA.S_mo_256694 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_256694.main := by
  intro r u φ f grad_u grad_φ hr B_r B_2r sqNorm dot2 hu hφ hA hC hD hE hF htest
  let A : (Fin 2 → ℝ) → ℝ := fun x => φ x ^ 2 * sqNorm (grad_u x)
  let C : (Fin 2 → ℝ) → ℝ := fun x => 2 * φ x * u x * dot2 (grad_u x) (grad_φ x)
  let D : (Fin 2 → ℝ) → ℝ := fun x => u x ^ 2 * sqNorm (grad_φ x)
  let E : (Fin 2 → ℝ) → ℝ := fun x => |f (u x)| * u x * φ x ^ 2
  let F : (Fin 2 → ℝ) → ℝ := fun x => -(f (u x) * u x * φ x ^ 2)
  change IntegrableOn A B_2r at hA
  change IntegrableOn C B_2r at hC
  change IntegrableOn D B_2r at hD
  change IntegrableOn E B_2r at hE
  change IntegrableOn F B_2r at hF
  change (∫ x in B_2r, A x) + (∫ x in B_2r, C x) = ∫ x in B_2r, F x at htest
  change (∫ x in B_r, sqNorm (grad_u x)) ≤
    4 * (∫ x in B_2r, D x) + 2 * (∫ x in B_2r, E x)
  have measurableBall (s : ℝ) :
      MeasurableSet {x : Fin 2 → ℝ | (x 0) ^ 2 + (x 1) ^ 2 < s ^ 2} := by
    exact measurableSet_lt
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).measurable
      measurable_const
  have hsmall : B_r ⊆ B_2r := by
    intro x hx
    change x 0 ^ 2 + x 1 ^ 2 < r ^ 2 at hx
    change x 0 ^ 2 + x 1 ^ 2 < (2 * r) ^ 2
    nlinarith [sq_pos_of_pos hr]
  have hdom : (∫ x in B_r, sqNorm (grad_u x)) ≤ ∫ x in B_2r, A x := by
    calc
      (∫ x in B_r, sqNorm (grad_u x)) = ∫ x in B_r, A x := by
        apply setIntegral_congr_fun (measurableBall r)
        intro x hx
        simp [A, hφ x hx]
      _ ≤ ∫ x in B_2r, A x := by
        apply setIntegral_mono_set hA
        · exact Filter.Eventually.of_forall (fun x =>
            mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        · exact Filter.Eventually.of_forall hsmall
  have hyoung :
      (∫ x in B_2r, -4 * D x) ≤ ∫ x in B_2r, A x + 2 * C x := by
    apply setIntegral_mono_on (hD.const_mul (-4)) (hA.add (hC.const_mul 2))
      (measurableBall (2 * r))
    intro x _
    dsimp [A, C, D, sqNorm, dot2]
    nlinarith only [sq_nonneg (φ x * grad_u x 0 + 2 * u x * grad_φ x 0),
      sq_nonneg (φ x * grad_u x 1 + 2 * u x * grad_φ x 1)]
  rw [integral_const_mul, integral_add hA (hC.const_mul 2), integral_const_mul] at hyoung
  have hforce : (∫ x in B_2r, F x) ≤ ∫ x in B_2r, E x := by
    apply setIntegral_mono_on hF hE (measurableBall (2 * r))
    intro x hx
    calc
      F x = (-f (u x)) * u x * φ x ^ 2 := by dsimp [F]; ring
      _ ≤ E x := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_abs _) (hu x hx)) (sq_nonneg _)
  linarith only [hdom, hyoung, hforce, htest]
