import OMAStatements.S_mo_356622
import Mathlib.Algebra.Group.Units.Equiv

open OMA.S_mo_356622

theorem OMA.solution : type_of% @OMA.S_mo_356622.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro g ρ f
    funext x
    simp only [heckeOp, OMA.S_mo_356622.trans, sub_eq_add_neg, add_right_comm x]
  · intro ρ₁ ρ₂ f
    funext x
    simp only [heckeOp, conv, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun t => ?_
    change ρ₁ s * (ρ₂ t * f (x + s + t)) =
      ρ₁ s * ρ₂ (t + s - s) * f (x + (t + s))
    rw [add_sub_cancel_right, mul_assoc, add_comm t s, add_assoc]
  · intro ρ f
    let shift (s : G) : PiLp 2 (fun _ : G => ℂ) :=
      WithLp.toLp 2 (fun x => f (x + s))
    have hshift (s : G) : ‖shift s‖ = ‖WithLp.toLp 2 f‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      exact congrArg Real.sqrt (Equiv.sum_comp (Equiv.addRight s) fun x => ‖f x‖ ^ 2)
    have hop : WithLp.toLp 2 (heckeOp ρ f) = ∑ s : G, ρ s • shift s := by
      let e := (WithLp.addEquiv 2 (G → ℂ)).symm
      have hf : heckeOp ρ f = ∑ s : G, ρ s • (fun x => f (x + s)) := by
        funext x
        simp [heckeOp, Finset.sum_apply, smul_eq_mul]
      change e (heckeOp ρ f) = _
      rw [hf, map_sum]
      rfl
    rw [hop]
    calc
      ‖∑ s : G, ρ s • shift s‖ ≤ ∑ s : G, ‖ρ s • shift s‖ := norm_sum_le _ _
      _ = (∑ s : G, ‖ρ s‖) * ‖WithLp.toLp 2 f‖ := by
        simp only [norm_smul, hshift, Finset.sum_mul]
