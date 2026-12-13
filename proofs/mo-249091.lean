import OMAStatements.S_mo_249091

open OMA.S_mo_249091

theorem OMA.solution : type_of% @OMA.S_mo_249091.main := by
  constructor
  · intro G _ σ _
    let f (a : G) := a * (σ a)⁻¹
    have fiber (a b : G) : f a = f b ↔ a⁻¹ * b ∈ fixedSubgroup σ := by
      change a * (σ a)⁻¹ = b * (σ b)⁻¹ ↔ σ (a⁻¹ * b) = a⁻¹ * b
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, map_mul, map_inv]
      calc
        a * ((σ a)⁻¹ * σ b) = b ↔ b = a * ((σ a)⁻¹ * σ b) := eq_comm
        _ ↔ a⁻¹ * b = (σ a)⁻¹ * σ b := inv_mul_eq_iff_eq_mul.symm
        _ ↔ (σ a)⁻¹ * σ b = a⁻¹ * b := eq_comm
    let ι : (G ⧸ fixedSubgroup σ) → G := Quotient.lift f fun a b hab =>
      (fiber a b).2 ((QuotientGroup.leftRel_apply).1 hab)
    have eval (a : G) : ι (QuotientGroup.mk a) = f a := rfl
    refine ⟨ι, eval, ?_, ?_⟩
    · intro q r h
      revert h
      refine QuotientGroup.induction_on q fun a => ?_
      refine QuotientGroup.induction_on r fun b => ?_
      intro hab
      exact QuotientGroup.eq.2 ((fiber a b).1 hab)
    · intro h g
      simp only [eval, f, map_mul, mul_inv_rev, mul_assoc]
  · intro G _ _ σ left right h
    apply Isometry.of_dist_eq
    intro x y
    rw [right, left]
