import OMAStatements.S_mo_398376

open OMA.S_mo_398376

namespace OMA.P_mo_398376

set_option maxHeartbeats 1000000 in
def permute {A : Type} (e : A ≃ A) :
    lp (fun _ : A => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : A => ℂ) 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by simp
  exact
    { toFun := fun f => ⟨fun i => f (e i),
        (memℓp_gen_iff hp).2 (e.summable_iff.2 ((lp.memℓp f).summable hp))⟩
      map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => lp.ext (funext fun _ => rfl)
      norm_map' := fun f => by
        simp only [lp.norm_eq_tsum_rpow hp]
        exact congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
          (e.tsum_eq fun i => ‖f i‖ ^ (2 : ENNReal).toReal) }

end OMA.P_mo_398376

open OMA.P_mo_398376

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_398376.main := by
  intro H _
  let e (h : H) := (Equiv.mulLeft h⁻¹).sumCongr (Equiv.refl ℕ)
  let π (h : H) := permute (e h)
  refine ⟨π, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ⊤, ⊥, ?_, ?_, ?_⟩
  · intro f
    apply lp.ext
    funext i
    cases i with
    | inl x =>
      change f (Sum.inl ((1 : H)⁻¹ * x)) = f (Sum.inl x)
      simp
    | inr n => rfl
  · intro g h f
    apply lp.ext
    funext i
    cases i with
    | inl x =>
      change f (Sum.inl ((g * h)⁻¹ * x)) = f (Sum.inl (h⁻¹ * (g⁻¹ * x)))
      rw [mul_inv_rev, mul_assoc]
    | inr n => rfl
  · intro f _ g hg
    have : g = 0 := by simpa using hg
    subst g
    simp
  · intro h
    constructor
    · intro f _
      exact Submodule.mem_top
    · intro g hg
      have : g = 0 := by simpa using hg
      subst g
      simp
  · intro f
    exact ⟨f, Submodule.mem_top, 0, Submodule.zero_mem _, (add_zero f).symm⟩
