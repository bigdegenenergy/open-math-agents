import OMAStatements.S_mo_203943

open OMA.S_mo_203943

namespace OMA.P_mo_203943

def evalAt {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (m : M) :
    R →ₗ[R] M where
  toFun r := r • m
  map_add' r s := add_smul r s m
  map_smul' r s := by
    change (r * s) • m = r • (s • m)
    exact mul_smul r s m

end OMA.P_mo_203943

open OMA.P_mo_203943

theorem OMA.solution : type_of% @OMA.S_mo_203943.main := by
  intro R _
  constructor
  · intro η natural
    have action (M : Type) [AddCommGroup M] [Module R M] (m : M) :
        η M m = (η R 1) • m := by
      have h := natural R M (evalAt m) (1 : R)
      change η M ((1 : R) • m) = (η R 1) • m at h
      simpa only [one_smul] using h
    refine ⟨Subring.mem_center_iff.mpr ?_, action⟩
    intro r
    calc
      r * η R 1 = η R r := by
        simpa only [smul_eq_mul, mul_one] using ((η R).map_smul r (1 : R)).symm
      _ = η R 1 * r := action R r
  · intro z hz
    have commute := Subring.mem_center_iff.mp hz
    let η (M : Type) [AddCommGroup M] [Module R M] : M →ₗ[R] M :=
      { toFun := fun m => z • m
        map_add' := smul_add z
        map_smul' := fun r m => by
          change z • (r • m) = r • (z • m)
          rw [← mul_smul, ← mul_smul, commute r] }
    refine ⟨η, ?_, ?_⟩
    · intro M N _ _ _ _ f m
      change z • f m = f (z • m)
      exact (f.map_smul z m).symm
    · change z * 1 = z
      exact mul_one z
