import OMAStatements.S_mo_403078

open OMA.S_mo_403078

namespace OMA.P_mo_403078

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

@[local simp] theorem diagonal_apply (n : ℕ) (x : E) (i : Fin (n + 1)) :
    diagonal n x i = x := rfl

@[local simp] theorem differences_apply (n : ℕ) (v : Fin (n + 1) → E) (i : Fin n) :
    differences n v i = v i.succ - v 0 := rfl

@[local simp] theorem duplicate_zero (n : ℕ) (v : Fin (n + 1) → E) :
    duplicate n v 0 = v 0 := by
  simp [duplicate, LinearMap.pi_apply, LinearMap.proj_apply]

@[local simp] theorem duplicate_succ (n : ℕ) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) : duplicate n v i.succ = v i := by
  simp [duplicate, LinearMap.pi_apply, LinearMap.proj_apply]

@[local simp] theorem stepDifference_apply (n : ℕ) (v : Fin (n + 2) → E) :
    stepDifference n v = v (Fin.succ (0 : Fin (n + 1))) - v 0 := rfl

theorem prove (E : Type*) [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    Function.Surjective (differences (E := E) n) ∧
    LinearMap.ker (differences (E := E) n) = LinearMap.range (diagonal n) ∧
    Function.Surjective (stepDifference (E := E) n) ∧
    LinearMap.ker (stepDifference (E := E) n) = LinearMap.range (duplicate n) ∧
    (∀ v : Fin (n + 1) → E,
      differences (n + 1) (duplicate n v) = Fin.cases 0 (differences n v)) ∧
    ∀ (F : Type*) [AddCommGroup F] [Module ℂ F] (A : E →ₗ[ℂ] F)
      (v : Fin (n + 1) → E) (i : Fin n),
      differences n (fun j => A (v j)) i = A (differences n v i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨Fin.cases 0 v, ?_⟩
    funext i
    simp
  · ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨v 0, ?_⟩
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ i =>
        have hi := congrFun h i
        change v i.succ - v 0 = 0 at hi
        simpa using (sub_eq_zero.mp hi).symm
    · rintro ⟨x, rfl⟩
      funext i
      simp
  · intro x
    refine ⟨Fin.cases 0 (fun _ => x), ?_⟩
    simp only [stepDifference_apply, Fin.cases_succ, Fin.cases_zero, sub_zero]
  · ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have h' : v (Fin.succ (0 : Fin (n + 1))) = v 0 := by
        exact sub_eq_zero.mp (stepDifference_apply n v ▸ h)
      refine ⟨fun i => v i.succ, ?_⟩
      funext i
      induction i using Fin.cases with
      | zero => simpa only [duplicate_zero] using h'
      | succ i => simp
    · rintro ⟨x, rfl⟩
      simp only [stepDifference_apply, duplicate_succ, duplicate_zero, sub_self]
  · intro v
    funext i
    induction i using Fin.cases with
    | zero =>
      simp only [differences_apply, duplicate_succ, duplicate_zero, sub_self, Fin.cases_zero]
    | succ i => simp
  · intro F _ _ A v i
    simp

end OMA.P_mo_403078

theorem OMA.solution : type_of% @OMA.S_mo_403078.main :=
  OMA.P_mo_403078.prove
