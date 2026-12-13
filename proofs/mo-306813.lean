import OMAStatements.S_mo_306813

open OMA.S_mo_306813

namespace OMA.P_mo_306813

variable {R A : Type} [CommRing R] [Ring A] [StarRing A] [Algebra R A]

lemma sandwich (a b c d x : A) :
    a * (b * x * c) * d = (a * b) * x * (c * d) := by
  simp only [mul_assoc]

def adjoint (u : unitary A) : A ≃⋆ₐ[R] A where
  toFun x := (u : A) * x * star (u : A)
  invFun x := star (u : A) * x * (u : A)
  left_inv x := by
    simp only [sandwich, Unitary.coe_star_mul_self, one_mul, mul_one]
  right_inv x := by
    have h : (u : A) * star (u : A) = 1 := Unitary.coe_mul_star_self u
    simp only [sandwich, h, one_mul, mul_one]
  map_add' x y := by rw [mul_add, add_mul]
  map_mul' x y := by
    symm
    calc
      _ = (u : A) * x * (star (u : A) * (u : A)) * y * star (u : A) := by
        simp only [mul_assoc]
      _ = _ := by simp only [Unitary.coe_star_mul_self, mul_one, mul_assoc]
  map_star' x := by simp only [star_mul, star_star, mul_assoc]
  map_smul' r x := by
    simp only [Algebra.smul_def]
    calc
      _ = ((u : A) * algebraMap R A r) * x * star (u : A) := by
        simp only [mul_assoc]
      _ = _ := by rw [← Algebra.commutes]; simp only [mul_assoc]

end OMA.P_mo_306813

open OMA.P_mo_306813

theorem OMA.solution : type_of% @OMA.S_mo_306813.main := by
  intro R A _ _ _ _ _ _
  refine ⟨adjoint, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · apply StarAlgEquiv.ext
    intro x
    change ((1 : unitary A) : A) * x * star ((1 : unitary A) : A) = x
    simp
  · intro u v x
    change ((u * v : unitary A) : A) * x * star ((u * v : unitary A) : A) =
      (u : A) * ((v : A) * x * star (v : A)) * star (u : A)
    rw [Submonoid.coe_mul, star_mul, sandwich]
  · intro u
    apply StarAlgEquiv.ext
    intro x
    change star (u : A) * x * (u : A) =
      (star (u : A)) * x * star (star (u : A))
    rw [star_star]
  · intro u
    rw [Subalgebra.mem_center_iff]
    constructor
    · intro h x
      have hx : (u : A) * x * star (u : A) = x :=
        congrArg (fun e : A ≃⋆ₐ[R] A => e x) h
      have hm := congrArg (fun y : A => y * (u : A)) hx
      simpa only [mul_assoc, Unitary.coe_star_mul_self, mul_one] using hm.symm
    · intro h
      apply StarAlgEquiv.ext
      intro x
      change (u : A) * x * star (u : A) = x
      have hu : (u : A) * star (u : A) = 1 := Unitary.coe_mul_star_self u
      rw [← h x, mul_assoc, hu, mul_one]
