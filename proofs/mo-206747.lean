import OMAStatements.S_mo_206747
import Mathlib.LinearAlgebra.Prod

open OMA.S_mo_206747

theorem OMA.solution : type_of% @OMA.S_mo_206747.main := by
  constructor
  · intro N ν hν
    let E := EuclideanSpace ℝ (Fin (N + 1))
    let H : Submodule ℝ E := (Submodule.span ℝ {ν})ᗮ
    change ∃ Φ : (H × ℝ) ≃ₗ[ℝ] E, _
    have hunit : inner ℝ ν ν = 1 := by
      rw [real_inner_self_eq_norm_sq, hν, one_pow]
    let F : H × ℝ →ₗ[ℝ] E :=
      H.subtype.coprod (LinearMap.id.smulRight ν)
    let inv (x : E) : H × ℝ :=
      (⟨x - inner ℝ x ν • ν, by
        apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        rw [inner_sub_left, real_inner_smul_left, hunit, mul_one, sub_self]⟩,
        inner ℝ x ν)
    let Φ : (H × ℝ) ≃ₗ[ℝ] E :=
      { F with
        invFun := inv
        left_inv := by
          rintro ⟨v, t⟩
          have hv : inner ℝ (v : E) ν = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
          have ht : inner ℝ ((v : E) + t • ν) ν = t := by
            rw [inner_add_left, hv, real_inner_smul_left, hunit, mul_one, zero_add]
          apply Prod.ext
          · apply Subtype.ext
            change (v : E) + t • ν - inner ℝ ((v : E) + t • ν) ν • ν = (v : E)
            rw [ht, add_sub_cancel_right]
          · exact ht
        right_inv := by
          intro x
          change x - inner ℝ x ν • ν + inner ℝ x ν • ν = x
          exact sub_add_cancel _ _ }
    exact ⟨Φ, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro B G P _ _ _ ι i₁ i₂ heq hpush
    have hi : i₁ = i₂ := by
      ext x
      obtain ⟨b, rfl⟩ := ι.surjective x
      exact DFunLike.congr_fun heq b
    subst i₂
    obtain ⟨φ, hφ, _⟩ := hpush G (MonoidHom.id G) (MonoidHom.id G) rfl
    have hleft (x : G) : φ (i₁ x) = x := DFunLike.congr_fun hφ.1 x
    obtain ⟨p, _, hp⟩ := hpush P i₁ i₁ rfl
    have hcomp : (i₁.comp φ).comp i₁ = i₁ := by
      ext x
      change i₁ (φ (i₁ x)) = i₁ x
      rw [hleft]
    have hid : (MonoidHom.id P).comp i₁ = i₁ := rfl
    have hright : i₁.comp φ = MonoidHom.id P :=
      (hp _ ⟨hcomp, hcomp⟩).trans (hp _ ⟨hid, hid⟩).symm
    let e : P ≃* G :=
      { toFun := φ
        invFun := i₁
        left_inv := fun x => DFunLike.congr_fun hright x
        right_inv := hleft
        map_mul' := φ.map_mul }
    exact ⟨rfl, e, MonoidHom.ext fun _ => rfl⟩
