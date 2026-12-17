import OMAStatements.S_mo_342331

open OMA.S_mo_342331

namespace OMA.P_mo_342331

abbrev N := Multiplicative (ZMod 2 × (ℕ → ZMod 2))
abbrev H := MulAut N
abbrev G := N ⋊[MonoidHom.id H] H

def incl : N →* G := SemidirectProduct.inl

def firstUnitVector : N := Multiplicative.ofAdd ((1 : ZMod 2), 0)

def coordinateVector (j : ℕ) : ℕ → ZMod 2 := Pi.single j 1

def generator (j : ℕ) : N := Multiplicative.ofAdd (0, coordinateVector j)

def shearFun (i : ℕ) (x : N) : N :=
  Multiplicative.ofAdd (x.toAdd.1 + x.toAdd.2 i, x.toAdd.2)

lemma shear_involutive (i : ℕ) : Function.Involutive (shearFun i) := by
  intro x
  apply Multiplicative.toAdd.injective
  change (x.toAdd.1 + x.toAdd.2 i + x.toAdd.2 i, x.toAdd.2) = x.toAdd
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

def shear (i : ℕ) : H where
  toFun := shearFun i
  invFun := shearFun i
  left_inv := shear_involutive i
  right_inv := shear_involutive i
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change
      (x.toAdd.1 + y.toAdd.1 + (x.toAdd.2 i + y.toAdd.2 i), x.toAdd.2 + y.toAdd.2) =
        (x.toAdd.1 + x.toAdd.2 i + (y.toAdd.1 + y.toAdd.2 i), x.toAdd.2 + y.toAdd.2)
    rw [add_add_add_comm]

lemma shear_generator_ne {i j : ℕ} (h : i ≠ j) : shear i (generator j) = generator j := by
  apply Multiplicative.toAdd.injective
  change ((0 : ZMod 2) + coordinateVector j i, coordinateVector j) = (0, coordinateVector j)
  simp [coordinateVector, Pi.single_eq_of_ne h]

lemma shear_generator_self (i : ℕ) : shear i (generator i) = firstUnitVector * generator i := by
  apply Multiplicative.toAdd.injective
  change ((0 : ZMod 2) + coordinateVector i i, coordinateVector i) =
    ((1 : ZMod 2) + 0, 0 + coordinateVector i)
  simp [coordinateVector]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Each shear gives a linear operator that vanishes on all other generator images.
If the first unit vector survives, these operators distinguish infinitely many
linearly independent matrices. -/
lemma kills_firstUnitVector {n : ℕ} (ρ : G →* (Mat n)ˣ) : ρ (incl firstUnitVector) = 1 := by
  classical
  let τ : N →* (Mat n)ˣ := ρ.comp incl
  change τ firstUnitVector = 1
  by_contra hfirst
  let v (j : ℕ) : Mat n := (τ (generator j)).val
  let u (i : ℕ) : (Mat n)ˣ := ρ (SemidirectProduct.inr (shear i))
  let C (i : ℕ) : Mat n →ₗ[ℂ] Mat n :=
    (LinearMap.mulRight ℂ (u i)⁻¹.val).comp
      (LinearMap.mulLeft ℂ (u i).val)
  let D (i : ℕ) : Mat n →ₗ[ℂ] Mat n := C i - LinearMap.id
  have conjugates (i j : ℕ) : C i (v j) = (τ (shear i (generator j))).val := by
    change (u i).val * (τ (generator j)).val * (u i)⁻¹.val =
      (τ (shear i (generator j))).val
    simpa only [u, τ, incl, MonoidHom.comp_apply, MonoidHom.id_apply, map_mul, map_inv,
      Units.val_mul] using
      (congrArg (fun g : G => (ρ g).val)
        (SemidirectProduct.inl_aut (φ := MonoidHom.id H) (shear i) (generator j))).symm
  have offDiag (i j : ℕ) (h : i ≠ j) : D i (v j) = 0 := by
    change C i (v j) - v j = 0
    rw [conjugates, shear_generator_ne h]
    exact sub_self _
  have onDiag (i : ℕ) : D i (v i) ≠ 0 := by
    intro h
    change C i (v i) - v i = 0 at h
    rw [conjugates, shear_generator_self] at h
    have he : τ (firstUnitVector * generator i) = τ (generator i) := Units.ext (sub_eq_zero.mp h)
    apply hfirst
    apply mul_right_cancel (b := τ (generator i))
    rw [← map_mul, he, one_mul]
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℂ) v
  rw [linearIndependent_iff']
  intro s a h i hi
  have hz : ∑ j ∈ s, a j • D i (v j) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (D i) h
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [offDiag i j hj.symm, smul_zero])]
    at hz
  exact (smul_eq_zero.mp hz).resolve_right (onDiag i)

noncomputable def sign : N →* ℂˣ where
  toFun x := if x.toAdd.1 = 0 then 1 else -1
  map_one' := if_pos rfl
  map_mul' x y := by
    change (if x.toAdd.1 + y.toAdd.1 = 0 then (1 : ℂˣ) else -1) =
      (if x.toAdd.1 = 0 then 1 else -1) * (if y.toAdd.1 = 0 then 1 else -1)
    have bits (a : ZMod 2) : a = 0 ∨ a = 1 := by
      have hlt := a.val_lt
      have hv : a.val = 0 ∨ a.val = 1 := by omega
      rcases hv with hv | hv
      · exact Or.inl (ZMod.val_injective 2 (hv.trans (ZMod.val_zero (n := 2)).symm))
      · exact Or.inr (ZMod.val_injective 2 (hv.trans (by decide : (1 : ZMod 2).val = 1).symm))
    rcases bits x.toAdd.1 with hx | hx <;> rcases bits y.toAdd.1 with hy | hy <;>
      simp [hx, hy, CharTwo.add_self_eq_zero]

noncomputable def signRep : N →* (Mat 1)ˣ :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp sign

noncomputable def point {K : Type*} [Group K] (g : K) : CompletionPoints K :=
  (Pi.evalAlgHom ℂ (fun _ : K => ℂ) g).comp (coordinateAlgebra K).val

lemma points_distinct : point firstUnitVector ≠ point (1 : N) := by
  intro h
  let f : coordinateAlgebra N :=
    ⟨fun x => (signRep x).val 0 0, Algebra.subset_adjoin ⟨1, signRep, 0, 0, rfl⟩⟩
  have hf := DFunLike.congr_fun h f
  change Matrix.scalar (Fin 1) (sign firstUnitVector).val 0 0 =
    Matrix.scalar (Fin 1) (sign 1).val 0 0 at hf
  have hc : firstUnitVector.toAdd.1 = 1 := rfl
  have ho : (1 : N).toAdd.1 = 0 := rfl
  norm_num [Matrix.scalar_apply, sign, hc, ho] at hf

lemma images_equal : completionMap incl (point firstUnitVector) = completionMap incl (point 1) := by
  let ev (x : G) : (G → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ (fun _ : G => ℂ) x
  have h : coordinateAlgebra G ≤ (ev (incl firstUnitVector)).equalizer (ev (incl 1)) := by
    apply Algebra.adjoin_le
    rintro f ⟨n, ρ, a, b, rfl⟩
    change (ρ (incl firstUnitVector)).val a b = (ρ (incl 1)).val a b
    rw [kills_firstUnitVector, map_one, map_one]
  apply AlgHom.ext
  intro f
  exact h f.property

end OMA.P_mo_342331

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342331.main) := by
  open OMA.P_mo_342331 in
  intro h
  exact points_distinct
    (h N G H incl SemidirectProduct.rightHom SemidirectProduct.inl_injective
      SemidirectProduct.rightHom_surjective SemidirectProduct.range_inl_eq_ker_rightHom
      images_equal)
