import OMAStatements.S_mo_293640
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Data.Fintype.Perm

open scoped TensorProduct
open OMA.S_mo_293640

namespace OMA.P_mo_293640

abbrev H (G : Type) := G → ℚ

variable {G : Type} [Fintype G] [DecidableEq G]

def ev (i : G) : H G →ₐ[ℚ] ℚ := Pi.evalAlgHom ℚ (fun _ : G => ℚ) i

def pre (f : G → G) : H G →ₐ[ℚ] H G := AlgHom.pi (fun i => ev (f i))

noncomputable def coords (A : Type) [Ring A] [Algebra ℚ A] :
    A ⊗[ℚ] H G ≃ₐ[ℚ] (G → A) := Algebra.TensorProduct.piScalarRight ℚ ℚ A G

noncomputable def slice (A : Type) [Ring A] [Algebra ℚ A] (i : G) :
    A ⊗[ℚ] H G →ₗ[ℚ] A :=
  (Pi.evalAlgHom ℚ (fun _ : G => A) i).toLinearMap ∘ₗ (coords A).toLinearEquiv.toLinearMap

@[simp] theorem slice_tmul (A : Type) [Ring A] [Algebra ℚ A] (i : G) (x : A) (y : H G) :
    slice A i (x ⊗ₜ y) = y i • x := rfl

theorem slice_inj (A : Type) [Ring A] [Algebra ℚ A] {s t : A ⊗[ℚ] H G}
    (h : ∀ i, slice A i s = slice A i t) : s = t :=
  (coords A).injective (funext h)

variable [Group G]

noncomputable def delta : H G →ₐ[ℚ] H G ⊗[ℚ] H G :=
  (coords (H G)).symm.toAlgHom.comp (AlgHom.pi (fun j => pre (· * j)))

@[simp] theorem slice_delta (a : H G) (j i : G) :
    slice (H G) j (delta a) i = a (i * j) := by
  change coords (H G) ((coords (H G)).symm (fun j i => a (i * j))) j i = _
  rw [AlgEquiv.apply_symm_apply]

theorem slice_rt (f : H G →ₗ[ℚ] H G ⊗[ℚ] H G) (k : G) (t : H G ⊗[ℚ] H G) :
    slice (H G ⊗[ℚ] H G) k (f.rTensor (H G) t) = f (slice (H G) k t) := by
  refine LinearMap.congr_fun (f := slice _ k ∘ₗ f.rTensor _) (g := f ∘ₗ slice _ k)
    (TensorProduct.ext' ?_) t
  intro x y
  simp [LinearMap.rTensor_tmul]

theorem slice_assoc (k : G) (t : H G ⊗[ℚ] (H G ⊗[ℚ] H G)) :
    slice (H G ⊗[ℚ] H G) k ((TensorProduct.assoc ℚ (H G) (H G) (H G)).symm t) =
      (slice (H G) k).lTensor (H G) t := by
  refine LinearMap.congr_fun (f := slice _ k ∘ₗ (TensorProduct.assoc ℚ _ _ _).symm.toLinearMap)
    (g := (slice _ k).lTensor _) (TensorProduct.ext_threefold' ?_) t
  intro x y z
  simp [LinearMap.lTensor_tmul, TensorProduct.tmul_smul]

theorem coassocDelta (a : H G) :
    ((delta (G := G)).toLinearMap.rTensor (H G)) (delta a) =
      (TensorProduct.assoc ℚ (H G) (H G) (H G)).symm
        (delta.toLinearMap.lTensor (H G) (delta a)) := by
  apply slice_inj
  intro k
  rw [slice_rt, slice_assoc]
  apply slice_inj
  intro j
  funext i
  have h (t : H G ⊗[ℚ] H G) :
      slice (H G) j ((slice (H G) k).lTensor (H G) (delta.toLinearMap.lTensor (H G) t)) i =
        slice (H G) (j * k) t i := by
    refine LinearMap.congr_fun
      (f := (ev i).toLinearMap ∘ₗ slice _ j ∘ₗ (slice _ k).lTensor _ ∘ₗ delta.toLinearMap.lTensor _)
      (g := (ev i).toLinearMap ∘ₗ slice _ (j * k)) (TensorProduct.ext' ?_) t
    intro x y
    change slice (H G) j (x ⊗ₜ slice (H G) k (delta y)) i = _
    simp only [slice_tmul, slice_delta, LinearMap.comp_apply]
    rfl
  rw [h]
  simp [mul_assoc]

theorem eval_left (t : H G ⊗[ℚ] H G) (i : G) :
    TensorProduct.lid ℚ (H G) ((ev i).toLinearMap.rTensor (H G) t) =
      fun j => slice (H G) j t i := by
  funext j
  refine LinearMap.congr_fun
    (f := (ev j).toLinearMap ∘ₗ (TensorProduct.lid ℚ _).toLinearMap ∘ₗ (ev i).toLinearMap.rTensor _)
    (g := (ev i).toLinearMap ∘ₗ slice _ j) (TensorProduct.ext' ?_) t
  intro x y
  exact mul_comm (x i) (y j)

theorem eval_right (t : H G ⊗[ℚ] H G) (i : G) :
    TensorProduct.rid ℚ (H G) ((ev i).toLinearMap.lTensor (H G) t) = slice (H G) i t := by
  exact LinearMap.congr_fun
    (f := (TensorProduct.rid ℚ _).toLinearMap ∘ₗ (ev i).toLinearMap.lTensor _) (g := slice _ i)
    (TensorProduct.ext' fun x y => rfl) t

noncomputable def coalgebra : Coalgebra ℚ (H G) where
  comul := delta.toLinearMap
  counit := (ev 1).toLinearMap
  coassoc := LinearMap.ext fun a =>
    (congrArg (TensorProduct.assoc ℚ (H G) (H G) (H G)) (coassocDelta a)).trans
      (LinearEquiv.apply_symm_apply _ _)
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro a
    apply (TensorProduct.lid ℚ (H G)).injective
    change TensorProduct.lid ℚ (H G) ((ev (1 : G)).toLinearMap.rTensor (H G) (delta a)) = 1 • a
    rw [eval_left]
    funext j
    simp
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro a
    apply (TensorProduct.rid ℚ (H G)).injective
    change TensorProduct.rid ℚ (H G) ((ev (1 : G)).toLinearMap.lTensor (H G) (delta a)) = 1 • a
    rw [eval_right]
    funext j
    simp

theorem eval_mul (f g : G → G) (t : H G ⊗[ℚ] H G) (i : G) :
    (LinearMap.mul' ℚ (H G) (TensorProduct.map (pre f).toLinearMap (pre g).toLinearMap t)) i =
      slice (H G) (g i) t (f i) := by
  refine LinearMap.congr_fun
    (f := (ev i).toLinearMap ∘ₗ LinearMap.mul' ℚ _ ∘ₗ TensorProduct.map (pre f).toLinearMap (pre g).toLinearMap)
    (g := (ev (f i)).toLinearMap ∘ₗ slice _ (g i)) (TensorProduct.ext' ?_) t
  intro x y
  exact mul_comm (x (f i)) (y (g i))

noncomputable def hopf : HopfAlgebra ℚ (H G) := by
  letI : Coalgebra ℚ (H G) := coalgebra
  letI : Bialgebra ℚ (H G) := Bialgebra.mk' ℚ (H G)
    (map_one (ev 1)) (map_mul (ev 1) _ _) (map_one delta) (map_mul delta _ _)
  exact {
    antipode := (pre (fun i : G => i⁻¹)).toLinearMap
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext
      intro a
      funext i
      change (LinearMap.mul' ℚ (H G)
        (TensorProduct.map (pre Inv.inv).toLinearMap (pre id).toLinearMap (delta a))) i = a 1
      rw [eval_mul, slice_delta, id, inv_mul_cancel]
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext
      intro a
      funext i
      change (LinearMap.mul' ℚ (H G)
        (TensorProduct.map (pre id).toLinearMap (pre Inv.inv).toLinearMap (delta a))) i = a 1
      rw [eval_mul, slice_delta, id, mul_inv_cancel] }

end OMA.P_mo_293640

open OMA.P_mo_293640

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293640.main) := by
  intro h
  let G := Equiv.Perm (Fin 3)
  letI : HopfAlgebra ℚ (H G) := hopf
  let hfin : Module.Finite ℚ (H G) := by
    change Module.Finite ℚ (Equiv.Perm (Fin 3) → ℚ)
    infer_instance
  have hc : IsLeftComoduleAlgebra (delta (G := G)) := by
    constructor
    · exact LinearMap.ext coassocDelta
    · apply LinearMap.ext
      intro a
      change TensorProduct.lid ℚ (H G) ((ev (1 : G)).toLinearMap.rTensor (H G) (delta a)) = a
      rw [eval_left]
      funext k
      simp
  let i : G := Equiv.swap 0 1
  let j : G := Equiv.swap 1 2
  let a : H G := fun g => if g 0 = 2 then 1 else 0
  have ha (k : G) (b : H G) :
      dualAct delta (ev k).toLinearMap b = fun l => b (k * l) :=
    (eval_left (delta b) k).trans (funext fun _ => slice_delta _ _ _)
  have hm : dualMul (ev i).toLinearMap (ev j).toLinearMap = (ev (i * j)).toLinearMap := by
    apply LinearMap.ext
    intro b
    have he (t : H G ⊗[ℚ] H G) :
        LinearMap.mul' ℚ ℚ (TensorProduct.map (ev i).toLinearMap (ev j).toLinearMap t) =
          slice (H G) j t i := by
      refine LinearMap.congr_fun
        (f := LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (ev i).toLinearMap (ev j).toLinearMap)
        (g := (ev i).toLinearMap ∘ₗ slice _ j) (TensorProduct.ext' ?_) t
      intro x y
      exact mul_comm (x i) (y j)
    exact (he (delta b)).trans (slice_delta b j i)
  have bad := (@h ℚ inferInstance (H G) inferInstance hopf hfin
    (H G) inferInstance inferInstance delta hc).2 (ev i).toLinearMap (ev j).toLinearMap a
  rw [hm, ha, ha, ha] at bad
  have hb := congrFun bad (1 : G)
  change (if ((i * j) * 1) 0 = 2 then (1 : ℚ) else 0) =
    (if (j * (i * 1)) 0 = 2 then 1 else 0) at hb
  have hij : (i * j) 0 = 1 := by decide
  have hji : (j * i) 0 = 2 := by decide
  simp [hij, hji] at hb
