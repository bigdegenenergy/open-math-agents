import OMAStatements.S_mo_277013

open OMA.S_mo_277013
open CategoryTheory
open scoped TensorProduct

namespace OMA.P_mo_277013

section HopfPrelims

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

open Coalgebra Bialgebra HopfAlgebra

lemma repr_eval {M : Type*} [AddCommGroup M] [Module k M]
    (f : A →ₗ[k] A →ₗ[k] M) (a : A) :
    ∑ i ∈ (ℛ k a).index, f ((ℛ k a).left i) ((ℛ k a).right i) =
      TensorProduct.lift f (comul (R := k) a) := by
  rw [← (ℛ k a).eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma repr_eval_any {M ι : Type*} [AddCommGroup M] [Module k M]
    (f : A →ₗ[k] A →ₗ[k] M) {a : A} (r : Coalgebra.Repr k a ι) :
    ∑ i ∈ r.index, f (r.left i) (r.right i) = TensorProduct.lift f (comul (R := k) a) := by
  rw [← r.eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma coassoc_eval {M : Type*} [AddCommGroup M] [Module k M]
    (f : A →ₗ[k] A →ₗ[k] A →ₗ[k] M) (a : A) :
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
      f ((ℛ k ((ℛ k a).left i)).left j) ((ℛ k ((ℛ k a).left i)).right j) ((ℛ k a).right i) =
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
      f ((ℛ k a).left i) ((ℛ k ((ℛ k a).right i)).left j) ((ℛ k ((ℛ k a).right i)).right j) := by
  let g : A ⊗[k] (A ⊗[k] A) →ₗ[k] M :=
    TensorProduct.lift
      { toFun := fun x => TensorProduct.lift (f x)
        map_add' := fun x y => by ext u v; simp
        map_smul' := fun c x => by ext u v; simp }
  have h := congrArg g (Coalgebra.sum_tmul_tmul_eq (ℛ k a)
    (fun i => ℛ k ((ℛ k a).left i)) (fun i => ℛ k ((ℛ k a).right i)))
  simpa [g, map_sum] using h

lemma sum_counit_left {M : Type*} [AddCommGroup M] [Module k M]
    (f : A →ₗ[k] M) (a : A) :
    ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).left i) • f ((ℛ k a).right i) = f a := by
  have h := Coalgebra.sum_counit_smul (ℛ k a)
  conv_rhs => rw [← h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => (map_smul f _ _).symm

lemma sum_smul_counit {ι : Type*} {a : A} (r : Coalgebra.Repr k a ι) :
    ∑ i ∈ r.index, counit (R := k) (r.right i) • r.left i = a := by
  let L : A ⊗[k] k →ₗ[k] A := (TensorProduct.rid k A).toLinearMap
  have h := congrArg L (Coalgebra.sum_tmul_counit_eq (R := k) r)
  rw [map_sum] at h
  simpa only [L, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul] using h

lemma sum_counit_right {M : Type*} [AddCommGroup M] [Module k M]
    (f : A →ₗ[k] M) (a : A) :
    ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).right i) • f ((ℛ k a).left i) = f a := by
  have h := sum_smul_counit (ℛ k a)
  conv_rhs => rw [← h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => (map_smul f _ _).symm

lemma comul_mul_eval {M : Type*} [AddCommGroup M] [Module k M]
    (f : A →ₗ[k] A →ₗ[k] M) (a b : A) :
    ∑ i ∈ (ℛ k (a * b)).index, f ((ℛ k (a * b)).left i) ((ℛ k (a * b)).right i) =
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      f ((ℛ k a).left i * (ℛ k b).left j) ((ℛ k a).right i * (ℛ k b).right j) := by
  rw [repr_eval, Bialgebra.comul_mul, ← (ℛ k a).eq, ← (ℛ k b).eq]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.lift.tmul]
  exact Finset.sum_comm

lemma comul_antipode :
    (comul (R := k) (A := A)) ∘ₗ antipode k =
      (TensorProduct.map (antipode k) (antipode k)) ∘ₗ
        (TensorProduct.comm k A A).toLinearMap ∘ₗ comul := by
  let δ := comul (R := k) (A := A)
  let S := antipode k (A := A)
  let F : A →ₗ[k] A ⊗[k] A := δ ∘ₗ S
  let G : A →ₗ[k] A ⊗[k] A :=
    (TensorProduct.map S S) ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ δ
  have hR : WithConv.toConv δ * WithConv.toConv F = 1 := LinearMap.comul_right_inv
  have hL : WithConv.toConv G * WithConv.toConv δ = 1 := by
    apply WithConv.ext
    ext a
    rw [(ℛ k a).convMul_apply]
    simp only [LinearMap.convOne_def, WithConv.ofConv_toConv, LinearMap.comp_apply,
      Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, LinearEquiv.coe_coe, G, δ, S]
    let f3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A ⊗[k] A :=
      { toFun := fun x =>
          { toFun := fun y =>
              { toFun := fun z =>
                  (antipode k y ⊗ₜ[k] antipode k x) * comul (R := k) z
                map_add' := fun z₁ z₂ => by simp [mul_add]
                map_smul' := fun c z => by simp [Algebra.mul_smul_comm] }
            map_add' := fun y₁ y₂ => by ext z; simp [TensorProduct.add_tmul, add_mul]
            map_smul' := fun c y => by
              ext z
              change (antipode k (c • y) ⊗ₜ[k] antipode k x) * comul (R := k) z =
                c • ((antipode k y ⊗ₜ[k] antipode k x) * comul (R := k) z)
              rw [map_smul, ← TensorProduct.smul_tmul', smul_mul_assoc] }
        map_add' := fun x₁ x₂ => by ext y z; simp [TensorProduct.tmul_add, add_mul]
        map_smul' := fun c x => by ext y z; simp [TensorProduct.tmul_smul, Algebra.smul_mul_assoc] }
    have hstep1 :
        ∑ i ∈ (ℛ k a).index,
          (TensorProduct.map (antipode k) (antipode k))
            ((TensorProduct.comm k A A) (comul (R := k) ((ℛ k a).left i))) *
            comul (R := k) ((ℛ k a).right i) =
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
          f3 ((ℛ k ((ℛ k a).left i)).left j) ((ℛ k ((ℛ k a).left i)).right j)
            ((ℛ k a).right i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (ℛ k ((ℛ k a).left i)).eq]
      simp [f3, map_sum, Finset.sum_mul]
    rw [hstep1, coassoc_eval f3 a]
    have hinner : ∀ b : A,
        ∑ j ∈ (ℛ k b).index, (antipode k ((ℛ k b).left j) ⊗ₜ[k] (1 : A)) *
          comul (R := k) ((ℛ k b).right j) = 1 ⊗ₜ[k] b := by
      intro b
      let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A ⊗[k] A :=
        { toFun := fun x =>
            { toFun := fun y =>
                { toFun := fun z => (antipode k x * y) ⊗ₜ[k] z
                  map_add' := fun z₁ z₂ => by simp [TensorProduct.tmul_add]
                  map_smul' := fun c z => by simp [TensorProduct.tmul_smul] }
              map_add' := fun y₁ y₂ => by ext z; simp [mul_add, TensorProduct.add_tmul]
              map_smul' := fun c y => by ext z; simp [TensorProduct.smul_tmul'] }
          map_add' := fun x₁ x₂ => by ext y z; simp [add_mul, TensorProduct.add_tmul]
          map_smul' := fun c x => by ext y z; simp [TensorProduct.smul_tmul'] }
      have hg :
          ∑ j ∈ (ℛ k b).index, (antipode k ((ℛ k b).left j) ⊗ₜ[k] (1 : A)) *
            comul (R := k) ((ℛ k b).right j) =
          ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k ((ℛ k b).right j)).index,
            g3 ((ℛ k b).left j) ((ℛ k ((ℛ k b).right j)).left l)
              ((ℛ k ((ℛ k b).right j)).right l) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (ℛ k ((ℛ k b).right j)).eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [g3, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hg, ← coassoc_eval g3 b]
      calc
        ∑ i ∈ (ℛ k b).index, ∑ j ∈ (ℛ k ((ℛ k b).left i)).index,
            (antipode k ((ℛ k ((ℛ k b).left i)).left j) * (ℛ k ((ℛ k b).left i)).right j) ⊗ₜ[k]
              (ℛ k b).right i
          = ∑ i ∈ (ℛ k b).index,
              (counit (R := k) ((ℛ k b).left i) • (1 : A)) ⊗ₜ[k] (ℛ k b).right i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← TensorProduct.sum_tmul, sum_antipode_mul_eq_smul]
        _ = ∑ i ∈ (ℛ k b).index, counit (R := k) ((ℛ k b).left i) • ((1 : A) ⊗ₜ[k] (ℛ k b).right i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.smul_tmul']
        _ = 1 ⊗ₜ[k] b := by
            let t1 : A →ₗ[k] A ⊗[k] A :=
              { toFun := fun x => (1 : A) ⊗ₜ[k] x
                map_add' := fun x y => by simp [TensorProduct.tmul_add]
                map_smul' := fun c x => by simp [TensorProduct.tmul_smul] }
            exact sum_counit_left t1 b
    have hstep2 :
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
          f3 ((ℛ k a).left i) ((ℛ k ((ℛ k a).right i)).left j)
            ((ℛ k ((ℛ k a).right i)).right j) =
        ∑ i ∈ (ℛ k a).index,
          ((1 : A) ⊗ₜ[k] antipode k ((ℛ k a).left i)) * ((1 : A) ⊗ₜ[k] (ℛ k a).right i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hinner ((ℛ k a).right i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f3, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hstep2]
    calc
      ∑ i ∈ (ℛ k a).index,
          ((1 : A) ⊗ₜ[k] antipode k ((ℛ k a).left i)) * ((1 : A) ⊗ₜ[k] (ℛ k a).right i)
        = (1 : A) ⊗ₜ[k] (∑ i ∈ (ℛ k a).index, antipode k ((ℛ k a).left i) * (ℛ k a).right i) := by
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Algebra.TensorProduct.tmul_mul_tmul]
      _ = (1 : A) ⊗ₜ[k] (counit (R := k) a • (1 : A)) := by
          rw [sum_antipode_mul_eq_smul]
      _ = counit (R := k) a • (1 : A ⊗[k] A) := by
          rw [TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]
  have hEq : WithConv.toConv G = WithConv.toConv F := left_inv_eq_right_inv hL hR
  exact (WithConv.toConv_injective hEq).symm

lemma comul_antipode_eval {M : Type*} [AddCommGroup M] [Module k M]
    (f : A →ₗ[k] A →ₗ[k] M) (a : A) :
    ∑ i ∈ (ℛ k (antipode k a)).index,
      f ((ℛ k (antipode k a)).left i) ((ℛ k (antipode k a)).right i) =
    ∑ i ∈ (ℛ k a).index,
      f (antipode k ((ℛ k a).right i)) (antipode k ((ℛ k a).left i)) := by
  rw [repr_eval]
  have h := LinearMap.congr_fun (comul_antipode (k := k) (A := A)) a
  simp only [LinearMap.comp_apply] at h
  rw [h, ← (ℛ k a).eq]
  simp [map_sum]

/-- Convolution product of two algebra maps `A →ₐ[k] k`. -/
noncomputable def algConvMul (γ₁ γ₂ : A →ₐ[k] k) : A →ₐ[k] k :=
  AlgHom.ofLinearMap
    { toFun := fun a => ∑ i ∈ (ℛ k a).index, γ₁ ((ℛ k a).left i) * γ₂ ((ℛ k a).right i)
      map_add' := fun a b => by
        let f : A →ₗ[k] A →ₗ[k] k :=
          LinearMap.mk₂ k (fun x y => γ₁ x * γ₂ y)
            (fun x₁ x₂ y => by simp [add_mul])
            (fun c x y => by simp [mul_assoc])
            (fun x y₁ y₂ => by simp [mul_add])
            (fun c x y => by simp [mul_left_comm])
        change ∑ i ∈ (ℛ k (a + b)).index, f ((ℛ k (a + b)).left i) ((ℛ k (a + b)).right i) =
          (∑ i ∈ (ℛ k a).index, f ((ℛ k a).left i) ((ℛ k a).right i)) +
          (∑ i ∈ (ℛ k b).index, f ((ℛ k b).left i) ((ℛ k b).right i))
        rw [repr_eval f, repr_eval f, repr_eval f, map_add, map_add]
      map_smul' := fun c a => by
        let f : A →ₗ[k] A →ₗ[k] k :=
          LinearMap.mk₂ k (fun x y => γ₁ x * γ₂ y)
            (fun x₁ x₂ y => by simp [add_mul])
            (fun c x y => by simp [mul_assoc])
            (fun x y₁ y₂ => by simp [mul_add])
            (fun c x y => by simp [mul_left_comm])
        change ∑ i ∈ (ℛ k (c • a)).index, f ((ℛ k (c • a)).left i) ((ℛ k (c • a)).right i) =
          c • ∑ i ∈ (ℛ k a).index, f ((ℛ k a).left i) ((ℛ k a).right i)
        rw [repr_eval f, repr_eval f, map_smul, map_smul] }
    (by
      let f : A →ₗ[k] A →ₗ[k] k :=
        LinearMap.mk₂ k (fun x y => γ₁ x * γ₂ y)
          (fun x₁ x₂ y => by simp [add_mul])
          (fun c x y => by simp [mul_assoc])
          (fun x y₁ y₂ => by simp [mul_add])
          (fun c x y => by simp [mul_left_comm])
      change ∑ i ∈ (ℛ k (1 : A)).index, f ((ℛ k 1).left i) ((ℛ k 1).right i) = 1
      rw [repr_eval, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.lift.tmul]
      simp [f])
    (fun a b => by
      let f : A →ₗ[k] A →ₗ[k] k :=
        LinearMap.mk₂ k (fun x y => γ₁ x * γ₂ y)
          (fun x₁ x₂ y => by simp [add_mul])
          (fun c x y => by simp [mul_assoc])
          (fun x y₁ y₂ => by simp [mul_add])
          (fun c x y => by simp [mul_left_comm])
      change ∑ i ∈ (ℛ k (a * b)).index, f ((ℛ k (a * b)).left i) ((ℛ k (a * b)).right i) =
        (∑ i ∈ (ℛ k a).index, γ₁ ((ℛ k a).left i) * γ₂ ((ℛ k a).right i)) *
        (∑ j ∈ (ℛ k b).index, γ₁ ((ℛ k b).left j) * γ₂ ((ℛ k b).right j))
      rw [comul_mul_eval f a b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, LinearMap.mk₂_apply, map_mul]
      ring)

/-- Convolution inverse of an algebra map `γ : A →ₐ[k] k`, given by `γ ∘ S`. -/
noncomputable def algConvInv (γ : A →ₐ[k] k) : A →ₐ[k] k :=
  AlgHom.ofLinearMap (γ.toLinearMap ∘ₗ antipode k)
    (by simp)
    (fun x y => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, antipode_mul_antidistrib, map_mul]
      ring)

lemma algConvMul_assoc (γ₁ γ₂ γ₃ : A →ₐ[k] k) :
    algConvMul (algConvMul γ₁ γ₂) γ₃ = algConvMul γ₁ (algConvMul γ₂ γ₃) := by
  ext a
  change ∑ i ∈ (ℛ k a).index,
      (∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
        γ₁ ((ℛ k ((ℛ k a).left i)).left j) * γ₂ ((ℛ k ((ℛ k a).left i)).right j)) *
        γ₃ ((ℛ k a).right i) =
    ∑ i ∈ (ℛ k a).index,
      γ₁ ((ℛ k a).left i) *
      (∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
        γ₂ ((ℛ k ((ℛ k a).right i)).left j) * γ₃ ((ℛ k ((ℛ k a).right i)).right j))
  let f : A →ₗ[k] A →ₗ[k] A →ₗ[k] k :=
    { toFun := fun x =>
        LinearMap.mk₂ k (fun y z => γ₁ x * γ₂ y * γ₃ z)
          (fun y₁ y₂ z => by simp [mul_add, add_mul])
          (fun c y z => by simp; ring)
          (fun y z₁ z₂ => by simp [mul_add])
          (fun c y z => by simp; ring)
      map_add' := fun x₁ x₂ => by ext y z; simp [add_mul]
      map_smul' := fun c x => by ext y z; simp; ring }
  have h := coassoc_eval f a
  simpa [f, Finset.sum_mul, Finset.mul_sum, mul_assoc] using h

lemma algConvMul_counit_left (γ : A →ₐ[k] k) :
    algConvMul (Bialgebra.counitAlgHom k A) γ = γ := by
  ext a
  change ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).left i) * γ ((ℛ k a).right i) = γ a
  simpa [smul_eq_mul] using sum_counit_left γ.toLinearMap a

lemma algConvMul_counit_right (γ : A →ₐ[k] k) :
    algConvMul γ (Bialgebra.counitAlgHom k A) = γ := by
  ext a
  change ∑ i ∈ (ℛ k a).index, γ ((ℛ k a).left i) * counit (R := k) ((ℛ k a).right i) = γ a
  have h := sum_counit_right γ.toLinearMap a
  simpa [smul_eq_mul, mul_comm] using h

lemma algConvMul_inv_left (γ : A →ₐ[k] k) :
    algConvMul (algConvInv γ) γ = Bialgebra.counitAlgHom k A := by
  ext a
  change ∑ i ∈ (ℛ k a).index, γ (antipode k ((ℛ k a).left i)) * γ ((ℛ k a).right i) =
    counit (R := k) a
  have h : ∑ i ∈ (ℛ k a).index, γ (antipode k ((ℛ k a).left i)) * γ ((ℛ k a).right i) =
      γ (∑ i ∈ (ℛ k a).index, antipode k ((ℛ k a).left i) * (ℛ k a).right i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_mul γ _ _).symm
  rw [h, sum_antipode_mul_eq_smul, map_smul, map_one, smul_eq_mul, mul_one]

lemma algConvMul_inv_right (γ : A →ₐ[k] k) :
    algConvMul γ (algConvInv γ) = Bialgebra.counitAlgHom k A := by
  ext a
  change ∑ i ∈ (ℛ k a).index, γ ((ℛ k a).left i) * γ (antipode k ((ℛ k a).right i)) =
    counit (R := k) a
  have h : ∑ i ∈ (ℛ k a).index, γ ((ℛ k a).left i) * γ (antipode k ((ℛ k a).right i)) =
      γ (∑ i ∈ (ℛ k a).index, (ℛ k a).left i * antipode k ((ℛ k a).right i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_mul γ _ _).symm
  rw [h, sum_mul_antipode_eq_smul, map_smul, map_one, smul_eq_mul, mul_one]

lemma algHom_antipode_sq (γ : A →ₐ[k] k) (a : A) :
    γ (antipode k (antipode k a)) = γ a := by
  have h1 : algConvInv (algConvInv γ) = γ := by
    calc
      algConvInv (algConvInv γ)
        = algConvMul (algConvInv (algConvInv γ)) (Bialgebra.counitAlgHom k A) :=
          (algConvMul_counit_right _).symm
      _ = algConvMul (algConvInv (algConvInv γ)) (algConvMul (algConvInv γ) γ) := by
          rw [algConvMul_inv_left]
      _ = algConvMul (algConvMul (algConvInv (algConvInv γ)) (algConvInv γ)) γ := by
          rw [algConvMul_assoc]
      _ = algConvMul (Bialgebra.counitAlgHom k A) γ := by
          rw [algConvMul_inv_left]
      _ = γ := algConvMul_counit_left γ
  exact congrArg (fun f => f a) h1

/-- Convolution power of an algebra map `γ : A →ₐ[k] k`. -/
noncomputable def algConvPow (γ : A →ₐ[k] k) : ℕ → (A →ₐ[k] k)
  | 0 => Bialgebra.counitAlgHom k A
  | r + 1 => algConvMul γ (algConvPow γ r)

end HopfPrelims

section Integrals

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

open Coalgebra Bialgebra HopfAlgebra

/-- Space of right integrals in `A*`. -/
def rightIntDual (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] :
    Submodule k (Module.Dual k A) where
  carrier := { f | ∀ x : A, ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) • (ℛ k x).right i = f x • (1 : A) }
  add_mem' {f g} hf hg x := by
    simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hf x, hg x]
  zero_mem' x := by simp
  smul_mem' c {f} hf x := by
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hf x]

/-- Space of left integrals in `A*`. -/
def leftIntDual (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] :
    Submodule k (Module.Dual k A) where
  carrier := { f | ∀ x : A, ∑ i ∈ (ℛ k x).index, f ((ℛ k x).right i) • (ℛ k x).left i = f x • (1 : A) }
  add_mem' {f g} hf hg x := by
    simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hf x, hg x]
  zero_mem' x := by simp
  smul_mem' c {f} hf x := by
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hf x]

/-- Equivalent characterization of `rightIntDual` using the antipode. -/
lemma mem_rightIntDual_iff_antipode (f : Module.Dual k A) :
    f ∈ rightIntDual k A ↔
      ∀ x : A, ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) • antipode k ((ℛ k x).right i) = f x • (1 : A) := by
  constructor
  · intro hf x
    have h := congrArg (antipode k) (hf x)
    simpa [map_sum, map_smul, antipode_one] using h
  · intro hf x
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w => f u • (antipode k v * w))
            (fun v₁ v₂ w => by simp [add_mul, smul_add])
            (fun c v w => by simp [smul_smul, mul_comm])
            (fun v w₁ w₂ => by simp [mul_add, smul_add])
            (fun c v w => by simp [smul_smul, mul_comm])
        map_add' := fun u₁ u₂ => by ext v w; simp [add_smul]
        map_smul' := fun c u => by ext v w; simp [smul_smul] }
    have h1 := coassoc_eval g3 x
    have hL :
        ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
          g3 ((ℛ k ((ℛ k x).left i)).left j) ((ℛ k ((ℛ k x).left i)).right j) ((ℛ k x).right i) =
        ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) • (ℛ k x).right i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul :
          ∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
            f ((ℛ k ((ℛ k x).left i)).left j) •
              (antipode k ((ℛ k ((ℛ k x).left i)).right j) * (ℛ k x).right i) =
          (∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
            f ((ℛ k ((ℛ k x).left i)).left j) •
              antipode k ((ℛ k ((ℛ k x).left i)).right j)) * (ℛ k x).right i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc]
      change ∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
        f ((ℛ k ((ℛ k x).left i)).left j) •
          (antipode k ((ℛ k ((ℛ k x).left i)).right j) * (ℛ k x).right i) = _
      rw [hmul, hf ((ℛ k x).left i), smul_mul_assoc, one_mul]
    have hR :
        ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
          g3 ((ℛ k x).left i) ((ℛ k ((ℛ k x).right i)).left j) ((ℛ k ((ℛ k x).right i)).right j) =
        f x • (1 : A) := by
      calc
        ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
            f ((ℛ k x).left i) •
              (antipode k ((ℛ k ((ℛ k x).right i)).left j) * (ℛ k ((ℛ k x).right i)).right j)
          = ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) •
              (∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
                antipode k ((ℛ k ((ℛ k x).right i)).left j) * (ℛ k ((ℛ k x).right i)).right j) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.smul_sum).symm
        _ = ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) • (counit (R := k) ((ℛ k x).right i) • (1 : A)) := by
            refine Finset.sum_congr rfl fun i _ => by rw [sum_antipode_mul_eq_smul]
        _ = (∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).right i) • f ((ℛ k x).left i)) • (1 : A) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_eq_mul, mul_comm]
        _ = f x • (1 : A) := by rw [sum_counit_right f x]
    rw [← hL, h1, hR]

/-- Equivalent characterization of `leftIntDual` using the antipode. -/
lemma mem_leftIntDual_iff_antipode (f : Module.Dual k A) :
    f ∈ leftIntDual k A ↔
      ∀ x : A, ∑ i ∈ (ℛ k x).index, f ((ℛ k x).right i) • antipode k ((ℛ k x).left i) = f x • (1 : A) := by
  constructor
  · intro hf x
    have h := congrArg (antipode k) (hf x)
    simpa [map_sum, map_smul, antipode_one] using h
  · intro hf x
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w => f w • (u * antipode k v))
            (fun v₁ v₂ w => by simp [mul_add, smul_add])
            (fun c v w => by simp [smul_smul, mul_comm])
            (fun v w₁ w₂ => by simp [add_smul])
            (fun c v w => by simp [smul_smul])
        map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, smul_add]
        map_smul' := fun c u => by ext v w; simp [smul_smul, mul_comm] }
    have h1 := coassoc_eval g3 x
    have hL :
        ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
          g3 ((ℛ k ((ℛ k x).left i)).left j) ((ℛ k ((ℛ k x).left i)).right j) ((ℛ k x).right i) =
        f x • (1 : A) := by
      calc
        ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
            f ((ℛ k x).right i) •
              ((ℛ k ((ℛ k x).left i)).left j * antipode k ((ℛ k ((ℛ k x).left i)).right j))
          = ∑ i ∈ (ℛ k x).index, f ((ℛ k x).right i) •
              (∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
                (ℛ k ((ℛ k x).left i)).left j * antipode k ((ℛ k ((ℛ k x).left i)).right j)) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.smul_sum).symm
        _ = ∑ i ∈ (ℛ k x).index, f ((ℛ k x).right i) • (counit (R := k) ((ℛ k x).left i) • (1 : A)) := by
            refine Finset.sum_congr rfl fun i _ => by rw [sum_mul_antipode_eq_smul]
        _ = (∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).left i) • f ((ℛ k x).right i)) • (1 : A) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_eq_mul, mul_comm]
        _ = f x • (1 : A) := by rw [sum_counit_left f x]
    have hR :
        ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
          g3 ((ℛ k x).left i) ((ℛ k ((ℛ k x).right i)).left j) ((ℛ k ((ℛ k x).right i)).right j) =
        ∑ i ∈ (ℛ k x).index, f ((ℛ k x).right i) • (ℛ k x).left i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul :
          ∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
            f ((ℛ k ((ℛ k x).right i)).right j) •
              ((ℛ k x).left i * antipode k ((ℛ k ((ℛ k x).right i)).left j)) =
          (ℛ k x).left i *
            (∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
              f ((ℛ k ((ℛ k x).right i)).right j) •
                antipode k ((ℛ k ((ℛ k x).right i)).left j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      change ∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
        f ((ℛ k ((ℛ k x).right i)).right j) •
          ((ℛ k x).left i * antipode k ((ℛ k ((ℛ k x).right i)).left j)) = _
      rw [hmul, hf ((ℛ k x).right i), mul_smul_comm, mul_one]
    rw [← hR, ← h1, hL]

/-- Right action of `A` on `A*`: `(f ↼ a)(x) = f(a * x)`. -/
def dualRightAct (f : Module.Dual k A) (a : A) : Module.Dual k A where
  toFun x := f (a * x)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [mul_smul_comm]

/-- Left action of `A` on `A*`: `(a ⇀ f)(x) = f(x * a)`. -/
def dualLeftAct (a : A) (f : Module.Dual k A) : Module.Dual k A where
  toFun x := f (x * a)
  map_add' x y := by simp [add_mul]
  map_smul' c x := by simp [smul_mul_assoc]

set_option maxHeartbeats 2400000 in
/-- Fundamental Theorem of Hopf Modules for `A*` (right version):
`rightIntDual k A ⊗[k] A ≃ₗ[k] Module.Dual k A` via `λ ⊗ a ↦ λ ↼ a`. -/
lemma exists_rightHopfModuleEquiv :
    ∃ e : (rightIntDual k A) ⊗[k] A ≃ₗ[k] Module.Dual k A,
      ∀ (lam : rightIntDual k A) (a : A), e (lam ⊗ₜ[k] a) = dualRightAct lam.1 a := by
  let b := Module.finBasis k A
  let ι := Fin (Module.finrank k A)
  -- Helper: evaluate `f ↦ (x ↦ ∑ f(x_(1)) • S(x_(2)))`
  let evR (f : Module.Dual k A) (x : A) : A :=
    ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) • antipode k ((ℛ k x).right i)
  have hevR_lin : ∀ f : Module.Dual k A, IsLinearMap k (evR f) := fun f => by
    let h2 : A →ₗ[k] A →ₗ[k] A :=
      LinearMap.mk₂ k (fun u v => f u • antipode k v)
        (fun u₁ u₂ v => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
        (fun u v₁ v₂ => by simp [smul_add])
        (fun c u v => by simp [smul_smul, mul_comm])
    have heq : evR f = (TensorProduct.lift h2 ∘ₗ comul (R := k)) := by
      ext x; exact repr_eval h2 x
    rw [heq]; exact (TensorProduct.lift h2 ∘ₗ comul (R := k)).isLinear
  let ρComp (f : Module.Dual k A) (j : ι) : Module.Dual k A :=
    { toFun := fun x => b.repr (evR f x) j
      map_add' := fun x y => by rw [(hevR_lin f).map_add, map_add, Finsupp.add_apply]
      map_smul' := fun c x => by rw [(hevR_lin f).map_smul, map_smul, Finsupp.smul_apply, RingHom.id_apply] }
  have hρ_sum : ∀ (f : Module.Dual k A) (x : A),
      ∑ j : ι, ρComp f j x • b j = evR f x := fun f x => b.sum_repr (evR f x)
  -- Projection `P : A* → rightIntDual k A`
  let Pfun (f : Module.Dual k A) : Module.Dual k A :=
    { toFun := fun x => ∑ j : ι, ρComp f j (antipode k (b j) * x)
      map_add' := fun x y => by
        simp only [mul_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  -- Key identity: `evR (f ↼ a) x = ∑ evR f (a_(1) * x) * a_(2)`
  have hevR_act : ∀ (f : Module.Dual k A) (a x : A),
      evR (dualRightAct f a) x =
        ∑ i ∈ (ℛ k a).index, evR f ((ℛ k a).left i * x) * (ℛ k a).right i := by
    intro f a x
    dsimp only [evR, dualRightAct]
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w =>
            ∑ l ∈ (ℛ k x).index,
              f (u * (ℛ k x).left l) • (antipode k ((ℛ k x).right l) * (antipode k v * w)))
            (fun v₁ v₂ w => by simp [add_mul, mul_add, smul_add, Finset.sum_add_distrib])
            (fun c v w => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun l _ => by
                rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_comm])
            (fun v w₁ w₂ => by simp [mul_add, smul_add, Finset.sum_add_distrib])
            (fun c v w => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun l _ => by
                rw [mul_smul_comm, mul_smul_comm, smul_comm])
        map_add' := fun u₁ u₂ => by
          ext v w; simp [add_mul, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext v w; simp [smul_mul_assoc, smul_smul, Finset.smul_sum] }
    have hco := coassoc_eval g3 a
    have hL :
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
          g3 ((ℛ k ((ℛ k a).left i)).left j) ((ℛ k ((ℛ k a).left i)).right j) ((ℛ k a).right i) =
        ∑ i ∈ (ℛ k a).index,
          (∑ l ∈ (ℛ k ((ℛ k a).left i * x)).index,
            f ((ℛ k ((ℛ k a).left i * x)).left l) •
              antipode k ((ℛ k ((ℛ k a).left i * x)).right l)) * (ℛ k a).right i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let h2 : A →ₗ[k] A →ₗ[k] A :=
        LinearMap.mk₂ k (fun u v => f u • antipode k v)
          (fun u₁ u₂ v => by simp [add_smul])
          (fun c u v => by simp [smul_smul])
          (fun u v₁ v₂ => by simp [smul_add])
          (fun c u v => by simp [smul_smul, mul_comm])
      change _ = (∑ l ∈ (ℛ k ((ℛ k a).left i * x)).index,
        h2 ((ℛ k ((ℛ k a).left i * x)).left l) ((ℛ k ((ℛ k a).left i * x)).right l)) *
          (ℛ k a).right i
      rw [comul_mul_eval h2 ((ℛ k a).left i) x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [g3, h2, antipode_mul_antidistrib, smul_mul_assoc, mul_assoc]
    have hR :
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
          g3 ((ℛ k a).left i) ((ℛ k ((ℛ k a).right i)).left j) ((ℛ k ((ℛ k a).right i)).right j) =
        ∑ l ∈ (ℛ k x).index, f (a * (ℛ k x).left l) • antipode k ((ℛ k x).right l) := by
      calc
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
            ∑ l ∈ (ℛ k x).index,
              f ((ℛ k a).left i * (ℛ k x).left l) •
                (antipode k ((ℛ k x).right l) *
                  (antipode k ((ℛ k ((ℛ k a).right i)).left j) * (ℛ k ((ℛ k a).right i)).right j))
          = ∑ i ∈ (ℛ k a).index, ∑ l ∈ (ℛ k x).index,
              f ((ℛ k a).left i * (ℛ k x).left l) •
                (antipode k ((ℛ k x).right l) *
                  (∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
                    antipode k ((ℛ k ((ℛ k a).right i)).left j) *
                      (ℛ k ((ℛ k a).right i)).right j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.smul_sum]
        _ = ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).right i) •
              (∑ l ∈ (ℛ k x).index,
                f ((ℛ k a).left i * (ℛ k x).left l) • antipode k ((ℛ k x).right l)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [sum_antipode_mul_eq_smul, mul_smul_comm, mul_one, smul_comm]
        _ = ∑ l ∈ (ℛ k x).index, f (a * (ℛ k x).left l) • antipode k ((ℛ k x).right l) := by
            let t : A →ₗ[k] A :=
              { toFun := fun u =>
                  ∑ l ∈ (ℛ k x).index, f (u * (ℛ k x).left l) • antipode k ((ℛ k x).right l)
                map_add' := fun u₁ u₂ => by simp [add_mul, add_smul, Finset.sum_add_distrib]
                map_smul' := fun c u => by simp [smul_smul, Finset.smul_sum] }
            exact sum_counit_right t a
    change ∑ i ∈ (ℛ k x).index, f (a * (ℛ k x).left i) • antipode k ((ℛ k x).right i) = _
    rw [← hR, ← hco, hL]
  -- Coassociativity of `ρComp`: `∑ j, evR (ρComp f j) x ⊗ b j = ∑ j, ρComp f j x • Δ(b j)`
  have hcoassoc_ρ : ∀ (f : Module.Dual k A) (x : A),
      ∑ j : ι, evR (ρComp f j) x ⊗ₜ[k] b j =
        ∑ j : ι, ρComp f j x • comul (R := k) (b j) := by
    intro f x
    have h1 : ∀ y : A,
        ∑ j : ι, b.repr y j • comul (R := k) (b j) = comul (R := k) y := fun y => by
      conv_rhs => rw [← b.sum_repr y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => (map_smul (comul (R := k)) _ _).symm
    change _ = ∑ j : ι, b.repr (evR f x) j • comul (R := k) (b j)
    rw [h1 (evR f x)]
    -- Both sides equal `∑ f(x_(1)) • Δ(S(x_(2)))`!
    have hRHS : comul (R := k) (evR f x) =
        ∑ i ∈ (ℛ k x).index, ∑ l ∈ (ℛ k ((ℛ k x).right i)).index,
          f ((ℛ k x).left i) •
            (antipode k ((ℛ k ((ℛ k x).right i)).right l) ⊗ₜ[k]
              antipode k ((ℛ k ((ℛ k x).right i)).left l)) := by
      dsimp only [evR]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have hc := LinearMap.congr_fun (comul_antipode (k := k) (A := A)) ((ℛ k x).right i)
      simp only [LinearMap.comp_apply] at hc
      rw [hc, ← (ℛ k ((ℛ k x).right i)).eq]
      simp [map_sum, Finset.smul_sum]
    have hLHS :
        ∑ j : ι, evR (ρComp f j) x ⊗ₜ[k] b j =
        ∑ i ∈ (ℛ k x).index, ∑ l ∈ (ℛ k ((ℛ k x).left i)).index,
          f ((ℛ k ((ℛ k x).left i)).left l) •
            (antipode k ((ℛ k x).right i) ⊗ₜ[k]
              antipode k ((ℛ k ((ℛ k x).left i)).right l)) := by
      dsimp only [evR]
      simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsum : ∑ j : ι, ρComp f j ((ℛ k x).left i) • b j = evR f ((ℛ k x).left i) :=
        hρ_sum f ((ℛ k x).left i)
      calc
        ∑ j : ι, ρComp f j ((ℛ k x).left i) • (antipode k ((ℛ k x).right i) ⊗ₜ[k] b j)
          = antipode k ((ℛ k x).right i) ⊗ₜ[k] (∑ j : ι, ρComp f j ((ℛ k x).left i) • b j) := by
            rw [TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun j _ => (TensorProduct.tmul_smul _ _ _).symm
        _ = antipode k ((ℛ k x).right i) ⊗ₜ[k] evR f ((ℛ k x).left i) := by rw [hsum]
        _ = ∑ l ∈ (ℛ k ((ℛ k x).left i)).index,
              f ((ℛ k ((ℛ k x).left i)).left l) •
                (antipode k ((ℛ k x).right i) ⊗ₜ[k]
                  antipode k ((ℛ k ((ℛ k x).left i)).right l)) := by
            dsimp only [evR]
            rw [TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun l _ => TensorProduct.tmul_smul _ _ _
    rw [hLHS, hRHS]
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A ⊗[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w => f u • (antipode k w ⊗ₜ[k] antipode k v))
            (fun v₁ v₂ w => by simp [TensorProduct.tmul_add, smul_add])
            (fun c v w => by rw [map_smul, TensorProduct.tmul_smul, smul_comm])
            (fun v w₁ w₂ => by simp [TensorProduct.add_tmul, smul_add])
            (fun c v w => by rw [map_smul, ← TensorProduct.smul_tmul', smul_comm])
        map_add' := fun u₁ u₂ => by ext v w; simp [add_smul]
        map_smul' := fun c u => by ext v w; simp [smul_smul] }
    exact coassoc_eval g3 x
  -- Prove `Pfun f ∈ rightIntDual k A`
  have hP_mem : ∀ f : Module.Dual k A, Pfun f ∈ rightIntDual k A := by
    intro f
    rw [mem_rightIntDual_iff_antipode]
    intro x
    change evR (Pfun f) x = Pfun f x • (1 : A)
    have hevP : evR (Pfun f) x =
        ∑ j : ι, evR (dualRightAct (ρComp f j) (antipode k (b j))) x := by
      dsimp only [evR, Pfun, dualRightAct, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
    rw [hevP]
    simp_rw [hevR_act]
    -- Apply linear map `u ⊗ v ↦ ∑ l, evR (ρComp f ·) ...` via `hcoassoc_ρ`?
    -- Actually `∑ j, ∑ l, evR (ρComp f j) (S(b j)_(1) * x) * S(b j)_(2)`
    -- Use `h : ∑ j, ρComp f j y ⊗ b j` and apply `m(u ⊗ v) = ∑ u_(1) * v`!
    -- Even simpler: let `T : A ⊗[k] A →ₗ[k] A` send `u ⊗ v ↦ u * v` after applying `S`?
    -- Wait: we have `∑ j, ∑ l, evR (ρComp f j) ((S(b j))_(1) * x) * (S(b j))_(2)`
    -- Use `comul_antipode` on `b j`!
    have h1 : ∀ j : ι,
        ∑ l ∈ (ℛ k (antipode k (b j))).index,
          evR (ρComp f j) ((ℛ k (antipode k (b j))).left l * x) *
            (ℛ k (antipode k (b j))).right l =
        ∑ l ∈ (ℛ k (b j)).index,
          evR (ρComp f j) (antipode k ((ℛ k (b j)).right l) * x) *
            antipode k ((ℛ k (b j)).left l) := by
      intro j
      let m : A →ₗ[k] A →ₗ[k] A :=
        LinearMap.mk₂ k (fun u v => evR (ρComp f j) (u * x) * v)
          (fun u₁ u₂ v => by rw [add_mul, (hevR_lin _).map_add, add_mul])
          (fun c u v => by rw [smul_mul_assoc, (hevR_lin _).map_smul, smul_mul_assoc])
          (fun u v₁ v₂ => by rw [mul_add])
          (fun c u v => by rw [mul_smul_comm])
      exact comul_antipode_eval m (b j)
    simp_rw [h1]
    have hexpand : ∀ (j : ι) (y : A),
        evR (ρComp f j) y = ∑ u : ι, b.repr y u • evR (ρComp f j) (b u) := fun j y => by
      let F : A →ₗ[k] A := (hevR_lin (ρComp f j)).mk' (evR (ρComp f j))
      change F y = ∑ u : ι, b.repr y u • F (b u)
      conv_lhs => rw [← b.sum_repr y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => map_smul F _ _
    have h4 :
        ∑ j : ι, ∑ l ∈ (ℛ k (b j)).index,
          evR (ρComp f j) (antipode k ((ℛ k (b j)).right l) * x) *
            antipode k ((ℛ k (b j)).left l) =
        ∑ u : ι, ∑ j : ι, ∑ l ∈ (ℛ k (b j)).index,
          b.repr (antipode k ((ℛ k (b j)).right l) * x) u •
            (evR (ρComp f j) (b u) * antipode k ((ℛ k (b j)).left l)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hexpand j (antipode k ((ℛ k (b j)).right l) * x), Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => smul_mul_assoc _ _ _
    rw [h4]
    have h5 : ∀ u : ι,
        ∑ j : ι, ∑ l ∈ (ℛ k (b j)).index,
          b.repr (antipode k ((ℛ k (b j)).right l) * x) u •
            (evR (ρComp f j) (b u) * antipode k ((ℛ k (b j)).left l)) =
        ∑ j : ι, ρComp f j (b u) •
          (b.repr (antipode k (b j) * x) u • (1 : A)) := by
      intro u
      let Lu : A ⊗[k] A →ₗ[k] A :=
        TensorProduct.lift
          (LinearMap.mk₂ k (fun w v =>
            ∑ l ∈ (ℛ k v).index,
              b.repr (antipode k ((ℛ k v).right l) * x) u •
                (w * antipode k ((ℛ k v).left l)))
            (fun w₁ w₂ v => by simp [add_mul, smul_add, Finset.sum_add_distrib])
            (fun c w v => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun l _ => by rw [smul_mul_assoc, smul_comm])
            (fun w v₁ v₂ => by
              let m : A →ₗ[k] A →ₗ[k] A :=
                LinearMap.mk₂ k (fun p q => b.repr (antipode k q * x) u • (w * antipode k p))
                  (fun p₁ p₂ q => by simp [mul_add, smul_add])
                  (fun c p q => by simp only [map_smul, mul_smul_comm]; exact smul_comm _ _ _)
                  (fun p q₁ q₂ => by simp [add_mul, add_smul])
                  (fun c p q => by simp [smul_mul_assoc, smul_smul])
              change ∑ l ∈ (ℛ k (v₁ + v₂)).index, m ((ℛ k (v₁ + v₂)).left l) ((ℛ k (v₁ + v₂)).right l) =
                (∑ l ∈ (ℛ k v₁).index, m ((ℛ k v₁).left l) ((ℛ k v₁).right l)) +
                (∑ l ∈ (ℛ k v₂).index, m ((ℛ k v₂).left l) ((ℛ k v₂).right l))
              rw [repr_eval m, repr_eval m, repr_eval m, map_add, map_add])
            (fun c w v => by
              let m : A →ₗ[k] A →ₗ[k] A :=
                LinearMap.mk₂ k (fun p q => b.repr (antipode k q * x) u • (w * antipode k p))
                  (fun p₁ p₂ q => by simp [mul_add, smul_add])
                  (fun c p q => by simp only [map_smul, mul_smul_comm]; exact smul_comm _ _ _)
                  (fun p q₁ q₂ => by simp [add_mul, add_smul])
                  (fun c p q => by simp [smul_mul_assoc, smul_smul])
              change ∑ l ∈ (ℛ k (c • v)).index, m ((ℛ k (c • v)).left l) ((ℛ k (c • v)).right l) =
                c • ∑ l ∈ (ℛ k v).index, m ((ℛ k v).left l) ((ℛ k v).right l)
              rw [repr_eval m, repr_eval m, map_smul, map_smul]))
      have hLu := congrArg Lu (hcoassoc_ρ f (b u))
      simp only [map_sum, map_smul, Lu, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hLu
      rw [hLu]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← (ℛ k (b j)).eq, map_sum]
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
        { toFun := fun p =>
            LinearMap.mk₂ k (fun q r =>
              b.repr (antipode k r * x) u • (p * antipode k q))
              (fun q₁ q₂ r => by simp [mul_add, smul_add])
              (fun c q r => by simp only [map_smul, mul_smul_comm]; exact smul_comm _ _ _)
              (fun q r₁ r₂ => by simp [add_mul, add_smul])
              (fun c q r => by simp [smul_mul_assoc, smul_smul])
          map_add' := fun p₁ p₂ => by ext q r; simp [add_mul, smul_add]
          map_smul' := fun c p => by
            ext q r
            change b.repr (antipode k r * x) u • ((c • p) * antipode k q) =
              c • (b.repr (antipode k r * x) u • (p * antipode k q))
            rw [smul_mul_assoc, smul_comm] }
      change ∑ l ∈ (ℛ k (b j)).index, ∑ r ∈ (ℛ k ((ℛ k (b j)).right l)).index,
        g3 ((ℛ k (b j)).left l) ((ℛ k ((ℛ k (b j)).right l)).left r)
          ((ℛ k ((ℛ k (b j)).right l)).right r) = _
      rw [← coassoc_eval g3 (b j)]
      calc
        ∑ l ∈ (ℛ k (b j)).index, ∑ r ∈ (ℛ k ((ℛ k (b j)).left l)).index,
            b.repr (antipode k ((ℛ k (b j)).right l) * x) u •
              ((ℛ k ((ℛ k (b j)).left l)).left r *
                antipode k ((ℛ k ((ℛ k (b j)).left l)).right r))
          = ∑ l ∈ (ℛ k (b j)).index,
              b.repr (antipode k ((ℛ k (b j)).right l) * x) u •
                (counit (R := k) ((ℛ k (b j)).left l) • (1 : A)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.smul_sum, sum_mul_antipode_eq_smul]
        _ = ∑ l ∈ (ℛ k (b j)).index,
              counit (R := k) ((ℛ k (b j)).left l) •
                (b.repr (antipode k ((ℛ k (b j)).right l) * x) u • (1 : A)) := by
            refine Finset.sum_congr rfl fun l _ => smul_comm _ _ _
        _ = b.repr (antipode k (b j) * x) u • (1 : A) := by
            let t : A →ₗ[k] A :=
              { toFun := fun w => b.repr (antipode k w * x) u • (1 : A)
                map_add' := fun w₁ w₂ => by simp [add_mul, add_smul]
                map_smul' := fun c w => by simp [smul_mul_assoc, smul_smul] }
            exact sum_counit_left t (b j)
    simp_rw [h5]
    rw [Finset.sum_comm]
    have h6 : ∀ j : ι,
        ∑ u : ι, ρComp f j (b u) • (b.repr (antipode k (b j) * x) u • (1 : A)) =
          ρComp f j (antipode k (b j) * x) • (1 : A) := by
      intro j
      calc
        ∑ u : ι, ρComp f j (b u) • (b.repr (antipode k (b j) * x) u • (1 : A))
          = (∑ u : ι, b.repr (antipode k (b j) * x) u • ρComp f j (b u)) • (1 : A) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun u _ => by rw [smul_smul, smul_eq_mul, mul_comm]
        _ = ρComp f j (∑ u : ι, b.repr (antipode k (b j) * x) u • b u) • (1 : A) := by
            rw [map_sum]
            congr 1
            refine Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
        _ = ρComp f j (antipode k (b j) * x) • (1 : A) := by rw [b.sum_repr]
    simp_rw [h6]
    rw [← Finset.sum_smul]
    rfl
  -- Now construct `Φ` and `Ψ`
  let Φ : (rightIntDual k A) ⊗[k] A →ₗ[k] Module.Dual k A :=
    TensorProduct.lift
      (LinearMap.mk₂ k (fun lam a => dualRightAct lam.1 a)
        (fun l₁ l₂ a => by ext x; rfl)
        (fun c l a => by ext x; rfl)
        (fun l a₁ a₂ => by ext x; simp [dualRightAct, add_mul])
        (fun c l a => by ext x; simp [dualRightAct, smul_mul_assoc]))
  let Ψ : Module.Dual k A →ₗ[k] (rightIntDual k A) ⊗[k] A :=
    { toFun := fun f => ∑ j : ι, (⟨Pfun (ρComp f j), hP_mem _⟩ : rightIntDual k A) ⊗ₜ[k] b j
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← TensorProduct.add_tmul]
        congr 1
        apply Subtype.ext; ext x
        simp only [Submodule.coe_add, LinearMap.add_apply, Pfun, ρComp, evR,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [add_smul, Finset.sum_add_distrib, map_add, Finsupp.add_apply]
      map_smul' := fun c f => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [RingHom.id_apply, TensorProduct.smul_tmul']
        congr 1
        apply Subtype.ext; ext x
        simp only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, Pfun, ρComp, evR,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mul_smul, ← Finset.smul_sum, map_smul, Finsupp.smul_apply, smul_eq_mul] }
  -- Check `Φ ∘ Ψ = id`
  have hΦΨ : ∀ f : Module.Dual k A, Φ (Ψ f) = f := by
    intro f
    ext x
    have hΦΨ_eval : (Φ (Ψ f)) x = ∑ j : ι, Pfun (ρComp f j) (b j * x) := by
      simp only [Ψ, Φ, map_sum, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.sum_apply, dualRightAct]
    rw [hΦΨ_eval]
    simp only [Pfun, LinearMap.coe_mk, AddHom.coe_mk]
    -- `∑ j, ∑ t, ρComp (ρComp f j) t (S(b t) * b j * x)`
    -- Expand `S(b t) * b j * x` in basis `b`!
    have hexp : ∀ (j t : ι),
        ρComp (ρComp f j) t (antipode k (b t) * (b j * x)) =
        ∑ u : ι, b.repr (antipode k (b t) * (b j * x)) u * ρComp (ρComp f j) t (b u) := fun j t => by
      conv_lhs => rw [← b.sum_repr (antipode k (b t) * (b j * x))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
    simp_rw [hexp]
    have hswap :
        ∑ j : ι, ∑ t : ι, ∑ u : ι,
          b.repr (antipode k (b t) * (b j * x)) u * ρComp (ρComp f j) t (b u) =
        ∑ u : ι, ∑ j : ι, ∑ t : ι,
          ρComp (ρComp f j) t (b u) * b.repr (antipode k (b t) * (b j * x)) u := by
      calc
        ∑ j : ι, ∑ t : ι, ∑ u : ι,
            b.repr (antipode k (b t) * (b j * x)) u * ρComp (ρComp f j) t (b u)
          = ∑ j : ι, ∑ u : ι, ∑ t : ι,
              b.repr (antipode k (b t) * (b j * x)) u * ρComp (ρComp f j) t (b u) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ u : ι, ∑ j : ι, ∑ t : ι,
              ρComp (ρComp f j) t (b u) * b.repr (antipode k (b t) * (b j * x)) u := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [hswap]
    have hu : ∀ u : ι,
        ∑ j : ι, ∑ t : ι,
          ρComp (ρComp f j) t (b u) * b.repr (antipode k (b t) * (b j * x)) u =
        ∑ j : ι, ρComp f j (b u) * (counit (R := k) (b j) * b.repr x u) := by
      intro u
      let Mu : A ⊗[k] A →ₗ[k] k :=
        TensorProduct.lift
          (LinearMap.mk₂ k (fun p q => b.repr (antipode k p * (q * x)) u)
            (fun p₁ p₂ q => by simp [add_mul])
            (fun c p q => by simp [smul_mul_assoc])
            (fun p q₁ q₂ => by simp [add_mul, mul_add])
            (fun c p q => by simp [smul_mul_assoc, mul_smul_comm]))
      have hMu := congrArg Mu (hcoassoc_ρ f (b u))
      simp only [map_sum, map_smul, Mu, smul_eq_mul] at hMu
      have hLHS :
          ∑ j : ι, Mu (evR (ρComp f j) (b u) ⊗ₜ[k] b j) =
          ∑ j : ι, ∑ t : ι,
            ρComp (ρComp f j) t (b u) * b.repr (antipode k (b t) * (b j * x)) u := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [← hρ_sum (ρComp f j) (b u)]
        simp [Mu, TensorProduct.sum_tmul, TensorProduct.smul_tmul', map_sum, map_smul, smul_eq_mul]
      rw [← hLHS, hMu]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← (ℛ k (b j)).eq, map_sum]
      simp only [Mu, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      calc
        ∑ l ∈ (ℛ k (b j)).index,
            b.repr (antipode k ((ℛ k (b j)).left l) * ((ℛ k (b j)).right l * x)) u
          = b.repr ((∑ l ∈ (ℛ k (b j)).index,
              antipode k ((ℛ k (b j)).left l) * (ℛ k (b j)).right l) * x) u := by
            simp [Finset.sum_mul, mul_assoc, map_sum]
        _ = counit (R := k) (b j) * b.repr x u := by
            rw [sum_antipode_mul_eq_smul, smul_mul_assoc, one_mul, map_smul, Finsupp.smul_apply,
              smul_eq_mul]
    simp_rw [hu]
    rw [Finset.sum_comm]
    calc
      ∑ j : ι, ∑ u : ι, ρComp f j (b u) * (counit (R := k) (b j) * b.repr x u)
        = ∑ j : ι, counit (R := k) (b j) *
            (∑ u : ι, b.repr x u * ρComp f j (b u)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ j : ι, counit (R := k) (b j) * ρComp f j x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          conv_rhs => rw [← b.sum_repr x]
          rw [map_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
      _ = counit (R := k) (∑ j : ι, ρComp f j x • b j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      _ = counit (R := k) (evR f x) := by rw [hρ_sum f x]
      _ = f x := by
          dsimp only [evR]
          rw [map_sum]
          calc
            ∑ i ∈ (ℛ k x).index,
                counit (R := k) (f ((ℛ k x).left i) • antipode k ((ℛ k x).right i))
              = ∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).right i) • f ((ℛ k x).left i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_smul, counit_antipode, smul_eq_mul, smul_eq_mul, mul_comm]
            _ = f x := sum_counit_right f x
  -- Check `Ψ ∘ Φ = id`
  have hΨΦ : ∀ z : (rightIntDual k A) ⊗[k] A, Ψ (Φ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    | tmul lam a =>
      have hlam_ev : ∀ x : A, evR lam.1 x = lam.1 x • (1 : A) :=
        (mem_rightIntDual_iff_antipode lam.1).mp lam.2
      have hact_ev : ∀ (c x : A),
          evR (dualRightAct lam.1 c) x =
            ∑ i ∈ (ℛ k c).index, lam.1 ((ℛ k c).left i * x) • (ℛ k c).right i := by
        intro c x
        rw [hevR_act]
        refine Finset.sum_congr rfl fun i _ => by rw [hlam_ev, smul_mul_assoc, one_mul]
      -- Compute `Pfun (dualRightAct lam.1 c) = counit c • lam.1`
      have hP_lam : ∀ c : A, Pfun (dualRightAct lam.1 c) = counit (R := k) c • lam.1 := by
        intro c
        ext x
        simp only [Pfun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        have hcomp : ∀ j : ι, ρComp (dualRightAct lam.1 c) j =
            ∑ i ∈ (ℛ k c).index, b.repr ((ℛ k c).right i) j • dualRightAct lam.1 ((ℛ k c).left i) := by
          intro j; ext y
          change b.repr (evR (dualRightAct lam.1 c) y) j = _
          rw [hact_ev]
          rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Finsupp.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
          rfl
        simp_rw [hcomp]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dualRightAct,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_comm]
        calc
          ∑ i ∈ (ℛ k c).index, ∑ j : ι,
              b.repr ((ℛ k c).right i) j * lam.1 ((ℛ k c).left i * (antipode k (b j) * x))
            = ∑ i ∈ (ℛ k c).index,
                lam.1 ((ℛ k c).left i *
                  (antipode k (∑ j : ι, b.repr ((ℛ k c).right i) j • b j) * x)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_sum]
              refine Finset.sum_congr rfl fun j _ => by
                rw [map_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
          _ = ∑ i ∈ (ℛ k c).index,
                lam.1 (((ℛ k c).left i * antipode k ((ℛ k c).right i)) * x) := by
              refine Finset.sum_congr rfl fun i _ => by rw [b.sum_repr, mul_assoc]
          _ = lam.1 ((∑ i ∈ (ℛ k c).index,
                (ℛ k c).left i * antipode k ((ℛ k c).right i)) * x) := by
              rw [Finset.sum_mul, map_sum]
          _ = counit (R := k) c * lam.1 x := by
              rw [sum_mul_antipode_eq_smul, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
      have hΦ_tmul : Φ (lam ⊗ₜ[k] a) = dualRightAct lam.1 a := by
        simp only [Φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [hΦ_tmul]
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
      have hcomp_a : ∀ j : ι, ρComp (dualRightAct lam.1 a) j =
          ∑ i ∈ (ℛ k a).index, b.repr ((ℛ k a).right i) j • dualRightAct lam.1 ((ℛ k a).left i) := by
        intro j; ext y
        change b.repr (evR (dualRightAct lam.1 a) y) j = _
        rw [hact_ev]
        rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Finsupp.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
        rfl
      have hP_lin : ∀ (s : Finset (A × A)) (w : A × A → k) (g : A × A → Module.Dual k A),
          Pfun (∑ i ∈ s, w i • g i) = ∑ i ∈ s, w i • Pfun (g i) := by
        intro s w g; ext y
        simp only [Pfun, ρComp, evR, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        calc
          ∑ j : ι, b.repr (∑ l ∈ (ℛ k (antipode k (b j) * y)).index,
              (∑ i ∈ s, w i * g i ((ℛ k (antipode k (b j) * y)).left l)) •
                antipode k ((ℛ k (antipode k (b j) * y)).right l)) j
            = ∑ j : ι, ∑ i ∈ s, w i * b.repr (∑ l ∈ (ℛ k (antipode k (b j) * y)).index,
                g i ((ℛ k (antipode k (b j) * y)).left l) •
                  antipode k ((ℛ k (antipode k (b j) * y)).right l)) j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp_rw [Finset.sum_smul, mul_smul]
              rw [Finset.sum_comm, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.smul_sum, map_smul, Finsupp.smul_apply, smul_eq_mul]
          _ = ∑ i ∈ s, w i * ∑ j : ι, b.repr (∑ l ∈ (ℛ k (antipode k (b j) * y)).index,
                g i ((ℛ k (antipode k (b j) * y)).left l) •
                  antipode k ((ℛ k (antipode k (b j) * y)).right l)) j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hterm : ∀ j : ι,
          (⟨Pfun (ρComp (dualRightAct lam.1 a) j), hP_mem _⟩ : rightIntDual k A) =
          (∑ i ∈ (ℛ k a).index, b.repr ((ℛ k a).right i) j * counit (R := k) ((ℛ k a).left i)) • lam := by
        intro j
        apply Subtype.ext
        change Pfun (ρComp (dualRightAct lam.1 a) j) =
          (∑ i ∈ (ℛ k a).index, b.repr ((ℛ k a).right i) j * counit (R := k) ((ℛ k a).left i)) • lam.1
        rw [hcomp_a j, hP_lin (ℛ k a).index (fun i => b.repr ((ℛ k a).right i) j)
          (fun i => dualRightAct lam.1 ((ℛ k a).left i))]
        simp_rw [hP_lam]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => smul_smul _ _ _
      simp_rw [hterm]
      simp only [TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      calc
        ∑ i ∈ (ℛ k a).index, ∑ j : ι,
            (b.repr ((ℛ k a).right i) j * counit (R := k) ((ℛ k a).left i)) • b j
          = ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).left i) •
              (∑ j : ι, b.repr ((ℛ k a).right i) j • b j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_smul]
        _ = ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).left i) • (ℛ k a).right i := by
            refine Finset.sum_congr rfl fun i _ => by rw [b.sum_repr]
        _ = a := Coalgebra.sum_counit_smul (ℛ k a)
  exact ⟨LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext hΦΨ) (LinearMap.ext hΨΦ),
    fun lam a => by
      change Φ (lam ⊗ₜ[k] a) = dualRightAct lam.1 a
      simp only [Φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply]⟩

set_option maxHeartbeats 2400000 in
/-- Fundamental Theorem of Hopf Modules for `A*` (left version):
`leftIntDual k A ⊗[k] A ≃ₗ[k] Module.Dual k A` via `λ ⊗ a ↦ a ⇀ λ`. -/
lemma exists_leftHopfModuleEquiv :
    ∃ e : (leftIntDual k A) ⊗[k] A ≃ₗ[k] Module.Dual k A,
      ∀ (lam : leftIntDual k A) (a : A), e (lam ⊗ₜ[k] a) = dualLeftAct a lam.1 := by
  let b := Module.finBasis k A
  let ι := Fin (Module.finrank k A)
  let evL (f : Module.Dual k A) (x : A) : A :=
    ∑ i ∈ (ℛ k x).index, f ((ℛ k x).right i) • antipode k ((ℛ k x).left i)
  have hevL_lin : ∀ f : Module.Dual k A, IsLinearMap k (evL f) := fun f => by
    let h2 : A →ₗ[k] A →ₗ[k] A :=
      LinearMap.mk₂ k (fun u v => f v • antipode k u)
        (fun u₁ u₂ v => by simp [smul_add])
        (fun c u v => by simp [smul_smul, mul_comm])
        (fun u v₁ v₂ => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
    have heq : evL f = (TensorProduct.lift h2 ∘ₗ comul (R := k)) := by
      ext x; exact repr_eval h2 x
    rw [heq]; exact (TensorProduct.lift h2 ∘ₗ comul (R := k)).isLinear
  let ρComp (f : Module.Dual k A) (j : ι) : Module.Dual k A :=
    { toFun := fun x => b.repr (evL f x) j
      map_add' := fun x y => by rw [(hevL_lin f).map_add, map_add, Finsupp.add_apply]
      map_smul' := fun c x => by rw [(hevL_lin f).map_smul, map_smul, Finsupp.smul_apply, RingHom.id_apply] }
  have hρ_sum : ∀ (f : Module.Dual k A) (x : A),
      ∑ j : ι, ρComp f j x • b j = evL f x := fun f x => b.sum_repr (evL f x)
  let Pfun (f : Module.Dual k A) : Module.Dual k A :=
    { toFun := fun x => ∑ j : ι, ρComp f j (x * antipode k (b j))
      map_add' := fun x y => by simp only [add_mul, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [smul_mul_assoc, map_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  have hevL_act : ∀ (f : Module.Dual k A) (a x : A),
      evL (dualLeftAct a f) x =
        ∑ i ∈ (ℛ k a).index, (ℛ k a).left i * evL f (x * (ℛ k a).right i) := by
    intro f a x
    dsimp only [evL, dualLeftAct]
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w =>
            ∑ l ∈ (ℛ k x).index,
              f ((ℛ k x).right l * w) • ((u * antipode k v) * antipode k ((ℛ k x).left l)))
            (fun v₁ v₂ w => by simp [mul_add, add_mul, smul_add, Finset.sum_add_distrib])
            (fun c v w => by
              simp only [map_smul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
            (fun v w₁ w₂ => by simp [mul_add, add_smul, Finset.sum_add_distrib])
            (fun c v w => by simp [mul_smul_comm, smul_smul, Finset.smul_sum])
        map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, smul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext v w
          change ∑ l ∈ (ℛ k x).index,
              f ((ℛ k x).right l * w) • (((c • u) * antipode k v) * antipode k ((ℛ k x).left l)) =
            c • ∑ l ∈ (ℛ k x).index,
              f ((ℛ k x).right l * w) • ((u * antipode k v) * antipode k ((ℛ k x).left l))
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [smul_mul_assoc, smul_mul_assoc, smul_comm] }
    have hco := coassoc_eval g3 a
    have hR :
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).right i)).index,
          g3 ((ℛ k a).left i) ((ℛ k ((ℛ k a).right i)).left j) ((ℛ k ((ℛ k a).right i)).right j) =
        ∑ i ∈ (ℛ k a).index,
          (ℛ k a).left i *
            (∑ l ∈ (ℛ k (x * (ℛ k a).right i)).index,
              f ((ℛ k (x * (ℛ k a).right i)).right l) •
                antipode k ((ℛ k (x * (ℛ k a).right i)).left l)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let h2 : A →ₗ[k] A →ₗ[k] A :=
        LinearMap.mk₂ k (fun u v => f v • antipode k u)
          (fun u₁ u₂ v => by simp [smul_add])
          (fun c u v => by simp [smul_smul, mul_comm])
          (fun u v₁ v₂ => by simp [add_smul])
          (fun c u v => by simp [smul_smul])
      change _ = (ℛ k a).left i *
        (∑ l ∈ (ℛ k (x * (ℛ k a).right i)).index,
          h2 ((ℛ k (x * (ℛ k a).right i)).left l) ((ℛ k (x * (ℛ k a).right i)).right l))
      rw [comul_mul_eval h2 x ((ℛ k a).right i), Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [g3, h2, antipode_mul_antidistrib, mul_smul_comm, mul_assoc]
    have hL :
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
          g3 ((ℛ k ((ℛ k a).left i)).left j) ((ℛ k ((ℛ k a).left i)).right j) ((ℛ k a).right i) =
        ∑ l ∈ (ℛ k x).index, f ((ℛ k x).right l * a) • antipode k ((ℛ k x).left l) := by
      calc
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
            ∑ l ∈ (ℛ k x).index,
              f ((ℛ k x).right l * (ℛ k a).right i) •
                (((ℛ k ((ℛ k a).left i)).left j * antipode k ((ℛ k ((ℛ k a).left i)).right j)) *
                  antipode k ((ℛ k x).left l))
          = ∑ i ∈ (ℛ k a).index, ∑ l ∈ (ℛ k x).index,
              f ((ℛ k x).right l * (ℛ k a).right i) •
                ((∑ j ∈ (ℛ k ((ℛ k a).left i)).index,
                    (ℛ k ((ℛ k a).left i)).left j * antipode k ((ℛ k ((ℛ k a).left i)).right j)) *
                  antipode k ((ℛ k x).left l)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul, Finset.smul_sum]
        _ = ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).left i) •
              (∑ l ∈ (ℛ k x).index,
                f ((ℛ k x).right l * (ℛ k a).right i) • antipode k ((ℛ k x).left l)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [sum_mul_antipode_eq_smul, smul_mul_assoc, one_mul, smul_comm]
        _ = ∑ l ∈ (ℛ k x).index, f ((ℛ k x).right l * a) • antipode k ((ℛ k x).left l) := by
            let t : A →ₗ[k] A :=
              { toFun := fun w =>
                  ∑ l ∈ (ℛ k x).index, f ((ℛ k x).right l * w) • antipode k ((ℛ k x).left l)
                map_add' := fun w₁ w₂ => by simp [mul_add, add_smul, Finset.sum_add_distrib]
                map_smul' := fun c w => by simp [mul_smul_comm, smul_smul, Finset.smul_sum] }
            exact sum_counit_left t a
    change ∑ i ∈ (ℛ k x).index, f ((ℛ k x).right i * a) • antipode k ((ℛ k x).left i) = _
    rw [← hL, hco, hR]
  have hcoassoc_ρ : ∀ (f : Module.Dual k A) (x : A),
      ∑ j : ι, b j ⊗ₜ[k] evL (ρComp f j) x =
        ∑ j : ι, ρComp f j x • comul (R := k) (b j) := by
    intro f x
    have h1 : ∀ y : A,
        ∑ j : ι, b.repr y j • comul (R := k) (b j) = comul (R := k) y := fun y => by
      conv_rhs => rw [← b.sum_repr y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => (map_smul (comul (R := k)) _ _).symm
    change _ = ∑ j : ι, b.repr (evL f x) j • comul (R := k) (b j)
    rw [h1 (evL f x)]
    have hRHS : comul (R := k) (evL f x) =
        ∑ i ∈ (ℛ k x).index, ∑ l ∈ (ℛ k ((ℛ k x).left i)).index,
          f ((ℛ k x).right i) •
            (antipode k ((ℛ k ((ℛ k x).left i)).right l) ⊗ₜ[k]
              antipode k ((ℛ k ((ℛ k x).left i)).left l)) := by
      dsimp only [evL]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have hc := LinearMap.congr_fun (comul_antipode (k := k) (A := A)) ((ℛ k x).left i)
      simp only [LinearMap.comp_apply] at hc
      rw [hc, ← (ℛ k ((ℛ k x).left i)).eq]
      simp [map_sum, Finset.smul_sum]
    have hLHS :
        ∑ j : ι, b j ⊗ₜ[k] evL (ρComp f j) x =
        ∑ i ∈ (ℛ k x).index, ∑ l ∈ (ℛ k ((ℛ k x).right i)).index,
          f ((ℛ k ((ℛ k x).right i)).right l) •
            (antipode k ((ℛ k ((ℛ k x).right i)).left l) ⊗ₜ[k]
              antipode k ((ℛ k x).left i)) := by
      dsimp only [evL]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        ∑ j : ι, ρComp f j ((ℛ k x).right i) • (b j ⊗ₜ[k] antipode k ((ℛ k x).left i))
          = (∑ j : ι, ρComp f j ((ℛ k x).right i) • b j) ⊗ₜ[k] antipode k ((ℛ k x).left i) := by
            rw [TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun j _ => (TensorProduct.smul_tmul' _ _ _).symm
        _ = evL f ((ℛ k x).right i) ⊗ₜ[k] antipode k ((ℛ k x).left i) := by rw [hρ_sum]
        _ = ∑ l ∈ (ℛ k ((ℛ k x).right i)).index,
              f ((ℛ k ((ℛ k x).right i)).right l) •
                (antipode k ((ℛ k ((ℛ k x).right i)).left l) ⊗ₜ[k]
                  antipode k ((ℛ k x).left i)) := by
            dsimp only [evL]
            rw [TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun l _ => TensorProduct.smul_tmul' _ _ _
    rw [hLHS, hRHS]
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A ⊗[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w => f w • (antipode k v ⊗ₜ[k] antipode k u))
            (fun v₁ v₂ w => by simp [TensorProduct.add_tmul, smul_add])
            (fun c v w => by rw [map_smul, ← TensorProduct.smul_tmul', smul_comm])
            (fun v w₁ w₂ => by simp [add_smul])
            (fun c v w => by simp [smul_smul])
        map_add' := fun u₁ u₂ => by ext v w; simp [TensorProduct.tmul_add, smul_add]
        map_smul' := fun c u => by
          ext v w
          change f w • (antipode k v ⊗ₜ[k] antipode k (c • u)) =
            c • (f w • (antipode k v ⊗ₜ[k] antipode k u))
          rw [map_smul, TensorProduct.tmul_smul, smul_comm] }
    exact (coassoc_eval g3 x).symm
  have hP_mem : ∀ f : Module.Dual k A, Pfun f ∈ leftIntDual k A := by
    intro f
    rw [mem_leftIntDual_iff_antipode]
    intro x
    change evL (Pfun f) x = Pfun f x • (1 : A)
    have hevP : evL (Pfun f) x =
        ∑ j : ι, evL (dualLeftAct (antipode k (b j)) (ρComp f j)) x := by
      dsimp only [evL, Pfun, dualLeftAct, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
    rw [hevP]
    simp_rw [hevL_act]
    have h1 : ∀ j : ι,
        ∑ l ∈ (ℛ k (antipode k (b j))).index,
          (ℛ k (antipode k (b j))).left l *
            evL (ρComp f j) (x * (ℛ k (antipode k (b j))).right l) =
        ∑ l ∈ (ℛ k (b j)).index,
          antipode k ((ℛ k (b j)).right l) *
            evL (ρComp f j) (x * antipode k ((ℛ k (b j)).left l)) := by
      intro j
      let m : A →ₗ[k] A →ₗ[k] A :=
        LinearMap.mk₂ k (fun u v => u * evL (ρComp f j) (x * v))
          (fun u₁ u₂ v => by rw [add_mul])
          (fun c u v => by rw [smul_mul_assoc])
          (fun u v₁ v₂ => by rw [mul_add, (hevL_lin _).map_add, mul_add])
          (fun c u v => by rw [mul_smul_comm, (hevL_lin _).map_smul, mul_smul_comm])
      exact comul_antipode_eval m (b j)
    simp_rw [h1]
    have hexpand : ∀ (j : ι) (y : A),
        evL (ρComp f j) y = ∑ u : ι, b.repr y u • evL (ρComp f j) (b u) := fun j y => by
      let F : A →ₗ[k] A := (hevL_lin (ρComp f j)).mk' (evL (ρComp f j))
      change F y = ∑ u : ι, b.repr y u • F (b u)
      conv_lhs => rw [← b.sum_repr y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => map_smul F _ _
    have h4 :
        ∑ j : ι, ∑ l ∈ (ℛ k (b j)).index,
          antipode k ((ℛ k (b j)).right l) *
            evL (ρComp f j) (x * antipode k ((ℛ k (b j)).left l)) =
        ∑ u : ι, ∑ j : ι, ∑ l ∈ (ℛ k (b j)).index,
          b.repr (x * antipode k ((ℛ k (b j)).left l)) u •
            (antipode k ((ℛ k (b j)).right l) * evL (ρComp f j) (b u)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hexpand j (x * antipode k ((ℛ k (b j)).left l)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => mul_smul_comm _ _ _
    rw [h4]
    have h5 : ∀ u : ι,
        ∑ j : ι, ∑ l ∈ (ℛ k (b j)).index,
          b.repr (x * antipode k ((ℛ k (b j)).left l)) u •
            (antipode k ((ℛ k (b j)).right l) * evL (ρComp f j) (b u)) =
        ∑ j : ι, ρComp f j (b u) • (b.repr (x * antipode k (b j)) u • (1 : A)) := by
      intro u
      let Lu : A ⊗[k] A →ₗ[k] A :=
        TensorProduct.lift
          (LinearMap.mk₂ k (fun v w =>
            ∑ l ∈ (ℛ k v).index,
              b.repr (x * antipode k ((ℛ k v).left l)) u •
                (antipode k ((ℛ k v).right l) * w))
            (fun v₁ v₂ w => by
              let m : A →ₗ[k] A →ₗ[k] A :=
                LinearMap.mk₂ k (fun p q => b.repr (x * antipode k p) u • (antipode k q * w))
                  (fun p₁ p₂ q => by simp [mul_add, add_smul])
                  (fun c p q => by simp [mul_smul_comm, smul_smul])
                  (fun p q₁ q₂ => by simp [add_mul, smul_add])
                  (fun c p q => by simp only [map_smul, smul_mul_assoc]; exact smul_comm _ _ _)
              change ∑ l ∈ (ℛ k (v₁ + v₂)).index, m ((ℛ k (v₁ + v₂)).left l) ((ℛ k (v₁ + v₂)).right l) =
                (∑ l ∈ (ℛ k v₁).index, m ((ℛ k v₁).left l) ((ℛ k v₁).right l)) +
                (∑ l ∈ (ℛ k v₂).index, m ((ℛ k v₂).left l) ((ℛ k v₂).right l))
              rw [repr_eval m, repr_eval m, repr_eval m, map_add, map_add])
            (fun c v w => by
              let m : A →ₗ[k] A →ₗ[k] A :=
                LinearMap.mk₂ k (fun p q => b.repr (x * antipode k p) u • (antipode k q * w))
                  (fun p₁ p₂ q => by simp [mul_add, add_smul])
                  (fun c p q => by simp [mul_smul_comm, smul_smul])
                  (fun p q₁ q₂ => by simp [add_mul, smul_add])
                  (fun c p q => by simp only [map_smul, smul_mul_assoc]; exact smul_comm _ _ _)
              change ∑ l ∈ (ℛ k (c • v)).index, m ((ℛ k (c • v)).left l) ((ℛ k (c • v)).right l) =
                c • ∑ l ∈ (ℛ k v).index, m ((ℛ k v).left l) ((ℛ k v).right l)
              rw [repr_eval m, repr_eval m, map_smul, map_smul])
            (fun v w₁ w₂ => by simp [mul_add, smul_add, Finset.sum_add_distrib])
            (fun c v w => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun l _ => by rw [mul_smul_comm, smul_comm]))
      have hLu := congrArg Lu (hcoassoc_ρ f (b u))
      simp only [map_sum, map_smul, Lu, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hLu
      rw [hLu]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← (ℛ k (b j)).eq, map_sum]
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
        { toFun := fun p =>
            LinearMap.mk₂ k (fun q r =>
              b.repr (x * antipode k p) u • (antipode k q * r))
              (fun q₁ q₂ r => by simp [add_mul, smul_add])
              (fun c q r => by simp only [map_smul, smul_mul_assoc]; exact smul_comm _ _ _)
              (fun q r₁ r₂ => by simp [mul_add, smul_add])
              (fun c q r => by simp only [map_smul, mul_smul_comm]; exact smul_comm _ _ _)
          map_add' := fun p₁ p₂ => by ext q r; simp [mul_add, add_smul]
          map_smul' := fun c p => by ext q r; simp [mul_smul_comm, smul_smul] }
      change ∑ l ∈ (ℛ k (b j)).index, ∑ r ∈ (ℛ k ((ℛ k (b j)).left l)).index,
        g3 ((ℛ k ((ℛ k (b j)).left l)).left r) ((ℛ k ((ℛ k (b j)).left l)).right r)
          ((ℛ k (b j)).right l) = _
      rw [coassoc_eval g3 (b j)]
      calc
        ∑ l ∈ (ℛ k (b j)).index, ∑ r ∈ (ℛ k ((ℛ k (b j)).right l)).index,
            b.repr (x * antipode k ((ℛ k (b j)).left l)) u •
              (antipode k ((ℛ k ((ℛ k (b j)).right l)).left r) *
                (ℛ k ((ℛ k (b j)).right l)).right r)
          = ∑ l ∈ (ℛ k (b j)).index,
              b.repr (x * antipode k ((ℛ k (b j)).left l)) u •
                (counit (R := k) ((ℛ k (b j)).right l) • (1 : A)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.smul_sum, sum_antipode_mul_eq_smul]
        _ = ∑ l ∈ (ℛ k (b j)).index,
              counit (R := k) ((ℛ k (b j)).right l) •
                (b.repr (x * antipode k ((ℛ k (b j)).left l)) u • (1 : A)) := by
            refine Finset.sum_congr rfl fun l _ => smul_comm _ _ _
        _ = b.repr (x * antipode k (b j)) u • (1 : A) := by
            let t : A →ₗ[k] A :=
              { toFun := fun w => b.repr (x * antipode k w) u • (1 : A)
                map_add' := fun w₁ w₂ => by simp [mul_add, add_smul]
                map_smul' := fun c w => by simp [mul_smul_comm, smul_smul] }
            exact sum_counit_right t (b j)
    simp_rw [h5]
    rw [Finset.sum_comm]
    have h6 : ∀ j : ι,
        ∑ u : ι, ρComp f j (b u) • (b.repr (x * antipode k (b j)) u • (1 : A)) =
          ρComp f j (x * antipode k (b j)) • (1 : A) := by
      intro j
      calc
        ∑ u : ι, ρComp f j (b u) • (b.repr (x * antipode k (b j)) u • (1 : A))
          = (∑ u : ι, b.repr (x * antipode k (b j)) u • ρComp f j (b u)) • (1 : A) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun u _ => by rw [smul_smul, smul_eq_mul, mul_comm]
        _ = ρComp f j (∑ u : ι, b.repr (x * antipode k (b j)) u • b u) • (1 : A) := by
            rw [map_sum]
            congr 1
            refine Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
        _ = ρComp f j (x * antipode k (b j)) • (1 : A) := by rw [b.sum_repr]
    simp_rw [h6]
    rw [← Finset.sum_smul]
    rfl
  let Φ : (leftIntDual k A) ⊗[k] A →ₗ[k] Module.Dual k A :=
    TensorProduct.lift
      (LinearMap.mk₂ k (fun lam a => dualLeftAct a lam.1)
        (fun l₁ l₂ a => by ext x; rfl)
        (fun c l a => by ext x; rfl)
        (fun l a₁ a₂ => by ext x; simp [dualLeftAct, mul_add])
        (fun c l a => by ext x; simp [dualLeftAct, mul_smul_comm]))
  let Ψ : Module.Dual k A →ₗ[k] (leftIntDual k A) ⊗[k] A :=
    { toFun := fun f => ∑ j : ι, (⟨Pfun (ρComp f j), hP_mem _⟩ : leftIntDual k A) ⊗ₜ[k] b j
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← TensorProduct.add_tmul]
        congr 1; apply Subtype.ext; ext x
        simp only [Submodule.coe_add, LinearMap.add_apply, Pfun, ρComp, evL,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [add_smul, Finset.sum_add_distrib, map_add, Finsupp.add_apply]
      map_smul' := fun c f => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [RingHom.id_apply, TensorProduct.smul_tmul']
        congr 1; apply Subtype.ext; ext x
        simp only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, Pfun, ρComp, evL,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [mul_smul, ← Finset.smul_sum, map_smul, Finsupp.smul_apply, smul_eq_mul] }
  have hΦΨ : ∀ f : Module.Dual k A, Φ (Ψ f) = f := by
    intro f; ext x
    have hΦΨ_eval : (Φ (Ψ f)) x = ∑ j : ι, Pfun (ρComp f j) (x * b j) := by
      simp only [Ψ, Φ, map_sum, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.sum_apply, dualLeftAct]
    rw [hΦΨ_eval]
    simp only [Pfun, LinearMap.coe_mk, AddHom.coe_mk]
    have hexp : ∀ (j t : ι),
        ρComp (ρComp f j) t ((x * b j) * antipode k (b t)) =
        ∑ u : ι, b.repr ((x * b j) * antipode k (b t)) u * ρComp (ρComp f j) t (b u) := fun j t => by
      conv_lhs => rw [← b.sum_repr ((x * b j) * antipode k (b t))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
    simp_rw [hexp]
    have hswap :
        ∑ j : ι, ∑ t : ι, ∑ u : ι,
          b.repr ((x * b j) * antipode k (b t)) u * ρComp (ρComp f j) t (b u) =
        ∑ u : ι, ∑ j : ι, ∑ t : ι,
          ρComp (ρComp f j) t (b u) * b.repr ((x * b j) * antipode k (b t)) u := by
      calc
        ∑ j : ι, ∑ t : ι, ∑ u : ι,
            b.repr ((x * b j) * antipode k (b t)) u * ρComp (ρComp f j) t (b u)
          = ∑ j : ι, ∑ u : ι, ∑ t : ι,
              b.repr ((x * b j) * antipode k (b t)) u * ρComp (ρComp f j) t (b u) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ u : ι, ∑ j : ι, ∑ t : ι,
              ρComp (ρComp f j) t (b u) * b.repr ((x * b j) * antipode k (b t)) u := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [hswap]
    have hu : ∀ u : ι,
        ∑ j : ι, ∑ t : ι,
          ρComp (ρComp f j) t (b u) * b.repr ((x * b j) * antipode k (b t)) u =
        ∑ j : ι, ρComp f j (b u) * (counit (R := k) (b j) * b.repr x u) := by
      intro u
      let Mu : A ⊗[k] A →ₗ[k] k :=
        TensorProduct.lift
          (LinearMap.mk₂ k (fun q p => b.repr ((x * q) * antipode k p) u)
            (fun q₁ q₂ p => by simp [mul_add, add_mul])
            (fun c q p => by simp [mul_smul_comm, smul_mul_assoc])
            (fun q p₁ p₂ => by simp [mul_add])
            (fun c q p => by simp [mul_smul_comm]))
      have hMu := congrArg Mu (hcoassoc_ρ f (b u))
      simp only [map_sum, map_smul, Mu, smul_eq_mul] at hMu
      have hLHS :
          ∑ j : ι, Mu (b j ⊗ₜ[k] evL (ρComp f j) (b u)) =
          ∑ j : ι, ∑ t : ι,
            ρComp (ρComp f j) t (b u) * b.repr ((x * b j) * antipode k (b t)) u := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [← hρ_sum (ρComp f j) (b u)]
        simp [Mu, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul, smul_eq_mul]
      rw [← hLHS, hMu]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [← (ℛ k (b j)).eq, map_sum]
      simp only [Mu, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      calc
        ∑ l ∈ (ℛ k (b j)).index,
            b.repr ((x * (ℛ k (b j)).left l) * antipode k ((ℛ k (b j)).right l)) u
          = b.repr (x * (∑ l ∈ (ℛ k (b j)).index,
              (ℛ k (b j)).left l * antipode k ((ℛ k (b j)).right l))) u := by
            simp [Finset.mul_sum, mul_assoc, map_sum]
        _ = counit (R := k) (b j) * b.repr x u := by
            rw [sum_mul_antipode_eq_smul, mul_smul_comm, mul_one, map_smul, Finsupp.smul_apply,
              smul_eq_mul]
    simp_rw [hu]
    rw [Finset.sum_comm]
    calc
      ∑ j : ι, ∑ u : ι, ρComp f j (b u) * (counit (R := k) (b j) * b.repr x u)
        = ∑ j : ι, counit (R := k) (b j) * (∑ u : ι, b.repr x u * ρComp f j (b u)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ j : ι, counit (R := k) (b j) * ρComp f j x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          conv_rhs => rw [← b.sum_repr x]
          rw [map_sum]
          refine Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
      _ = counit (R := k) (∑ j : ι, ρComp f j x • b j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      _ = counit (R := k) (evL f x) := by rw [hρ_sum f x]
      _ = f x := by
          dsimp only [evL]
          rw [map_sum]
          calc
            ∑ i ∈ (ℛ k x).index,
                counit (R := k) (f ((ℛ k x).right i) • antipode k ((ℛ k x).left i))
              = ∑ i ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).left i) • f ((ℛ k x).right i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_smul, counit_antipode, smul_eq_mul, smul_eq_mul, mul_comm]
            _ = f x := sum_counit_left f x
  have hΨΦ : ∀ z : (leftIntDual k A) ⊗[k] A, Ψ (Φ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    | tmul lam a =>
      have hlam_ev : ∀ x : A, evL lam.1 x = lam.1 x • (1 : A) :=
        (mem_leftIntDual_iff_antipode lam.1).mp lam.2
      have hact_ev : ∀ (c x : A),
          evL (dualLeftAct c lam.1) x =
            ∑ i ∈ (ℛ k c).index, lam.1 (x * (ℛ k c).right i) • (ℛ k c).left i := by
        intro c x
        rw [hevL_act]
        refine Finset.sum_congr rfl fun i _ => by rw [hlam_ev, mul_smul_comm, mul_one]
      have hP_lam : ∀ c : A, Pfun (dualLeftAct c lam.1) = counit (R := k) c • lam.1 := by
        intro c; ext x
        simp only [Pfun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        have hcomp : ∀ j : ι, ρComp (dualLeftAct c lam.1) j =
            ∑ i ∈ (ℛ k c).index, b.repr ((ℛ k c).left i) j • dualLeftAct ((ℛ k c).right i) lam.1 := by
          intro j; ext y
          change b.repr (evL (dualLeftAct c lam.1) y) j = _
          rw [hact_ev]
          rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Finsupp.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
          rfl
        simp_rw [hcomp]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dualLeftAct,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_comm]
        calc
          ∑ i ∈ (ℛ k c).index, ∑ j : ι,
              b.repr ((ℛ k c).left i) j * lam.1 ((x * antipode k (b j)) * (ℛ k c).right i)
            = ∑ i ∈ (ℛ k c).index,
                lam.1 ((x * antipode k (∑ j : ι, b.repr ((ℛ k c).left i) j • b j)) *
                  (ℛ k c).right i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
              refine Finset.sum_congr rfl fun j _ => by
                rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
          _ = ∑ i ∈ (ℛ k c).index,
                lam.1 (x * (antipode k ((ℛ k c).left i) * (ℛ k c).right i)) := by
              refine Finset.sum_congr rfl fun i _ => by rw [b.sum_repr, mul_assoc]
          _ = lam.1 (x * (∑ i ∈ (ℛ k c).index,
                antipode k ((ℛ k c).left i) * (ℛ k c).right i)) := by
              rw [Finset.mul_sum, map_sum]
          _ = counit (R := k) c * lam.1 x := by
              rw [sum_antipode_mul_eq_smul, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
      have hΦ_tmul : Φ (lam ⊗ₜ[k] a) = dualLeftAct a lam.1 := by
        simp only [Φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [hΦ_tmul]
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
      have hcomp_a : ∀ j : ι, ρComp (dualLeftAct a lam.1) j =
          ∑ i ∈ (ℛ k a).index, b.repr ((ℛ k a).left i) j • dualLeftAct ((ℛ k a).right i) lam.1 := by
        intro j; ext y
        change b.repr (evL (dualLeftAct a lam.1) y) j = _
        rw [hact_ev]
        rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Finsupp.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
        rfl
      have hP_lin : ∀ (s : Finset (A × A)) (w : A × A → k) (g : A × A → Module.Dual k A),
          Pfun (∑ i ∈ s, w i • g i) = ∑ i ∈ s, w i • Pfun (g i) := by
        intro s w g; ext y
        simp only [Pfun, ρComp, evL, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        calc
          ∑ j : ι, b.repr (∑ l ∈ (ℛ k (y * antipode k (b j))).index,
              (∑ i ∈ s, w i * g i ((ℛ k (y * antipode k (b j))).right l)) •
                antipode k ((ℛ k (y * antipode k (b j))).left l)) j
            = ∑ j : ι, ∑ i ∈ s, w i * b.repr (∑ l ∈ (ℛ k (y * antipode k (b j))).index,
                g i ((ℛ k (y * antipode k (b j))).right l) •
                  antipode k ((ℛ k (y * antipode k (b j))).left l)) j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp_rw [Finset.sum_smul, mul_smul]
              rw [Finset.sum_comm, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.smul_sum, map_smul, Finsupp.smul_apply, smul_eq_mul]
          _ = ∑ i ∈ s, w i * ∑ j : ι, b.repr (∑ l ∈ (ℛ k (y * antipode k (b j))).index,
                g i ((ℛ k (y * antipode k (b j))).right l) •
                  antipode k ((ℛ k (y * antipode k (b j))).left l)) j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hterm : ∀ j : ι,
          (⟨Pfun (ρComp (dualLeftAct a lam.1) j), hP_mem _⟩ : leftIntDual k A) =
          (∑ i ∈ (ℛ k a).index, b.repr ((ℛ k a).left i) j * counit (R := k) ((ℛ k a).right i)) • lam := by
        intro j
        apply Subtype.ext
        change Pfun (ρComp (dualLeftAct a lam.1) j) =
          (∑ i ∈ (ℛ k a).index, b.repr ((ℛ k a).left i) j * counit (R := k) ((ℛ k a).right i)) • lam.1
        rw [hcomp_a j, hP_lin (ℛ k a).index (fun i => b.repr ((ℛ k a).left i) j)
          (fun i => dualLeftAct ((ℛ k a).right i) lam.1)]
        simp_rw [hP_lam]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => smul_smul _ _ _
      simp_rw [hterm]
      simp only [TensorProduct.smul_tmul]
      rw [← TensorProduct.tmul_sum]
      congr 1
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      calc
        ∑ i ∈ (ℛ k a).index, ∑ j : ι,
            (b.repr ((ℛ k a).left i) j * counit (R := k) ((ℛ k a).right i)) • b j
          = ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).right i) •
              (∑ j : ι, b.repr ((ℛ k a).left i) j • b j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_smul]
        _ = ∑ i ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).right i) • (ℛ k a).left i := by
            refine Finset.sum_congr rfl fun i _ => by rw [b.sum_repr]
        _ = a := sum_smul_counit (ℛ k a)
  exact ⟨LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext hΦΨ) (LinearMap.ext hΨΦ),
    fun lam a => by
      change Φ (lam ⊗ₜ[k] a) = dualLeftAct a lam.1
      simp only [Φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply]⟩

/-- Summary of integral data for a nontrivial finite-dimensional Hopf algebra. -/
structure HopfIntegralData (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] where
  lam : Module.Dual k A
  lam_right : ∀ x : A, ∑ i ∈ (ℛ k x).index, lam ((ℛ k x).left i) • (ℛ k x).right i = lam x • (1 : A)
  lam_nondeg_left : ∀ a : A, (∀ x : A, lam (a * x) = 0) → a = 0
  lam_nondeg_right : ∀ a : A, (∀ x : A, lam (x * a) = 0) → a = 0
  g : A
  lam_g : ∀ x : A, ∑ i ∈ (ℛ k x).index, lam ((ℛ k x).right i) • (ℛ k x).left i = lam x • g
  g_counit : counit (R := k) g = 1
  g_comul : comul (R := k) g = g ⊗ₜ[k] g
  Lam : A
  Lam_left : ∀ a : A, a * Lam = counit (R := k) a • Lam
  lam_Lam : lam Lam = 1
  alpha : A →ₐ[k] k
  Lam_right : ∀ a : A, Lam * a = alpha a • Lam

lemma finrank_rightIntDual [Nontrivial A] :
    Module.finrank k (rightIntDual k A) = 1 := by
  have : Module.Free k ↥(rightIntDual k A) := Module.Free.of_divisionRing k ↥(rightIntDual k A)
  obtain ⟨eR, _⟩ := exists_rightHopfModuleEquiv (k := k) (A := A)
  have h1 : Module.finrank k ((rightIntDual k A) ⊗[k] A) = Module.finrank k (Module.Dual k A) :=
    eR.finrank_eq
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq] at h1
  have hpos : 0 < Module.finrank k A := Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (by simpa using h1)

lemma finrank_leftIntDual [Nontrivial A] :
    Module.finrank k (leftIntDual k A) = 1 := by
  have : Module.Free k ↥(leftIntDual k A) := Module.Free.of_divisionRing k ↥(leftIntDual k A)
  obtain ⟨eL, _⟩ := exists_leftHopfModuleEquiv (k := k) (A := A)
  have h1 : Module.finrank k ((leftIntDual k A) ⊗[k] A) = Module.finrank k (Module.Dual k A) :=
    eL.finrank_eq
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq] at h1
  have hpos : 0 < Module.finrank k A := Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (by simpa using h1)

set_option maxHeartbeats 800000 in
noncomputable def buildIntegralData [Nontrivial A] : HopfIntegralData k A := by
  have hr1 : Module.finrank k (rightIntDual k A) = 1 := finrank_rightIntDual
  have hl1 : Module.finrank k (leftIntDual k A) = 1 := finrank_leftIntDual
  haveI : FiniteDimensional k (rightIntDual k A) :=
    FiniteDimensional.of_injective (rightIntDual k A).subtype Subtype.val_injective
  haveI : FiniteDimensional k (leftIntDual k A) :=
    FiniteDimensional.of_injective (leftIntDual k A).subtype Subtype.val_injective
  haveI : Module.Free k ↥(rightIntDual k A) := Module.Free.of_divisionRing k ↥(rightIntDual k A)
  haveI : Module.Free k ↥(leftIntDual k A) := Module.Free.of_divisionRing k ↥(leftIntDual k A)
  let bR := Module.finBasisOfFinrankEq k (rightIntDual k A) hr1
  let lam0 : rightIntDual k A := bR 0
  let bL := Module.finBasisOfFinrankEq k (leftIntDual k A) hl1
  let lamL : leftIntDual k A := bL 0
  -- Every `f ∈ rightIntDual k A` is a scalar multiple of `lam0`
  have hspanR : ∀ f : rightIntDual k A, ∃ c : k, f = c • lam0 := fun f =>
    ⟨bR.repr f 0, by
      conv_lhs => rw [← bR.sum_repr f]
      simp [Fin.sum_univ_one, lam0]⟩
  -- `a ↦ dualRightAct lam0.1 a` is an isomorphism `A ≃ₗ[k] A*`
  let φR : A →ₗ[k] Module.Dual k A :=
    { toFun := fun a => dualRightAct lam0.1 a
      map_add' := fun a b => by ext x; simp [dualRightAct, add_mul]
      map_smul' := fun c a => by ext x; simp [dualRightAct] }
  have hφR_bij : Function.Bijective φR := by
    have hinj : Function.Injective φR := by
      intro a b hab
      obtain ⟨eR, heR⟩ := exists_rightHopfModuleEquiv (k := k) (A := A)
      have h0 : eR (lam0 ⊗ₜ[k] (a - b)) = 0 := by
        rw [heR]
        change φR (a - b) = 0
        rw [map_sub, hab, sub_self]
      have ht : lam0 ⊗ₜ[k] (a - b) = 0 := eR.injective (by simpa using h0)
      let u : Module.Dual k (rightIntDual k A) := bR.coord 0
      have hu : u lam0 = 1 := by simp [u, lam0]
      have hev := congrArg ((TensorProduct.lid k A).toLinearMap ∘ₗ u.rTensor A) ht
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hu, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, one_smul, map_zero] at hev
      exact sub_eq_zero.mp hev
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm)).mp hinj |> fun hsurj => ⟨hinj, hsurj⟩
  -- Similarly `a ↦ dualLeftAct a lamL.1` is an isomorphism `A ≃ₗ[k] A*`
  let φL : A →ₗ[k] Module.Dual k A :=
    { toFun := fun a => dualLeftAct a lamL.1
      map_add' := fun a b => by ext x; simp [dualLeftAct, mul_add]
      map_smul' := fun c a => by ext x; simp [dualLeftAct] }
  have hφL_bij : Function.Bijective φL := by
    have hinj : Function.Injective φL := by
      intro a b hab
      obtain ⟨eL, heL⟩ := exists_leftHopfModuleEquiv (k := k) (A := A)
      have h0 : eL (lamL ⊗ₜ[k] (a - b)) = 0 := by
        rw [heL]
        change φL (a - b) = 0
        rw [map_sub, hab, sub_self]
      have ht : lamL ⊗ₜ[k] (a - b) = 0 := eL.injective (by simpa using h0)
      let u : Module.Dual k (leftIntDual k A) := bL.coord 0
      have hu : u lamL = 1 := by simp [u, lamL]
      have hev := congrArg ((TensorProduct.lid k A).toLinearMap ∘ₗ u.rTensor A) ht
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hu, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, one_smul, map_zero] at hev
      exact sub_eq_zero.mp hev
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm)).mp hinj |> fun hsurj => ⟨hinj, hsurj⟩
  -- Construct nonzero left integral `Lam ∈ A` via `φL⁻¹(counit)`
  let Lam : A := Classical.choose (hφL_bij.2 (counit (R := k) (A := A)))
  have hLam_eq : φL Lam = counit (R := k) (A := A) :=
    Classical.choose_spec (hφL_bij.2 (counit (R := k) (A := A)))
  have hLam_left : ∀ a : A, a * Lam = counit (R := k) a • Lam := by
    intro a
    apply hφL_bij.1
    ext x
    change lamL.1 (x * (a * Lam)) = lamL.1 (x * (counit (R := k) a • Lam))
    rw [← mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    have h1 := LinearMap.congr_fun hLam_eq (x * a)
    have h2 := LinearMap.congr_fun hLam_eq x
    change lamL.1 ((x * a) * Lam) = counit (R := k) (x * a) at h1
    change lamL.1 (x * Lam) = counit (R := k) x at h2
    rw [h1, h2, Bialgebra.counit_mul, mul_comm]
  have hLam_ne : Lam ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun hLam_eq (1 : A)
    change lamL.1 (1 * Lam) = counit (R := k) (1 : A) at h1
    rw [h0, mul_zero, map_zero, Bialgebra.counit_one] at h1
    exact zero_ne_one h1
  -- Any left integral in `A` is a scalar multiple of `Lam`
  have hLam_unique : ∀ t : A, (∀ a : A, a * t = counit (R := k) a • t) →
      t = lamL.1 t • Lam := by
    intro t ht
    apply hφL_bij.1
    ext x
    change lamL.1 (x * t) = lamL.1 (x * (lamL.1 t • Lam))
    rw [ht x, map_smul, mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul]
    have h2 := LinearMap.congr_fun hLam_eq x
    change lamL.1 (x * Lam) = counit (R := k) x at h2
    rw [h2, mul_comm]
  -- Define `alpha : A →ₐ[k] k` by `Lam * a = alpha a • Lam`
  have hLam_right_raw : ∀ a : A, Lam * a = lamL.1 (Lam * a) • Lam := by
    intro a
    apply hLam_unique
    intro b
    rw [← mul_assoc, hLam_left b, smul_mul_assoc]
  let alpha : A →ₐ[k] k :=
    AlgHom.ofLinearMap
      { toFun := fun a => lamL.1 (Lam * a)
        map_add' := fun a b => by simp [mul_add]
        map_smul' := fun c a => by simp }
      (by
        change lamL.1 (Lam * 1) = 1
        rw [mul_one]
        have h1 := hLam_right_raw 1
        rw [mul_one] at h1
        have : (lamL.1 Lam - 1) • Lam = 0 := by
          rw [sub_smul, one_smul]; exact sub_eq_zero.mpr h1.symm
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hLam_ne))
      (fun a b => by
        have h1 := hLam_right_raw (a * b)
        have h2 : Lam * (a * b) = (lamL.1 (Lam * a) * lamL.1 (Lam * b)) • Lam := by
          calc
            Lam * (a * b) = (Lam * a) * b := (mul_assoc _ _ _).symm
            _ = (lamL.1 (Lam * a) • Lam) * b := congrArg (· * b) (hLam_right_raw a)
            _ = lamL.1 (Lam * a) • (Lam * b) := smul_mul_assoc _ _ _
            _ = lamL.1 (Lam * a) • (lamL.1 (Lam * b) • Lam) := congrArg (lamL.1 (Lam * a) • ·) (hLam_right_raw b)
            _ = (lamL.1 (Lam * a) * lamL.1 (Lam * b)) • Lam := smul_smul _ _ _
        have : (lamL.1 (Lam * (a * b)) - lamL.1 (Lam * a) * lamL.1 (Lam * b)) • Lam = 0 := by
          rw [sub_smul, ← h1, ← h2, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hLam_ne))
  -- Show `lam0.1 Lam ≠ 0`
  have hlam0_Lam : lam0.1 Lam ≠ 0 := by
    intro h0
    have hall : ∀ f : Module.Dual k A, f Lam = 0 := by
      intro f
      obtain ⟨a, rfl⟩ := hφR_bij.2 f
      change lam0.1 (a * Lam) = 0
      rw [hLam_left a, map_smul, h0, smul_zero]
    have hLam0 : Lam = 0 := by
      let b := Module.finBasis k A
      rw [← b.sum_repr Lam]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : b.coord i Lam = 0 := hall (b.coord i)
      rw [show b.repr Lam i = 0 from this, zero_smul]
    exact hLam_ne hLam0
  -- Rescale `lam := (lam0.1 Lam)⁻¹ • lam0.1`
  let lam : Module.Dual k A := (lam0.1 Lam)⁻¹ • lam0.1
  have hlam_mem : lam ∈ rightIntDual k A := Submodule.smul_mem _ _ lam0.2
  have hlam_Lam : lam Lam = 1 := by
    simp [lam, inv_mul_cancel₀ hlam0_Lam]
  have hlam_nondeg_left : ∀ a : A, (∀ x : A, lam (a * x) = 0) → a = 0 := by
    intro a ha
    apply hφR_bij.1
    ext x
    change lam0.1 (a * x) = lam0.1 (0 * x)
    rw [zero_mul, map_zero]
    have h1 := ha x
    simp only [lam, LinearMap.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hlam0_Lam)
  -- Construct `g ∈ A` such that `∑ lam(x_(2)) • x_(1) = lam(x) • g`
  -- For any `f ∈ A*`, `f * lam ∈ rightIntDual k A`, so `f * lam = γ(f) • lam`
  have hconv_mem : ∀ f : Module.Dual k A,
      (LinearMap.mk₂ k (fun x y => f x * lam y)
          (fun x₁ x₂ y => by simp [add_mul]) (fun c x y => by simp [mul_assoc])
          (fun x y₁ y₂ => by simp [mul_add]) (fun c x y => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]) |>
        fun m => TensorProduct.lift m ∘ₗ comul (R := k)) ∈ rightIntDual k A := by
    intro f x
    let conv_f : Module.Dual k A :=
      TensorProduct.lift
        (LinearMap.mk₂ k (fun u v => f u * lam v)
          (fun u₁ u₂ v => by simp [add_mul]) (fun c u v => by simp [mul_assoc])
          (fun u v₁ v₂ => by simp [mul_add]) (fun c u v => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])) ∘ₗ
        comul (R := k)
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w => (f u * lam v) • w)
            (fun v₁ v₂ w => by simp [mul_add, add_smul])
            (fun c v w => by rw [map_smul, smul_eq_mul, smul_smul, mul_left_comm])
            (fun v w₁ w₂ => by simp [smul_add])
            (fun c v w => by rw [smul_smul, smul_smul, mul_comm])
        map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, add_smul]
        map_smul' := fun c u => by
          ext v w
          change (f (c • u) * lam v) • w = c • ((f u * lam v) • w)
          rw [map_smul, smul_eq_mul, mul_assoc, ← smul_smul] }
    have hL :
        ∑ i ∈ (ℛ k x).index, conv_f ((ℛ k x).left i) • (ℛ k x).right i =
        ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
          g3 ((ℛ k ((ℛ k x).left i)).left j) ((ℛ k ((ℛ k x).left i)).right j) ((ℛ k x).right i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : conv_f ((ℛ k x).left i) =
          ∑ j ∈ (ℛ k ((ℛ k x).left i)).index,
            f ((ℛ k ((ℛ k x).left i)).left j) * lam ((ℛ k ((ℛ k x).left i)).right j) := by
        dsimp only [conv_f, LinearMap.comp_apply]
        rw [← repr_eval]
        rfl
      rw [hc, Finset.sum_smul]
      rfl
    rw [hL, coassoc_eval g3 x]
    calc
      ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
          (f ((ℛ k x).left i) * lam ((ℛ k ((ℛ k x).right i)).left j)) •
            (ℛ k ((ℛ k x).right i)).right j
        = ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) •
            (∑ j ∈ (ℛ k ((ℛ k x).right i)).index,
              lam ((ℛ k ((ℛ k x).right i)).left j) • (ℛ k ((ℛ k x).right i)).right j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => mul_smul _ _ _
      _ = ∑ i ∈ (ℛ k x).index, f ((ℛ k x).left i) • (lam ((ℛ k x).right i) • (1 : A)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hlam_mem]
      _ = conv_f x • (1 : A) := by
          simp_rw [smul_smul]
          rw [← Finset.sum_smul]
          congr 1
          dsimp only [conv_f, LinearMap.comp_apply]
          rw [← repr_eval]
          rfl
  -- Define `g := ∑ j, (coeff of b.coord j * lam) • b j` using `b = finBasis k A`!
  -- Actually `∑ i, lam(x_(2)) • x_(1)` at `x = Lam` IS `g` (since `lam Lam = 1`)!!
  let g : A := ∑ i ∈ (ℛ k Lam).index, lam ((ℛ k Lam).right i) • (ℛ k Lam).left i
  have hlam_g : ∀ x : A,
      ∑ i ∈ (ℛ k x).index, lam ((ℛ k x).right i) • (ℛ k x).left i = lam x • g := by
    intro x
    let b := Module.finBasis k A
    rw [← b.sum_repr (∑ i ∈ (ℛ k x).index, lam ((ℛ k x).right i) • (ℛ k x).left i),
      ← b.sum_repr (lam x • g)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    -- Check `b.coord j` on both sides using `hconv_mem (b.coord j)`!
    let fj : Module.Dual k A := b.coord j
    let conv_fj : rightIntDual k A := ⟨_, hconv_mem fj⟩
    obtain ⟨c, hc⟩ := hspanR conv_fj
    have hcoeff : ∀ y : A,
        ∑ i ∈ (ℛ k y).index, fj ((ℛ k y).left i) * lam ((ℛ k y).right i) =
          (c * lam0.1 Lam) * lam y := by
      intro y
      have h1 : conv_fj.1 y = c * lam0.1 y := by
        have := congrArg (fun (z : rightIntDual k A) => z.1 y) hc
        simpa [smul_eq_mul] using this
      have h2 : conv_fj.1 y = ∑ i ∈ (ℛ k y).index, fj ((ℛ k y).left i) * lam ((ℛ k y).right i) := by
        dsimp only [conv_fj, LinearMap.comp_apply]
        rw [← repr_eval]
        rfl
      rw [← h2, h1]
      change c * lam0.1 y = (c * lam0.1 Lam) * ((lam0.1 Lam)⁻¹ * lam0.1 y)
      rw [mul_assoc c, ← mul_assoc (lam0.1 Lam), mul_inv_cancel₀ hlam0_Lam, one_mul]
    have hLam_c := hcoeff Lam
    rw [hlam_Lam, mul_one] at hLam_c
    have hx_c := hcoeff x
    rw [← hLam_c] at hx_c
    have hL : b.repr (∑ i ∈ (ℛ k x).index, lam ((ℛ k x).right i) • (ℛ k x).left i) j =
        ∑ i ∈ (ℛ k x).index, fj ((ℛ k x).left i) * lam ((ℛ k x).right i) := by
      rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]; rfl
    have hR : b.repr (lam x • g) j =
        (∑ i ∈ (ℛ k Lam).index, fj ((ℛ k Lam).left i) * lam ((ℛ k Lam).right i)) * lam x := by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      dsimp only [g]
      rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]; rfl
    rw [hL, hR, hx_c]
  have hg_counit : counit (R := k) g = 1 := by
    have hL : ∑ i ∈ (ℛ k Lam).index, counit (R := k) (lam ((ℛ k Lam).right i) • (ℛ k Lam).left i) =
        lam Lam := by
      calc
        ∑ i ∈ (ℛ k Lam).index, counit (R := k) (lam ((ℛ k Lam).right i) • (ℛ k Lam).left i)
          = ∑ i ∈ (ℛ k Lam).index, counit (R := k) ((ℛ k Lam).left i) • lam ((ℛ k Lam).right i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
        _ = lam Lam := sum_counit_left lam Lam
    calc
      counit (R := k) g
        = ∑ i ∈ (ℛ k Lam).index, counit (R := k) (lam ((ℛ k Lam).right i) • (ℛ k Lam).left i) := by
          dsimp only [g]; rw [map_sum]
      _ = lam Lam := hL
      _ = 1 := hlam_Lam
  have hg_comul : comul (R := k) g = g ⊗ₜ[k] g := by
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A ⊗[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w => lam w • (u ⊗ₜ[k] v))
            (fun v₁ v₂ w => by simp [TensorProduct.tmul_add, smul_add])
            (fun c v w => by simp only [TensorProduct.tmul_smul]; exact smul_comm _ _ _)
            (fun v w₁ w₂ => by simp [add_smul])
            (fun c v w => by simp [smul_smul])
        map_add' := fun u₁ u₂ => by ext v w; simp [TensorProduct.add_tmul, smul_add]
        map_smul' := fun c u => by
          ext v w
          change lam w • ((c • u) ⊗ₜ[k] v) = c • (lam w • (u ⊗ₜ[k] v))
          rw [← TensorProduct.smul_tmul', smul_comm] }
    have hL :
        ∑ i ∈ (ℛ k Lam).index, comul (R := k) (lam ((ℛ k Lam).right i) • (ℛ k Lam).left i) =
        ∑ i ∈ (ℛ k Lam).index, ∑ j ∈ (ℛ k ((ℛ k Lam).left i)).index,
          g3 ((ℛ k ((ℛ k Lam).left i)).left j) ((ℛ k ((ℛ k Lam).left i)).right j)
            ((ℛ k Lam).right i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← (ℛ k ((ℛ k Lam).left i)).eq, Finset.smul_sum]
      rfl
    have hR :
        ∑ i ∈ (ℛ k Lam).index, ∑ j ∈ (ℛ k ((ℛ k Lam).right i)).index,
          lam ((ℛ k ((ℛ k Lam).right i)).right j) •
            ((ℛ k Lam).left i ⊗ₜ[k] (ℛ k ((ℛ k Lam).right i)).left j) = g ⊗ₜ[k] g := by
      calc
        ∑ i ∈ (ℛ k Lam).index, ∑ j ∈ (ℛ k ((ℛ k Lam).right i)).index,
            lam ((ℛ k ((ℛ k Lam).right i)).right j) •
              ((ℛ k Lam).left i ⊗ₜ[k] (ℛ k ((ℛ k Lam).right i)).left j)
          = ∑ i ∈ (ℛ k Lam).index,
              (ℛ k Lam).left i ⊗ₜ[k]
                (∑ j ∈ (ℛ k ((ℛ k Lam).right i)).index,
                  lam ((ℛ k ((ℛ k Lam).right i)).right j) •
                    (ℛ k ((ℛ k Lam).right i)).left j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun j _ => (TensorProduct.tmul_smul _ _ _).symm
        _ = ∑ i ∈ (ℛ k Lam).index, (ℛ k Lam).left i ⊗ₜ[k] (lam ((ℛ k Lam).right i) • g) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hlam_g]
        _ = (∑ i ∈ (ℛ k Lam).index, lam ((ℛ k Lam).right i) • (ℛ k Lam).left i) ⊗ₜ[k] g := by
            rw [TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun i _ => by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = g ⊗ₜ[k] g := by rw [hlam_g Lam, hlam_Lam, one_smul]
    calc
      comul (R := k) g
        = ∑ i ∈ (ℛ k Lam).index, comul (R := k) (lam ((ℛ k Lam).right i) • (ℛ k Lam).left i) := by
          dsimp only [g]; rw [map_sum]
      _ = ∑ i ∈ (ℛ k Lam).index, ∑ j ∈ (ℛ k ((ℛ k Lam).left i)).index,
            g3 ((ℛ k ((ℛ k Lam).left i)).left j) ((ℛ k ((ℛ k Lam).left i)).right j)
              ((ℛ k Lam).right i) := hL
      _ = ∑ i ∈ (ℛ k Lam).index, ∑ j ∈ (ℛ k ((ℛ k Lam).right i)).index,
            g3 ((ℛ k Lam).left i) ((ℛ k ((ℛ k Lam).right i)).left j)
              ((ℛ k ((ℛ k Lam).right i)).right j) := coassoc_eval g3 Lam
      _ = g ⊗ₜ[k] g := hR
  -- Finally, `lam_nondeg_right`: follows from `a ↦ (x ↦ lam (x * a))` being injective?
  -- Wait: we will prove `lam (x * a) = lam (mu(a) * x)` AFTER building `HopfIntegralData`!
  -- Actually we can prove `lam_nondeg_right` right here using `S` injective?
  -- Wait: we don't even need `lam_nondeg_right` inside `HopfIntegralData`! Let's prove it right after `lam(x) = lam(S(x) * g)`!
  -- Wait: `lam_nondeg_left` ALREADY implies `lam(x * a) = 0 ∀ x → a = 0` once we prove `lam(a * y) = lam(mu(y) * a)`!
  -- Let's prove `lam_nondeg_right` directly here using Formula A + B? No, let's just omit `lam_nondeg_right` from the structure and prove it as a lemma!
  exact
    { lam := lam
      lam_right := hlam_mem
      lam_nondeg_left := hlam_nondeg_left
      lam_nondeg_right := fun a ha => by
        -- Prove `a = 0` directly via Formula A: `a = ∑ lam(S(a) * Lam_(1)) • Lam_(2)`?
        -- Wait: we only need `∀ x, lam(x * a) = 0 → a = 0`.
        -- By Formula B: `S(x) * g = ∑ Lam_(1) * lam(x * Lam_(2))`.
        -- No, even simpler: `lam (x * a) = 0` for all `x` means `a ∈ ker (x ↦ (y ↦ lam(y * x)))`.
        -- We know `A` is finite-dimensional, and the pairing `B(x, y) = lam(x * y)` has left radical `0` (`hlam_nondeg_left`)!
        -- A bilinear form on a finite-dimensional vector space with left radical `0` ALWAYS has right radical `0`!
        let ψR : A →ₗ[k] Module.Dual k A :=
          { toFun := fun x =>
              { toFun := fun y => lam (x * y)
                map_add' := fun y₁ y₂ => by simp [mul_add]
                map_smul' := fun c y => by simp }
            map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
            map_smul' := fun c x => by ext y; simp }
        have hψR_inj : Function.Injective ψR := by
          intro x₁ x₂ h
          apply sub_eq_zero.mp
          apply hlam_nondeg_left (x₁ - x₂)
          intro y
          have h1 := LinearMap.congr_fun h y
          change lam (x₁ * y) = lam (x₂ * y) at h1
          rw [sub_mul, map_sub, sub_eq_zero]
          exact h1
        have hψR_surj : Function.Surjective ψR :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            Subspace.dual_finrank_eq.symm).mp hψR_inj
        have hall : ∀ f : Module.Dual k A, f a = 0 := by
          intro f
          obtain ⟨x, rfl⟩ := hψR_surj f
          exact ha x
        let b := Module.finBasis k A
        rw [← b.sum_repr a]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : b.coord i a = 0 := hall (b.coord i)
        rw [show b.repr a i = 0 from this, zero_smul]
      g := g
      lam_g := hlam_g
      g_counit := hg_counit
      g_comul := hg_comul
      Lam := Lam
      Lam_left := hLam_left
      lam_Lam := hlam_Lam
      alpha := alpha
      Lam_right := fun a => hLam_right_raw a }

end Integrals

section RadfordS4

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

open Coalgebra Bialgebra HopfAlgebra

variable (D : HopfIntegralData k A)

lemma g_mul_antipode_g : D.g * antipode k D.g = 1 := by
  have h := mul_antipode_lTensor_comul_apply (R := k) D.g
  rw [D.g_comul, D.g_counit] at h
  simpa using h

lemma antipode_g_mul_g : antipode k D.g * D.g = 1 := by
  have h := mul_antipode_rTensor_comul_apply (R := k) D.g
  rw [D.g_comul, D.g_counit] at h
  simpa using h

lemma antipode_sq_g : antipode k (antipode k D.g) = D.g := by
  have h1 : antipode k (antipode k D.g) * antipode k D.g = 1 := by
    rw [← antipode_mul_antidistrib, g_mul_antipode_g D, antipode_one]
  calc
    antipode k (antipode k D.g)
      = (antipode k (antipode k D.g) * antipode k D.g) * D.g := by
        rw [mul_assoc, antipode_g_mul_g D, mul_one]
    _ = D.g := by rw [h1, one_mul]

/-- Left-integral tensor identity: `∑ Lam_(1) ⊗ a * Lam_(2) = ∑ S(a) * Lam_(1) ⊗ Lam_(2)`. -/
lemma Lam_left_tensor (a : A) :
    ∑ i ∈ (ℛ k D.Lam).index, (ℛ k D.Lam).left i ⊗ₜ[k] (a * (ℛ k D.Lam).right i) =
    ∑ i ∈ (ℛ k D.Lam).index, (antipode k a * (ℛ k D.Lam).left i) ⊗ₜ[k] (ℛ k D.Lam).right i := by
  let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A ⊗[k] A :=
    { toFun := fun u =>
        LinearMap.mk₂ k (fun v w =>
          ∑ i ∈ (ℛ k D.Lam).index,
            (antipode k u * (v * (ℛ k D.Lam).left i)) ⊗ₜ[k] (w * (ℛ k D.Lam).right i))
          (fun v₁ v₂ w => by simp [add_mul, mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
          (fun c v w => by simp [TensorProduct.smul_tmul', Finset.smul_sum])
          (fun v w₁ w₂ => by simp [add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib])
          (fun c v w => by simp [TensorProduct.tmul_smul, Finset.smul_sum])
      map_add' := fun u₁ u₂ => by
        ext v w; simp [add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext v w; simp [TensorProduct.smul_tmul', Finset.smul_sum] }
  have hco := coassoc_eval g3 a
  have hL :
      ∑ j ∈ (ℛ k a).index, ∑ l ∈ (ℛ k ((ℛ k a).left j)).index,
        g3 ((ℛ k ((ℛ k a).left j)).left l) ((ℛ k ((ℛ k a).left j)).right l) ((ℛ k a).right j) =
      ∑ i ∈ (ℛ k D.Lam).index, (ℛ k D.Lam).left i ⊗ₜ[k] (a * (ℛ k D.Lam).right i) := by
    calc
      ∑ j ∈ (ℛ k a).index, ∑ l ∈ (ℛ k ((ℛ k a).left j)).index,
          ∑ i ∈ (ℛ k D.Lam).index,
            (antipode k ((ℛ k ((ℛ k a).left j)).left l) *
              ((ℛ k ((ℛ k a).left j)).right l * (ℛ k D.Lam).left i)) ⊗ₜ[k]
              ((ℛ k a).right j * (ℛ k D.Lam).right i)
        = ∑ j ∈ (ℛ k a).index, ∑ i ∈ (ℛ k D.Lam).index,
            ((∑ l ∈ (ℛ k ((ℛ k a).left j)).index,
              antipode k ((ℛ k ((ℛ k a).left j)).left l) * (ℛ k ((ℛ k a).left j)).right l) *
              (ℛ k D.Lam).left i) ⊗ₜ[k] ((ℛ k a).right j * (ℛ k D.Lam).right i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← TensorProduct.sum_tmul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by rw [mul_assoc]
      _ = ∑ j ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).left j) •
            (∑ i ∈ (ℛ k D.Lam).index,
              (ℛ k D.Lam).left i ⊗ₜ[k] ((ℛ k a).right j * (ℛ k D.Lam).right i)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_antipode_mul_eq_smul, smul_mul_assoc, one_mul, TensorProduct.smul_tmul']
      _ = ∑ i ∈ (ℛ k D.Lam).index, (ℛ k D.Lam).left i ⊗ₜ[k] (a * (ℛ k D.Lam).right i) := by
          let t : A →ₗ[k] A ⊗[k] A :=
            { toFun := fun w =>
                ∑ i ∈ (ℛ k D.Lam).index, (ℛ k D.Lam).left i ⊗ₜ[k] (w * (ℛ k D.Lam).right i)
              map_add' := fun w₁ w₂ => by simp [add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib]
              map_smul' := fun c w => by simp [TensorProduct.tmul_smul, Finset.smul_sum] }
          exact sum_counit_left t a
  have hR :
      ∑ j ∈ (ℛ k a).index, ∑ l ∈ (ℛ k ((ℛ k a).right j)).index,
        g3 ((ℛ k a).left j) ((ℛ k ((ℛ k a).right j)).left l) ((ℛ k ((ℛ k a).right j)).right l) =
      ∑ i ∈ (ℛ k D.Lam).index, (antipode k a * (ℛ k D.Lam).left i) ⊗ₜ[k] (ℛ k D.Lam).right i := by
    calc
      ∑ j ∈ (ℛ k a).index, ∑ l ∈ (ℛ k ((ℛ k a).right j)).index,
          ∑ i ∈ (ℛ k D.Lam).index,
            (antipode k ((ℛ k a).left j) *
              ((ℛ k ((ℛ k a).right j)).left l * (ℛ k D.Lam).left i)) ⊗ₜ[k]
              ((ℛ k ((ℛ k a).right j)).right l * (ℛ k D.Lam).right i)
        = ∑ j ∈ (ℛ k a).index,
            (antipode k ((ℛ k a).left j) ⊗ₜ[k] (1 : A)) *
              (comul (R := k) ((ℛ k a).right j * D.Lam)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Bialgebra.comul_mul, ← (ℛ k ((ℛ k a).right j)).eq, ← (ℛ k D.Lam).eq]
          simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          exact Finset.sum_comm
      _ = ∑ j ∈ (ℛ k a).index, counit (R := k) ((ℛ k a).right j) •
            ((antipode k ((ℛ k a).left j) ⊗ₜ[k] (1 : A)) * comul (R := k) D.Lam) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [D.Lam_left, map_smul, Algebra.mul_smul_comm]
      _ = (antipode k a ⊗ₜ[k] (1 : A)) * comul (R := k) D.Lam := by
          let t : A →ₗ[k] A ⊗[k] A :=
            { toFun := fun u => (antipode k u ⊗ₜ[k] (1 : A)) * comul (R := k) D.Lam
              map_add' := fun u₁ u₂ => by simp [TensorProduct.add_tmul, add_mul]
              map_smul' := fun c u => by
                rw [map_smul, ← TensorProduct.smul_tmul', smul_mul_assoc, RingHom.id_apply] }
          exact sum_counit_right t a
      _ = ∑ i ∈ (ℛ k D.Lam).index,
            (antipode k a * (ℛ k D.Lam).left i) ⊗ₜ[k] (ℛ k D.Lam).right i := by
          rw [← (ℛ k D.Lam).eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [← hL, hco, hR]

/-- Formula A: `a = ∑ lam(S(a) * Lam_(1)) • Lam_(2)`. -/
lemma formula_A (a : A) :
    a = ∑ i ∈ (ℛ k D.Lam).index, D.lam (antipode k a * (ℛ k D.Lam).left i) • (ℛ k D.Lam).right i := by
  let L : A ⊗[k] A →ₗ[k] A :=
    TensorProduct.lift
      (LinearMap.mk₂ k (fun u v => D.lam u • v)
        (fun u₁ u₂ v => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
        (fun u v₁ v₂ => by simp [smul_add])
        (fun c u v => by simp [smul_smul, mul_comm]))
  have h := congrArg L (Lam_left_tensor D a)
  simp only [map_sum, L, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h
  rw [← h]
  calc
    a = a * (D.lam D.Lam • (1 : A)) := by rw [D.lam_Lam, one_smul, mul_one]
    _ = a * (∑ i ∈ (ℛ k D.Lam).index, D.lam ((ℛ k D.Lam).left i) • (ℛ k D.Lam).right i) := by
        rw [D.lam_right]
    _ = ∑ i ∈ (ℛ k D.Lam).index, D.lam ((ℛ k D.Lam).left i) • (a * (ℛ k D.Lam).right i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => mul_smul_comm _ _ _

/-- The antipode is bijective on any finite-dimensional Hopf algebra. -/
lemma antipode_bijective (D : HopfIntegralData k A) : Function.Bijective (antipode k (A := A)) := by
  have hinj : Function.Injective (antipode k (A := A)) := by
    intro a b hab
    have h0 : antipode k (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h1 := formula_A D (a - b)
    rw [h0] at h1
    simp only [zero_mul, map_zero, zero_smul, Finset.sum_const_zero] at h1
    exact sub_eq_zero.mp h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective.mp hinj)⟩

/-- The antipode as a `k`-linear equivalence. -/
noncomputable def myAntipodeEquiv (D : HopfIntegralData k A) : A ≃ₗ[k] A :=
  LinearEquiv.ofBijective (antipode k) (antipode_bijective D)

/-- Formula B: `S(x) * g = ∑ lam(x * Lam_(2)) • Lam_(1)`. -/
lemma formula_B (x : A) :
    antipode k x * D.g =
      ∑ i ∈ (ℛ k D.Lam).index, D.lam (x * (ℛ k D.Lam).right i) • (ℛ k D.Lam).left i := by
  let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
    { toFun := fun u =>
        LinearMap.mk₂ k (fun v w =>
          ∑ i ∈ (ℛ k D.Lam).index,
            D.lam (w * (ℛ k D.Lam).right i) • (antipode k u * (v * (ℛ k D.Lam).left i)))
          (fun v₁ v₂ w => by simp [add_mul, mul_add, smul_add, Finset.sum_add_distrib])
          (fun c v w => by simp only [smul_mul_assoc, mul_smul_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
          (fun v w₁ w₂ => by simp [add_mul, add_smul, Finset.sum_add_distrib])
          (fun c v w => by simp [smul_smul, Finset.smul_sum])
      map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext v w
        change ∑ i ∈ (ℛ k D.Lam).index,
            D.lam (w * (ℛ k D.Lam).right i) • (antipode k (c • u) * (v * (ℛ k D.Lam).left i)) =
          c • ∑ i ∈ (ℛ k D.Lam).index,
            D.lam (w * (ℛ k D.Lam).right i) • (antipode k u * (v * (ℛ k D.Lam).left i))
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_mul_assoc, smul_comm] }
  have hco := coassoc_eval g3 x
  have hL :
      ∑ j ∈ (ℛ k x).index, ∑ l ∈ (ℛ k ((ℛ k x).left j)).index,
        g3 ((ℛ k ((ℛ k x).left j)).left l) ((ℛ k ((ℛ k x).left j)).right l) ((ℛ k x).right j) =
      ∑ i ∈ (ℛ k D.Lam).index, D.lam (x * (ℛ k D.Lam).right i) • (ℛ k D.Lam).left i := by
    calc
      ∑ j ∈ (ℛ k x).index, ∑ l ∈ (ℛ k ((ℛ k x).left j)).index,
          ∑ i ∈ (ℛ k D.Lam).index,
            D.lam ((ℛ k x).right j * (ℛ k D.Lam).right i) •
              (antipode k ((ℛ k ((ℛ k x).left j)).left l) *
                ((ℛ k ((ℛ k x).left j)).right l * (ℛ k D.Lam).left i))
        = ∑ j ∈ (ℛ k x).index, ∑ i ∈ (ℛ k D.Lam).index,
            D.lam ((ℛ k x).right j * (ℛ k D.Lam).right i) •
              ((∑ l ∈ (ℛ k ((ℛ k x).left j)).index,
                antipode k ((ℛ k ((ℛ k x).left j)).left l) * (ℛ k ((ℛ k x).left j)).right l) *
                (ℛ k D.Lam).left i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [mul_assoc]
      _ = ∑ j ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).left j) •
            (∑ i ∈ (ℛ k D.Lam).index,
              D.lam ((ℛ k x).right j * (ℛ k D.Lam).right i) • (ℛ k D.Lam).left i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_antipode_mul_eq_smul, smul_mul_assoc, one_mul, smul_comm]
      _ = ∑ i ∈ (ℛ k D.Lam).index, D.lam (x * (ℛ k D.Lam).right i) • (ℛ k D.Lam).left i := by
          let t : A →ₗ[k] A :=
            { toFun := fun w =>
                ∑ i ∈ (ℛ k D.Lam).index, D.lam (w * (ℛ k D.Lam).right i) • (ℛ k D.Lam).left i
              map_add' := fun w₁ w₂ => by simp [add_mul, add_smul, Finset.sum_add_distrib]
              map_smul' := fun c w => by simp [smul_smul, Finset.smul_sum] }
          exact sum_counit_left t x
  have hR :
      ∑ j ∈ (ℛ k x).index, ∑ l ∈ (ℛ k ((ℛ k x).right j)).index,
        g3 ((ℛ k x).left j) ((ℛ k ((ℛ k x).right j)).left l) ((ℛ k ((ℛ k x).right j)).right l) =
      antipode k x * D.g := by
    calc
      ∑ j ∈ (ℛ k x).index, ∑ l ∈ (ℛ k ((ℛ k x).right j)).index,
          ∑ i ∈ (ℛ k D.Lam).index,
            D.lam ((ℛ k ((ℛ k x).right j)).right l * (ℛ k D.Lam).right i) •
              (antipode k ((ℛ k x).left j) *
                ((ℛ k ((ℛ k x).right j)).left l * (ℛ k D.Lam).left i))
        = ∑ j ∈ (ℛ k x).index, antipode k ((ℛ k x).left j) *
            (∑ l ∈ (ℛ k ((ℛ k x).right j)).index, ∑ i ∈ (ℛ k D.Lam).index,
              D.lam ((ℛ k ((ℛ k x).right j)).right l * (ℛ k D.Lam).right i) •
                ((ℛ k ((ℛ k x).right j)).left l * (ℛ k D.Lam).left i)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm]
      _ = ∑ j ∈ (ℛ k x).index, antipode k ((ℛ k x).left j) *
            (D.lam ((ℛ k x).right j * D.Lam) • D.g) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          let m : A →ₗ[k] A →ₗ[k] A :=
            LinearMap.mk₂ k (fun u v => D.lam v • u)
              (fun u₁ u₂ v => by simp [smul_add])
              (fun c u v => by simp [smul_smul, mul_comm])
              (fun u v₁ v₂ => by simp [add_smul])
              (fun c u v => by simp [smul_smul])
          change ∑ l ∈ (ℛ k ((ℛ k x).right j)).index, ∑ i ∈ (ℛ k D.Lam).index,
            m ((ℛ k ((ℛ k x).right j)).left l * (ℛ k D.Lam).left i)
              ((ℛ k ((ℛ k x).right j)).right l * (ℛ k D.Lam).right i) = _
          rw [← comul_mul_eval m ((ℛ k x).right j) D.Lam]
          exact D.lam_g ((ℛ k x).right j * D.Lam)
      _ = ∑ j ∈ (ℛ k x).index, counit (R := k) ((ℛ k x).right j) •
            (antipode k ((ℛ k x).left j) * D.g) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [D.Lam_left, map_smul, D.lam_Lam, smul_eq_mul, mul_one, mul_smul_comm]
      _ = antipode k x * D.g := by
          let t : A →ₗ[k] A :=
            { toFun := fun u => antipode k u * D.g
              map_add' := fun u₁ u₂ => by simp [add_mul]
              map_smul' := fun c u => by simp }
          exact sum_counit_right t x
  rw [← hR, ← hco, hL]

/-- Identity I: `lam(x) = lam(S(x) * g)`. -/
lemma lam_antipode_g (x : A) : D.lam x = D.lam (antipode k x * D.g) := by
  have hA := congrArg (fun y => D.lam (x * y)) (formula_A D (1 : A))
  rw [mul_one, antipode_one] at hA
  simp only [one_mul, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul] at hA
  have hB := congrArg D.lam (formula_B D x)
  simp only [map_sum, map_smul, smul_eq_mul] at hB
  rw [hA, hB]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Right-multiplication identity for `Lam`:
`∑ Lam_(1) * y ⊗ Lam_(2) = ∑ alpha(y_(1)) • (Lam_(1) ⊗ Lam_(2) * S(y_(2)))`. -/
lemma Lam_right_tensor (y : A) :
    ∑ i ∈ (ℛ k D.Lam).index, ((ℛ k D.Lam).left i * y) ⊗ₜ[k] (ℛ k D.Lam).right i =
    ∑ j ∈ (ℛ k y).index, D.alpha ((ℛ k y).left j) •
      (∑ i ∈ (ℛ k D.Lam).index,
        (ℛ k D.Lam).left i ⊗ₜ[k] ((ℛ k D.Lam).right i * antipode k ((ℛ k y).right j))) := by
  let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A ⊗[k] A :=
    { toFun := fun u =>
        LinearMap.mk₂ k (fun v w =>
          ∑ i ∈ (ℛ k D.Lam).index,
            ((ℛ k D.Lam).left i * u) ⊗ₜ[k] (((ℛ k D.Lam).right i * v) * antipode k w))
          (fun v₁ v₂ w => by simp [mul_add, add_mul, TensorProduct.tmul_add, Finset.sum_add_distrib])
          (fun c v w => by simp [TensorProduct.tmul_smul, Finset.smul_sum])
          (fun v w₁ w₂ => by simp [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
          (fun c v w => by simp [TensorProduct.tmul_smul, Finset.smul_sum])
      map_add' := fun u₁ u₂ => by
        ext v w; simp [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext v w; simp [TensorProduct.smul_tmul', Finset.smul_sum] }
  have hco := coassoc_eval g3 y
  have hR :
      ∑ j ∈ (ℛ k y).index, ∑ l ∈ (ℛ k ((ℛ k y).right j)).index,
        g3 ((ℛ k y).left j) ((ℛ k ((ℛ k y).right j)).left l) ((ℛ k ((ℛ k y).right j)).right l) =
      ∑ i ∈ (ℛ k D.Lam).index, ((ℛ k D.Lam).left i * y) ⊗ₜ[k] (ℛ k D.Lam).right i := by
    calc
      ∑ j ∈ (ℛ k y).index, ∑ l ∈ (ℛ k ((ℛ k y).right j)).index,
          ∑ i ∈ (ℛ k D.Lam).index,
            ((ℛ k D.Lam).left i * (ℛ k y).left j) ⊗ₜ[k]
              (((ℛ k D.Lam).right i * (ℛ k ((ℛ k y).right j)).left l) *
                antipode k ((ℛ k ((ℛ k y).right j)).right l))
        = ∑ j ∈ (ℛ k y).index, ∑ i ∈ (ℛ k D.Lam).index,
            ((ℛ k D.Lam).left i * (ℛ k y).left j) ⊗ₜ[k]
              ((ℛ k D.Lam).right i *
                (∑ l ∈ (ℛ k ((ℛ k y).right j)).index,
                  (ℛ k ((ℛ k y).right j)).left l *
                    antipode k ((ℛ k ((ℛ k y).right j)).right l))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [mul_assoc]
      _ = ∑ j ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).right j) •
            (∑ i ∈ (ℛ k D.Lam).index,
              ((ℛ k D.Lam).left i * (ℛ k y).left j) ⊗ₜ[k] (ℛ k D.Lam).right i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_mul_antipode_eq_smul, mul_smul_comm, mul_one, TensorProduct.tmul_smul]
      _ = ∑ i ∈ (ℛ k D.Lam).index, ((ℛ k D.Lam).left i * y) ⊗ₜ[k] (ℛ k D.Lam).right i := by
          let t : A →ₗ[k] A ⊗[k] A :=
            { toFun := fun u =>
                ∑ i ∈ (ℛ k D.Lam).index, ((ℛ k D.Lam).left i * u) ⊗ₜ[k] (ℛ k D.Lam).right i
              map_add' := fun u₁ u₂ => by simp [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
              map_smul' := fun c u => by simp [TensorProduct.smul_tmul', Finset.smul_sum] }
          exact sum_counit_right t y
  have hL :
      ∑ j ∈ (ℛ k y).index, ∑ l ∈ (ℛ k ((ℛ k y).left j)).index,
        g3 ((ℛ k ((ℛ k y).left j)).left l) ((ℛ k ((ℛ k y).left j)).right l) ((ℛ k y).right j) =
      ∑ j ∈ (ℛ k y).index, D.alpha ((ℛ k y).left j) •
        (∑ i ∈ (ℛ k D.Lam).index,
          (ℛ k D.Lam).left i ⊗ₜ[k] ((ℛ k D.Lam).right i * antipode k ((ℛ k y).right j))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      ∑ l ∈ (ℛ k ((ℛ k y).left j)).index, ∑ i ∈ (ℛ k D.Lam).index,
          ((ℛ k D.Lam).left i * (ℛ k ((ℛ k y).left j)).left l) ⊗ₜ[k]
            (((ℛ k D.Lam).right i * (ℛ k ((ℛ k y).left j)).right l) *
              antipode k ((ℛ k y).right j))
        = comul (R := k) (D.Lam * (ℛ k y).left j) * ((1 : A) ⊗ₜ[k] antipode k ((ℛ k y).right j)) := by
          rw [Bialgebra.comul_mul, ← (ℛ k D.Lam).eq, ← (ℛ k ((ℛ k y).left j)).eq, Finset.sum_comm]
          simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          exact Finset.sum_comm
      _ = D.alpha ((ℛ k y).left j) •
            (comul (R := k) D.Lam * ((1 : A) ⊗ₜ[k] antipode k ((ℛ k y).right j))) := by
          rw [D.Lam_right, map_smul, Algebra.smul_mul_assoc]
      _ = D.alpha ((ℛ k y).left j) •
            (∑ i ∈ (ℛ k D.Lam).index,
              (ℛ k D.Lam).left i ⊗ₜ[k] ((ℛ k D.Lam).right i * antipode k ((ℛ k y).right j))) := by
          rw [← (ℛ k D.Lam).eq, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [← hR, ← hco, hL]

/-- Formula C: `∑ lam(Lam_(1) * y) • Lam_(2) = ∑ alpha(y_(1)) • S(y_(2))`. -/
lemma formula_C (y : A) :
    ∑ i ∈ (ℛ k D.Lam).index, D.lam ((ℛ k D.Lam).left i * y) • (ℛ k D.Lam).right i =
    ∑ j ∈ (ℛ k y).index, D.alpha ((ℛ k y).left j) • antipode k ((ℛ k y).right j) := by
  let L : A ⊗[k] A →ₗ[k] A :=
    TensorProduct.lift
      (LinearMap.mk₂ k (fun u v => D.lam u • v)
        (fun u₁ u₂ v => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
        (fun u v₁ v₂ => by simp [smul_add])
        (fun c u v => by simp [smul_smul, mul_comm]))
  have h := congrArg L (Lam_right_tensor D y)
  simp only [map_sum, map_smul, L, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  calc
    ∑ i ∈ (ℛ k D.Lam).index,
        D.lam ((ℛ k D.Lam).left i) • ((ℛ k D.Lam).right i * antipode k ((ℛ k y).right j))
      = (∑ i ∈ (ℛ k D.Lam).index, D.lam ((ℛ k D.Lam).left i) • (ℛ k D.Lam).right i) *
          antipode k ((ℛ k y).right j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (smul_mul_assoc _ _ _).symm
    _ = antipode k ((ℛ k y).right j) := by rw [D.lam_right, D.lam_Lam, one_smul, one_mul]

/-- The Nakayama automorphism `μ(y) = ∑ alpha(y_(1)) • S²(y_(2))` as a `k`-algebra automorphism. -/
noncomputable def nakayamaHom : A →ₐ[k] A :=
  AlgHom.ofLinearMap
    { toFun := fun y =>
        ∑ j ∈ (ℛ k y).index, D.alpha ((ℛ k y).left j) • antipode k (antipode k ((ℛ k y).right j))
      map_add' := fun y₁ y₂ => by
        let m : A →ₗ[k] A →ₗ[k] A :=
          LinearMap.mk₂ k (fun u v => D.alpha u • antipode k (antipode k v))
            (fun u₁ u₂ v => by simp [add_smul])
            (fun c u v => by simp [smul_smul])
            (fun u v₁ v₂ => by simp [smul_add])
            (fun c u v => by simp [smul_smul, mul_comm])
        change ∑ j ∈ (ℛ k (y₁ + y₂)).index, m ((ℛ k (y₁ + y₂)).left j) ((ℛ k (y₁ + y₂)).right j) =
          (∑ j ∈ (ℛ k y₁).index, m ((ℛ k y₁).left j) ((ℛ k y₁).right j)) +
          (∑ j ∈ (ℛ k y₂).index, m ((ℛ k y₂).left j) ((ℛ k y₂).right j))
        rw [repr_eval m, repr_eval m, repr_eval m, map_add, map_add]
      map_smul' := fun c y => by
        let m : A →ₗ[k] A →ₗ[k] A :=
          LinearMap.mk₂ k (fun u v => D.alpha u • antipode k (antipode k v))
            (fun u₁ u₂ v => by simp [add_smul])
            (fun c u v => by simp [smul_smul])
            (fun u v₁ v₂ => by simp [smul_add])
            (fun c u v => by simp [smul_smul, mul_comm])
        change ∑ j ∈ (ℛ k (c • y)).index, m ((ℛ k (c • y)).left j) ((ℛ k (c • y)).right j) =
          c • ∑ j ∈ (ℛ k y).index, m ((ℛ k y).left j) ((ℛ k y).right j)
        rw [repr_eval m, repr_eval m, map_smul, map_smul] }
    (by
      let m : A →ₗ[k] A →ₗ[k] A :=
        LinearMap.mk₂ k (fun u v => D.alpha u • antipode k (antipode k v))
          (fun u₁ u₂ v => by simp [add_smul])
          (fun c u v => by simp [smul_smul])
          (fun u v₁ v₂ => by simp [smul_add])
          (fun c u v => by simp [smul_smul, mul_comm])
      change ∑ i ∈ (ℛ k (1 : A)).index, m ((ℛ k 1).left i) ((ℛ k 1).right i) = 1
      rw [repr_eval, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.lift.tmul]
      simp [m])
    (fun a b => by
      let m : A →ₗ[k] A →ₗ[k] A :=
        LinearMap.mk₂ k (fun u v => D.alpha u • antipode k (antipode k v))
          (fun u₁ u₂ v => by simp [add_smul])
          (fun c u v => by simp [smul_smul])
          (fun u v₁ v₂ => by simp [smul_add])
          (fun c u v => by simp [smul_smul, mul_comm])
      change ∑ i ∈ (ℛ k (a * b)).index, m ((ℛ k (a * b)).left i) ((ℛ k (a * b)).right i) =
        (∑ i ∈ (ℛ k a).index, D.alpha ((ℛ k a).left i) • antipode k (antipode k ((ℛ k a).right i))) *
        (∑ j ∈ (ℛ k b).index, D.alpha ((ℛ k b).left j) • antipode k (antipode k ((ℛ k b).right j)))
      rw [comul_mul_eval m a b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [m, LinearMap.mk₂_apply, map_mul, antipode_mul_antidistrib, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      rw [mul_comm (D.alpha ((ℛ k a).left i))])

/-- Inverse of `nakayamaHom`: `μ⁻¹(y) = ∑ alpha⁻¹(y_(1)) • S⁻²(y_(2))`. -/
noncomputable def nakayamaInvHom : A →ₗ[k] A :=
  let Sinv := (myAntipodeEquiv D).symm.toLinearMap
  TensorProduct.lift
    (LinearMap.mk₂ k (fun u v => algConvInv D.alpha u • Sinv (Sinv v))
      (fun u₁ u₂ v => by simp [add_smul])
      (fun c u v => by simp [smul_smul])
      (fun u v₁ v₂ => by simp [smul_add])
      (fun c u v => by simp [smul_smul, mul_comm])) ∘ₗ comul (R := k)

lemma nakayama_comp_inv (y : A) : nakayamaHom D (nakayamaInvHom D y) = y := by
  let Sinv := (myAntipodeEquiv D).symm.toLinearMap
  have hinv_one : ∀ x : A, antipode k (Sinv x) = x := fun x => (myAntipodeEquiv D).apply_symm_apply x
  have hinv_left : ∀ x : A, Sinv (antipode k x) = x := fun x => (myAntipodeEquiv D).symm_apply_apply x
  have hSinv_comul : ∀ a : A,
      comul (R := k) (Sinv (Sinv a)) =
        TensorProduct.map (Sinv ∘ₗ Sinv) (Sinv ∘ₗ Sinv) (comul (R := k) a) := by
    intro a
    have hS2 : (comul (R := k) (A := A)) ∘ₗ (antipode k ∘ₗ antipode k) =
        TensorProduct.map (antipode k ∘ₗ antipode k) (antipode k ∘ₗ antipode k) ∘ₗ comul := by
      ext b
      simp only [LinearMap.comp_apply]
      have h1 := LinearMap.congr_fun (comul_antipode (k := k) (A := A)) (antipode k b)
      have h2 := LinearMap.congr_fun (comul_antipode (k := k) (A := A)) b
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2, ← (ℛ k b).eq]
      simp [map_sum]
    have hinv : (antipode k ∘ₗ antipode k) (Sinv (Sinv a)) = a := by
      change antipode k (antipode k (Sinv (Sinv a))) = a
      rw [hinv_one, hinv_one]
    have h3 := LinearMap.congr_fun hS2 (Sinv (Sinv a))
    simp only [LinearMap.comp_apply, hinv] at h3
    have hcomp : (Sinv ∘ₗ Sinv) ∘ₗ (antipode k ∘ₗ antipode k) = LinearMap.id := by
      ext x
      change Sinv (Sinv (antipode k (antipode k x))) = x
      rw [hinv_left, hinv_left]
    have h4' : TensorProduct.map (Sinv ∘ₗ Sinv) (Sinv ∘ₗ Sinv) (comul (R := k) a) =
        comul (R := k) (Sinv (Sinv a)) := by
      rw [h3, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp, TensorProduct.map_id,
        LinearMap.id_apply]
    exact h4'.symm
  have h1 : nakayamaInvHom D y =
      ∑ i ∈ (ℛ k y).index, algConvInv D.alpha ((ℛ k y).left i) • Sinv (Sinv ((ℛ k y).right i)) := by
    dsimp only [nakayamaInvHom, LinearMap.comp_apply]
    rw [← repr_eval]
    rfl
  rw [h1, map_sum]
  have h2 : ∀ i ∈ (ℛ k y).index,
      nakayamaHom D (algConvInv D.alpha ((ℛ k y).left i) • Sinv (Sinv ((ℛ k y).right i))) =
      ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
        (algConvInv D.alpha ((ℛ k y).left i) * D.alpha ((ℛ k ((ℛ k y).right i)).left j)) •
          (ℛ k ((ℛ k y).right i)).right j := by
    intro i _
    rw [map_smul]
    let m : A →ₗ[k] A →ₗ[k] A :=
      LinearMap.mk₂ k (fun u v => D.alpha u • antipode k (antipode k v))
        (fun u₁ u₂ v => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
        (fun u v₁ v₂ => by simp [smul_add])
        (fun c u v => by simp [smul_smul, mul_comm])
    change algConvInv D.alpha ((ℛ k y).left i) •
      (∑ j ∈ (ℛ k (Sinv (Sinv ((ℛ k y).right i)))).index,
        m ((ℛ k (Sinv (Sinv ((ℛ k y).right i)))).left j)
          ((ℛ k (Sinv (Sinv ((ℛ k y).right i)))).right j)) = _
    rw [repr_eval, hSinv_comul, ← (ℛ k ((ℛ k y).right i)).eq, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.lift.tmul,
      LinearMap.mk₂_apply, m]
    have hS2 : antipode k (antipode k (Sinv (Sinv ((ℛ k ((ℛ k y).right i)).right j)))) =
        (ℛ k ((ℛ k y).right i)).right j := by
      rw [hinv_one, hinv_one]
    have hα : D.alpha (Sinv (Sinv ((ℛ k ((ℛ k y).right i)).left j))) =
        D.alpha ((ℛ k ((ℛ k y).right i)).left j) := by
      have := algHom_antipode_sq D.alpha (Sinv (Sinv ((ℛ k ((ℛ k y).right i)).left j)))
      have hS2' : antipode k (antipode k (Sinv (Sinv ((ℛ k ((ℛ k y).right i)).left j)))) =
          (ℛ k ((ℛ k y).right i)).left j := by rw [hinv_one, hinv_one]
      rw [hS2'] at this
      exact this.symm
    rw [hS2, hα, smul_smul]
  rw [Finset.sum_congr rfl h2]
  let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
    { toFun := fun u =>
        LinearMap.mk₂ k (fun v w => (algConvInv D.alpha u * D.alpha v) • w)
          (fun v₁ v₂ w => by simp [mul_add, add_smul])
          (fun c v w => by simp [mul_left_comm, smul_smul])
          (fun v w₁ w₂ => by simp [smul_add])
          (fun c v w => by simp [smul_smul, mul_comm])
      map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, add_smul]
      map_smul' := fun c u => by ext v w; simp [mul_assoc, smul_smul] }
  change ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
    g3 ((ℛ k y).left i) ((ℛ k ((ℛ k y).right i)).left j) ((ℛ k ((ℛ k y).right i)).right j) = y
  rw [← coassoc_eval g3 y]
  calc
    ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
        (algConvInv D.alpha ((ℛ k ((ℛ k y).left i)).left j) *
          D.alpha ((ℛ k ((ℛ k y).left i)).right j)) • (ℛ k y).right i
      = ∑ i ∈ (ℛ k y).index,
          (algConvMul (algConvInv D.alpha) D.alpha ((ℛ k y).left i)) • (ℛ k y).right i := by
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
    _ = ∑ i ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).left i) • (ℛ k y).right i := by
        rw [algConvMul_inv_left]
        rfl
    _ = y := Coalgebra.sum_counit_smul (ℛ k y)

/-- `nakayamaHom` as a `k`-algebra equivalence `A ≃ₐ[k] A`. -/
noncomputable def nakayamaEquiv : A ≃ₐ[k] A :=
  AlgEquiv.ofBijective (nakayamaHom D)
    (by
      have hsurj : Function.Surjective (nakayamaHom D) :=
        fun y => ⟨nakayamaInvHom D y, nakayama_comp_inv D y⟩
      exact ⟨(LinearMap.injective_iff_surjective (f := (nakayamaHom D).toLinearMap)).mpr hsurj, hsurj⟩)

/-- Fundamental Nakayama property: `lam(a * y) = lam(μ(y) * a)`. -/
lemma lam_mul_eq_lam_nakayama_mul (a y : A) :
    D.lam (a * y) = D.lam (nakayamaHom D y * a) := by
  -- First prove Identity II: `lam(S(b) * g * y) = lam(b * ∑ alpha(y_(1)) • S(y_(2)))`
  have hII : ∀ b : A,
      D.lam (antipode k b * D.g * y) =
        D.lam (b * (∑ j ∈ (ℛ k y).index, D.alpha ((ℛ k y).left j) • antipode k ((ℛ k y).right j))) := by
    intro b
    have hB := congrArg (fun z => D.lam (z * y)) (formula_B D b)
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul] at hB
    have hC := congrArg (fun z => D.lam (b * z)) (formula_C D y)
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul] at hC
    rw [hB, Finset.mul_sum, map_sum]
    simp only [mul_smul_comm, map_smul, smul_eq_mul]
    rw [← hC]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- Set `b = g * S⁻¹(a)`
  let b : A := D.g * (myAntipodeEquiv D).symm a
  have hSb : antipode k b * D.g = a := by
    dsimp only [b]
    rw [antipode_mul_antidistrib, mul_assoc, antipode_g_mul_g D, mul_one]
    exact (myAntipodeEquiv D).apply_symm_apply a
  have h1 := hII b
  rw [hSb] at h1
  rw [h1, lam_antipode_g D]
  congr 1
  rw [antipode_mul_antidistrib, mul_assoc]
  have hSb2 : antipode k b * D.g = a := hSb
  rw [hSb2]
  congr 1
  simp only [map_sum, map_smul]
  rfl

/-- Radford's S⁴ identity:
`S⁴(y) = g * (∑ alpha⁻¹(y_(1)) * alpha(y_(3)) • y_(2)) * g⁻¹`. -/
lemma radford_S4 (y : A) :
    antipode k (antipode k (antipode k (antipode k y))) =
      D.g *
        (∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
          (algConvInv D.alpha ((ℛ k y).left i) * D.alpha ((ℛ k ((ℛ k y).right i)).right j)) •
            (ℛ k ((ℛ k y).right i)).left j) *
        antipode k D.g := by
  -- Step 1: `g * μ⁻¹(S(z)) = S(μ(z)) * g` for all `z : A`
  have hcomm : ∀ z : A,
      D.g * nakayamaInvHom D (antipode k z) = antipode k (nakayamaHom D z) * D.g := by
    intro z
    apply sub_eq_zero.mp
    apply D.lam_nondeg_right
    intro u
    rw [mul_sub, map_sub, sub_eq_zero]
    obtain ⟨x, rfl⟩ := (myAntipodeEquiv D).surjective u
    have hL : D.lam (antipode k x * (D.g * nakayamaInvHom D (antipode k z))) =
        D.lam (antipode k z * (antipode k x * D.g)) := by
      rw [← mul_assoc, lam_mul_eq_lam_nakayama_mul D, nakayama_comp_inv D]
    have hR : D.lam (antipode k x * (antipode k (nakayamaHom D z) * D.g)) =
        D.lam (nakayamaHom D z * x) := by
      rw [← mul_assoc, ← antipode_mul_antidistrib, ← lam_antipode_g D]
    have hM : D.lam (antipode k z * (antipode k x * D.g)) = D.lam (x * z) := by
      rw [← mul_assoc, ← antipode_mul_antidistrib, ← lam_antipode_g D]
    change D.lam (antipode k x * (D.g * nakayamaInvHom D (antipode k z))) =
      D.lam (antipode k x * (antipode k (nakayamaHom D z) * D.g))
    rw [hL, hR, hM, lam_mul_eq_lam_nakayama_mul D]
  -- Step 2: compute `nakayamaInvHom D (S(z))` explicitly
  have hinvS : ∀ z : A,
      nakayamaInvHom D (antipode k z) =
        ∑ i ∈ (ℛ k z).index,
          D.alpha ((ℛ k z).right i) • (myAntipodeEquiv D).symm ((ℛ k z).left i) := by
    intro z
    let Sinv := (myAntipodeEquiv D).symm.toLinearMap
    let m : A →ₗ[k] A →ₗ[k] A :=
      LinearMap.mk₂ k (fun u v => algConvInv D.alpha u • Sinv (Sinv v))
        (fun u₁ u₂ v => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
        (fun u v₁ v₂ => by simp [smul_add])
        (fun c u v => by simp [smul_smul, mul_comm])
    have h1 : nakayamaInvHom D (antipode k z) =
        ∑ i ∈ (ℛ k (antipode k z)).index,
          m ((ℛ k (antipode k z)).left i) ((ℛ k (antipode k z)).right i) := by
      dsimp only [nakayamaInvHom, LinearMap.comp_apply]
      rw [← repr_eval]
    rw [h1, comul_antipode_eval m z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [m, LinearMap.mk₂_apply, algConvInv, AlgHom.ofLinearMap_apply,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, algHom_antipode_sq]
    congr 1
    change (myAntipodeEquiv D).symm ((myAntipodeEquiv D).symm ((myAntipodeEquiv D) ((ℛ k z).left i))) = _
    rw [(myAntipodeEquiv D).symm_apply_apply]
  -- Step 3: substitute `z = S(w)` into `hcomm`
  have hS4_conv : ∀ w : A,
      ∑ i ∈ (ℛ k w).index,
        algConvInv D.alpha ((ℛ k w).right i) •
          antipode k (antipode k (antipode k (antipode k ((ℛ k w).left i)))) =
      D.g * (∑ i ∈ (ℛ k w).index, algConvInv D.alpha ((ℛ k w).left i) • (ℛ k w).right i) *
        antipode k D.g := by
    intro w
    have hc := hcomm (antipode k w)
    rw [hinvS (antipode k w)] at hc
    -- Simplify LHS of `hc`: `g * ∑ alpha((S w)_(2)) • S⁻¹((S w)_(1))`
    let mL : A →ₗ[k] A →ₗ[k] A :=
      LinearMap.mk₂ k (fun u v => D.alpha v • (myAntipodeEquiv D).symm u)
        (fun u₁ u₂ v => by simp [smul_add])
        (fun c u v => by simp only [map_smul]; exact smul_comm _ _ _)
        (fun u v₁ v₂ => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
    have hL :
        ∑ i ∈ (ℛ k (antipode k w)).index,
          D.alpha ((ℛ k (antipode k w)).right i) •
            (myAntipodeEquiv D).symm ((ℛ k (antipode k w)).left i) =
        ∑ i ∈ (ℛ k w).index, algConvInv D.alpha ((ℛ k w).left i) • (ℛ k w).right i := by
      change ∑ i ∈ (ℛ k (antipode k w)).index,
        mL ((ℛ k (antipode k w)).left i) ((ℛ k (antipode k w)).right i) = _
      rw [comul_antipode_eval mL w]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mL, LinearMap.mk₂_apply, algConvInv, AlgHom.ofLinearMap_apply,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      congr 1
      exact (myAntipodeEquiv D).symm_apply_apply _
    -- Simplify RHS of `hc`: `S(μ(S(w))) * g`
    let mR : A →ₗ[k] A →ₗ[k] A :=
      LinearMap.mk₂ k (fun u v => D.alpha u • antipode k (antipode k (antipode k v)))
        (fun u₁ u₂ v => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
        (fun u v₁ v₂ => by simp [smul_add])
        (fun c u v => by simp only [map_smul]; exact smul_comm _ _ _)
    have hR :
        antipode k (nakayamaHom D (antipode k w)) =
        ∑ i ∈ (ℛ k w).index,
          algConvInv D.alpha ((ℛ k w).right i) •
            antipode k (antipode k (antipode k (antipode k ((ℛ k w).left i)))) := by
      change antipode k (∑ i ∈ (ℛ k (antipode k w)).index,
        D.alpha ((ℛ k (antipode k w)).left i) •
          antipode k (antipode k ((ℛ k (antipode k w)).right i))) = _
      rw [map_sum]
      have hR1 :
          ∑ i ∈ (ℛ k (antipode k w)).index,
            antipode k (D.alpha ((ℛ k (antipode k w)).left i) •
              antipode k (antipode k ((ℛ k (antipode k w)).right i))) =
          ∑ i ∈ (ℛ k (antipode k w)).index,
            mR ((ℛ k (antipode k w)).left i) ((ℛ k (antipode k w)).right i) := by
        refine Finset.sum_congr rfl fun i _ => by simp [mR]
      rw [hR1, comul_antipode_eval mR w]
      rfl
    rw [hL, hR] at hc
    have hc2 := congrArg (fun t => t * antipode k D.g) hc
    rw [mul_assoc (∑ i ∈ (ℛ k w).index,
      algConvInv D.alpha ((ℛ k w).right i) •
        antipode k (antipode k (antipode k (antipode k ((ℛ k w).left i))))),
      g_mul_antipode_g D, mul_one] at hc2
    exact hc2.symm
  -- Step 4: convolve `hS4_conv` on the right with `alpha`!
  have hstep :
      ∑ i ∈ (ℛ k y).index,
        D.alpha ((ℛ k y).right i) •
          (∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
            algConvInv D.alpha ((ℛ k ((ℛ k y).left i)).right j) •
              antipode k (antipode k (antipode k (antipode k ((ℛ k ((ℛ k y).left i)).left j))))) =
      ∑ i ∈ (ℛ k y).index,
        D.alpha ((ℛ k y).right i) •
          (D.g * (∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
              algConvInv D.alpha ((ℛ k ((ℛ k y).left i)).left j) •
                (ℛ k ((ℛ k y).left i)).right j) * antipode k D.g) := by
    refine Finset.sum_congr rfl fun i _ => by rw [hS4_conv]
  have hLHS :
      ∑ i ∈ (ℛ k y).index,
        D.alpha ((ℛ k y).right i) •
          (∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
            algConvInv D.alpha ((ℛ k ((ℛ k y).left i)).right j) •
              antipode k (antipode k (antipode k (antipode k ((ℛ k ((ℛ k y).left i)).left j))))) =
      antipode k (antipode k (antipode k (antipode k y))) := by
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w =>
            (algConvInv D.alpha v * D.alpha w) • antipode k (antipode k (antipode k (antipode k u))))
            (fun v₁ v₂ w => by simp [add_mul, add_smul])
            (fun c v w => by simp [mul_assoc, smul_smul])
            (fun v w₁ w₂ => by simp [mul_add, add_smul])
            (fun c v w => by simp [mul_left_comm, smul_smul])
        map_add' := fun u₁ u₂ => by ext v w; simp [smul_add]
        map_smul' := fun c u => by ext v w; simp only [map_smul]; exact smul_comm _ _ _ }
    have h1 :
        ∑ i ∈ (ℛ k y).index,
          D.alpha ((ℛ k y).right i) •
            (∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
              algConvInv D.alpha ((ℛ k ((ℛ k y).left i)).right j) •
                antipode k (antipode k (antipode k (antipode k ((ℛ k ((ℛ k y).left i)).left j))))) =
        ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
          g3 ((ℛ k ((ℛ k y).left i)).left j) ((ℛ k ((ℛ k y).left i)).right j) ((ℛ k y).right i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [g3, smul_smul, mul_comm]
    rw [h1, coassoc_eval g3 y]
    calc
      ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
          (algConvInv D.alpha ((ℛ k ((ℛ k y).right i)).left j) *
            D.alpha ((ℛ k ((ℛ k y).right i)).right j)) •
            antipode k (antipode k (antipode k (antipode k ((ℛ k y).left i))))
        = ∑ i ∈ (ℛ k y).index,
            (algConvMul (algConvInv D.alpha) D.alpha ((ℛ k y).right i)) •
              antipode k (antipode k (antipode k (antipode k ((ℛ k y).left i)))) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
      _ = ∑ i ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).right i) •
            antipode k (antipode k (antipode k (antipode k ((ℛ k y).left i)))) := by
          rw [algConvMul_inv_left]; rfl
      _ = antipode k (antipode k (antipode k (antipode k y))) :=
          sum_counit_right (antipode k ∘ₗ antipode k ∘ₗ antipode k ∘ₗ antipode k) y
  have hRHS :
      ∑ i ∈ (ℛ k y).index,
        D.alpha ((ℛ k y).right i) •
          (D.g * (∑ j ∈ (ℛ k ((ℛ k y).left i)).index,
              algConvInv D.alpha ((ℛ k ((ℛ k y).left i)).left j) •
                (ℛ k ((ℛ k y).left i)).right j) * antipode k D.g) =
      D.g *
        (∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
          (algConvInv D.alpha ((ℛ k y).left i) * D.alpha ((ℛ k ((ℛ k y).right i)).right j)) •
            (ℛ k ((ℛ k y).right i)).left j) *
        antipode k D.g := by
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w => (algConvInv D.alpha u * D.alpha w) • v)
            (fun v₁ v₂ w => by simp [smul_add])
            (fun c v w => by exact smul_comm _ _ _)
            (fun v w₁ w₂ => by simp [mul_add, add_smul])
            (fun c v w => by simp [mul_left_comm, smul_smul])
        map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, add_smul]
        map_smul' := fun c u => by ext v w; simp [mul_assoc, smul_smul] }
    have hco := coassoc_eval g3 y
    change _ = D.g * (∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
      g3 ((ℛ k y).left i) ((ℛ k ((ℛ k y).right i)).left j) ((ℛ k ((ℛ k y).right i)).right j)) *
      antipode k D.g
    rw [← hco, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g3, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  rw [← hLHS, hstep, hRHS]

/-- Formula for `μ²(y)`: `g * (∑ alpha(y_(1)) * alpha(y_(3)) • y_(2)) * g⁻¹`. -/
lemma nakayama_sq (y : A) :
    nakayamaHom D (nakayamaHom D y) =
      D.g *
        (∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
          (D.alpha ((ℛ k y).left i) * D.alpha ((ℛ k ((ℛ k y).right i)).right j)) •
            (ℛ k ((ℛ k y).right i)).left j) *
        antipode k D.g := by
  have hS2_comul : ∀ a : A,
      comul (R := k) (antipode k (antipode k a)) =
        TensorProduct.map (antipode k ∘ₗ antipode k) (antipode k ∘ₗ antipode k) (comul (R := k) a) := by
    intro a
    have h1 := LinearMap.congr_fun (comul_antipode (k := k) (A := A)) (antipode k a)
    have h2 := LinearMap.congr_fun (comul_antipode (k := k) (A := A)) a
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, ← (ℛ k a).eq]
    simp [map_sum]
  have h1 :
      nakayamaHom D (nakayamaHom D y) =
      ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
        (D.alpha ((ℛ k y).left i) * D.alpha ((ℛ k ((ℛ k y).right i)).left j)) •
          antipode k (antipode k (antipode k (antipode k ((ℛ k ((ℛ k y).right i)).right j)))) := by
    change nakayamaHom D (∑ i ∈ (ℛ k y).index,
      D.alpha ((ℛ k y).left i) • antipode k (antipode k ((ℛ k y).right i))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    let m : A →ₗ[k] A →ₗ[k] A :=
      LinearMap.mk₂ k (fun u v => D.alpha u • antipode k (antipode k v))
        (fun u₁ u₂ v => by simp [add_smul])
        (fun c u v => by simp [smul_smul])
        (fun u v₁ v₂ => by simp [smul_add])
        (fun c u v => by simp [smul_smul, mul_comm])
    change D.alpha ((ℛ k y).left i) •
      (∑ j ∈ (ℛ k (antipode k (antipode k ((ℛ k y).right i)))).index,
        m ((ℛ k (antipode k (antipode k ((ℛ k y).right i)))).left j)
          ((ℛ k (antipode k (antipode k ((ℛ k y).right i)))).right j)) = _
    rw [repr_eval, hS2_comul, ← (ℛ k ((ℛ k y).right i)).eq, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [m, algHom_antipode_sq, smul_smul]
  rw [h1]
  simp_rw [radford_S4 D]
  -- Simplify `∑_i ∑_j α(y_(1)) α(y_(2)) • (g * (∑ α⁻¹(y_(3)) α(y_(5)) • y_(4)) * g⁻¹)`
  -- Use `coassoc_eval` on `(ℛ k y).right i` to combine `α(y_(2)) * α⁻¹(y_(3)) = ε(y_(2))`!
  have hinner : ∀ b : A,
      ∑ j ∈ (ℛ k b).index,
        D.alpha ((ℛ k b).left j) •
          (∑ l ∈ (ℛ k ((ℛ k b).right j)).index, ∑ r ∈ (ℛ k ((ℛ k ((ℛ k b).right j)).right l)).index,
            (algConvInv D.alpha ((ℛ k ((ℛ k b).right j)).left l) *
              D.alpha ((ℛ k ((ℛ k ((ℛ k b).right j)).right l)).right r)) •
              (ℛ k ((ℛ k ((ℛ k b).right j)).right l)).left r) =
      ∑ r ∈ (ℛ k b).index, D.alpha ((ℛ k b).right r) • (ℛ k b).left r := by
    intro b
    let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
      { toFun := fun u =>
          LinearMap.mk₂ k (fun v w =>
            (D.alpha u * algConvInv D.alpha v) •
              (∑ r ∈ (ℛ k w).index, D.alpha ((ℛ k w).right r) • (ℛ k w).left r))
            (fun v₁ v₂ w => by simp [mul_add, add_smul])
            (fun c v w => by simp [mul_left_comm, smul_smul])
            (fun v w₁ w₂ => by
              let t : A →ₗ[k] A :=
                TensorProduct.lift
                  (LinearMap.mk₂ k (fun p q => D.alpha q • p)
                    (fun p₁ p₂ q => by simp [smul_add])
                    (fun c p q => by exact smul_comm _ _ _)
                    (fun p q₁ q₂ => by simp [add_smul])
                    (fun c p q => by simp [smul_smul])) ∘ₗ comul (R := k)
              have ht : ∀ z, t z = ∑ r ∈ (ℛ k z).index, D.alpha ((ℛ k z).right r) • (ℛ k z).left r :=
                fun z => (repr_eval _ z).symm
              simp only [← ht, map_add, smul_add])
            (fun c v w => by
              let t : A →ₗ[k] A :=
                TensorProduct.lift
                  (LinearMap.mk₂ k (fun p q => D.alpha q • p)
                    (fun p₁ p₂ q => by simp [smul_add])
                    (fun c p q => by exact smul_comm _ _ _)
                    (fun p q₁ q₂ => by simp [add_smul])
                    (fun c p q => by simp [smul_smul])) ∘ₗ comul (R := k)
              have ht : ∀ z, t z = ∑ r ∈ (ℛ k z).index, D.alpha ((ℛ k z).right r) • (ℛ k z).left r :=
                fun z => (repr_eval _ z).symm
              simp only [← ht, map_smul]; exact smul_comm _ _ _)
        map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, add_smul]
        map_smul' := fun c u => by ext v w; simp [mul_assoc, smul_smul] }
    have hL :
        ∑ j ∈ (ℛ k b).index,
          D.alpha ((ℛ k b).left j) •
            (∑ l ∈ (ℛ k ((ℛ k b).right j)).index,
              ∑ r ∈ (ℛ k ((ℛ k ((ℛ k b).right j)).right l)).index,
                (algConvInv D.alpha ((ℛ k ((ℛ k b).right j)).left l) *
                  D.alpha ((ℛ k ((ℛ k ((ℛ k b).right j)).right l)).right r)) •
                  (ℛ k ((ℛ k ((ℛ k b).right j)).right l)).left r) =
        ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k ((ℛ k b).right j)).index,
          g3 ((ℛ k b).left j) ((ℛ k ((ℛ k b).right j)).left l) ((ℛ k ((ℛ k b).right j)).right l) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [g3, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [smul_smul, smul_smul, mul_assoc]
    rw [hL, ← coassoc_eval g3 b]
    calc
      ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k ((ℛ k b).left j)).index,
          (D.alpha ((ℛ k ((ℛ k b).left j)).left l) *
            algConvInv D.alpha ((ℛ k ((ℛ k b).left j)).right l)) •
            (∑ r ∈ (ℛ k ((ℛ k b).right j)).index,
              D.alpha ((ℛ k ((ℛ k b).right j)).right r) • (ℛ k ((ℛ k b).right j)).left r)
        = ∑ j ∈ (ℛ k b).index,
            (algConvMul D.alpha (algConvInv D.alpha) ((ℛ k b).left j)) •
              (∑ r ∈ (ℛ k ((ℛ k b).right j)).index,
                D.alpha ((ℛ k ((ℛ k b).right j)).right r) • (ℛ k ((ℛ k b).right j)).left r) := by
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
      _ = ∑ j ∈ (ℛ k b).index, counit (R := k) ((ℛ k b).left j) •
            (∑ r ∈ (ℛ k ((ℛ k b).right j)).index,
              D.alpha ((ℛ k ((ℛ k b).right j)).right r) • (ℛ k ((ℛ k b).right j)).left r) := by
          rw [algConvMul_inv_right]; rfl
      _ = ∑ r ∈ (ℛ k b).index, D.alpha ((ℛ k b).right r) • (ℛ k b).left r := by
          let t : A →ₗ[k] A :=
            TensorProduct.lift
              (LinearMap.mk₂ k (fun p q => D.alpha q • p)
                (fun p₁ p₂ q => by simp [smul_add])
                (fun c p q => by exact smul_comm _ _ _)
                (fun p q₁ q₂ => by simp [add_smul])
                (fun c p q => by simp [smul_smul])) ∘ₗ comul (R := k)
          have ht : ∀ z, t z = ∑ r ∈ (ℛ k z).index, D.alpha ((ℛ k z).right r) • (ℛ k z).left r :=
            fun z => (repr_eval _ z).symm
          simp_rw [← ht]
          exact sum_counit_left t b
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
        (D.alpha ((ℛ k y).left i) * D.alpha ((ℛ k ((ℛ k y).right i)).left j)) •
          (D.g *
            (∑ l ∈ (ℛ k ((ℛ k ((ℛ k y).right i)).right j)).index,
              ∑ r ∈ (ℛ k ((ℛ k ((ℛ k ((ℛ k y).right i)).right j)).right l)).index,
                (algConvInv D.alpha ((ℛ k ((ℛ k ((ℛ k y).right i)).right j)).left l) *
                  D.alpha ((ℛ k ((ℛ k ((ℛ k ((ℛ k y).right i)).right j)).right l)).right r)) •
                  (ℛ k ((ℛ k ((ℛ k ((ℛ k y).right i)).right j)).right l)).left r) *
            antipode k D.g)
      = D.alpha ((ℛ k y).left i) •
          (D.g *
            (∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
              D.alpha ((ℛ k ((ℛ k y).right i)).left j) •
                (∑ l ∈ (ℛ k ((ℛ k ((ℛ k y).right i)).right j)).index,
                  ∑ r ∈ (ℛ k ((ℛ k ((ℛ k ((ℛ k y).right i)).right j)).right l)).index,
                    (algConvInv D.alpha ((ℛ k ((ℛ k ((ℛ k y).right i)).right j)).left l) *
                      D.alpha ((ℛ k ((ℛ k ((ℛ k ((ℛ k y).right i)).right j)).right l)).right r)) •
                      (ℛ k ((ℛ k ((ℛ k ((ℛ k y).right i)).right j)).right l)).left r)) *
            antipode k D.g) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul]
    _ = D.alpha ((ℛ k y).left i) •
          (D.g *
            (∑ r ∈ (ℛ k ((ℛ k y).right i)).index,
              D.alpha ((ℛ k ((ℛ k y).right i)).right r) • (ℛ k ((ℛ k y).right i)).left r) *
            antipode k D.g) := by rw [hinner]
    _ = D.g *
          (∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
            (D.alpha ((ℛ k y).left i) * D.alpha ((ℛ k ((ℛ k y).right i)).right j)) •
              (ℛ k ((ℛ k y).right i)).left j) *
          antipode k D.g := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]

/-- Formula for `μ^(2r)(y)` by induction on `r`. -/
lemma nakayama_pow_two_mul (r : ℕ) (y : A) :
    ((nakayamaEquiv D) ^ (2 * r)) y =
      D.g ^ r *
        (∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
          (algConvPow D.alpha r ((ℛ k y).left i) *
            algConvPow D.alpha r ((ℛ k ((ℛ k y).right i)).right j)) •
            (ℛ k ((ℛ k y).right i)).left j) *
        (antipode k D.g) ^ r := by
  induction r generalizing y with
  | zero =>
    simp only [mul_zero, pow_zero, AlgEquiv.one_apply, one_mul, mul_one, algConvPow,
      Bialgebra.counitAlgHom_apply]
    calc
      y = ∑ i ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).left i) • (ℛ k y).right i :=
          (Coalgebra.sum_counit_smul (ℛ k y)).symm
      _ = ∑ i ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).left i) •
            (∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
              counit (R := k) ((ℛ k ((ℛ k y).right i)).right j) •
                (ℛ k ((ℛ k y).right i)).left j) := by
          refine Finset.sum_congr rfl fun i _ => by rw [sum_smul_counit]
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => smul_smul _ _ _
  | succ r ih =>
    have hpow : (nakayamaEquiv D) ^ (2 * (r + 1)) =
        (nakayamaEquiv D) ^ 2 * (nakayamaEquiv D) ^ (2 * r) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, AlgEquiv.mul_apply, ih y]
    have hsq : ((nakayamaEquiv D) ^ 2) = (nakayamaEquiv D) * (nakayamaEquiv D) := sq _
    rw [hsq, AlgEquiv.mul_apply]
    change nakayamaHom D (nakayamaHom D _) = _
    -- First show `nakayamaHom D (nakayamaHom D (g^r * z * S(g)^r)) = g^(r+1) * (...) * S(g)^(r+1)`
    have hμ_g : nakayamaHom D D.g = D.alpha D.g • D.g := by
      let m : A →ₗ[k] A →ₗ[k] A :=
        LinearMap.mk₂ k (fun u v => D.alpha u • antipode k (antipode k v))
          (fun u₁ u₂ v => by simp [add_smul])
          (fun c u v => by simp [smul_smul])
          (fun u v₁ v₂ => by simp [smul_add])
          (fun c u v => by simp [smul_smul, mul_comm])
      change ∑ i ∈ (ℛ k D.g).index, m ((ℛ k D.g).left i) ((ℛ k D.g).right i) = _
      rw [repr_eval, D.g_comul, TensorProduct.lift.tmul]
      simp [m, antipode_sq_g D]
    have hμ_Sg : nakayamaHom D (antipode k D.g) = (D.alpha D.g)⁻¹ • antipode k D.g := by
      have h1 : nakayamaHom D D.g * nakayamaHom D (antipode k D.g) = 1 := by
        rw [← map_mul, g_mul_antipode_g D, map_one]
      have hα_ne : D.alpha D.g ≠ 0 := by
        intro h0
        have : D.alpha (D.g * antipode k D.g) = 0 := by rw [map_mul, h0, zero_mul]
        rw [g_mul_antipode_g D, map_one] at this
        exact one_ne_zero this
      rw [hμ_g, smul_mul_assoc] at h1
      have h2 := congrArg (fun t => (D.alpha D.g)⁻¹ • (antipode k D.g * t)) h1
      rw [mul_one, mul_smul_comm, ← mul_assoc, antipode_g_mul_g D, one_mul,
        smul_smul, inv_mul_cancel₀ hα_ne, one_smul] at h2
      exact h2
    have hα_ne : D.alpha D.g ≠ 0 := by
      intro h0
      have : D.alpha (D.g * antipode k D.g) = 0 := by rw [map_mul, h0, zero_mul]
      rw [g_mul_antipode_g D, map_one] at this
      exact one_ne_zero this
    -- Now `μ²(g^r * z * S(g)^r) = g^r * μ²(z) * S(g)^r`!
    have hconj : ∀ z : A,
        nakayamaHom D (nakayamaHom D (D.g ^ r * z * (antipode k D.g) ^ r)) =
          D.g ^ r * nakayamaHom D (nakayamaHom D z) * (antipode k D.g) ^ r := by
      intro z
      simp only [map_mul, map_pow, hμ_g, hμ_Sg, map_smul, smul_pow, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      have hc2 : ((D.alpha D.g)⁻¹ ^ r * D.alpha D.g ^ r * ((D.alpha D.g)⁻¹ ^ r * D.alpha D.g ^ r)) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hα_ne, one_pow, one_mul]
      rw [hc2, one_smul]
    rw [hconj]
    -- Apply `nakayama_sq` to the inner sum and combine convolution powers!
    let inner (γ : A →ₐ[k] k) (z : A) : A :=
      ∑ i ∈ (ℛ k z).index, ∑ j ∈ (ℛ k ((ℛ k z).right i)).index,
        (γ ((ℛ k z).left i) * γ ((ℛ k ((ℛ k z).right i)).right j)) •
          (ℛ k ((ℛ k z).right i)).left j
    -- Combine convolution powers using `L` and `R` directly
    have hpow_comm : ∀ n : ℕ, algConvMul (algConvPow D.alpha n) D.alpha = algConvPow D.alpha (n + 1) := by
      intro n
      induction n with
      | zero => simp [algConvPow, algConvMul_counit_left, algConvMul_counit_right]
      | succ n ihn =>
        change algConvMul (algConvMul D.alpha (algConvPow D.alpha n)) D.alpha =
          algConvMul D.alpha (algConvPow D.alpha (n + 1))
        rw [algConvMul_assoc, ihn]
    change D.g ^ r * nakayamaHom D (nakayamaHom D (inner (algConvPow D.alpha r) y)) *
      (antipode k D.g) ^ r = D.g ^ (r + 1) * inner (algConvPow D.alpha (r + 1)) y * (antipode k D.g) ^ (r + 1)
    rw [nakayama_sq D (inner (algConvPow D.alpha r) y)]
    have hstep : inner D.alpha (inner (algConvPow D.alpha r) y) = inner (algConvPow D.alpha (r + 1)) y := by
      let L (γ : A →ₐ[k] k) : A →ₗ[k] A :=
        TensorProduct.lift
          (LinearMap.mk₂ k (fun u v => γ u • v)
            (fun u₁ u₂ v => by simp [add_smul]) (fun c u v => by simp [smul_smul])
            (fun u v₁ v₂ => by simp [smul_add]) (fun c u v => by exact smul_comm _ _ _)) ∘ₗ comul (R := k)
      let R (γ : A →ₐ[k] k) : A →ₗ[k] A :=
        TensorProduct.lift
          (LinearMap.mk₂ k (fun u v => γ v • u)
            (fun u₁ u₂ v => by simp [smul_add]) (fun c u v => by exact smul_comm _ _ _)
            (fun u v₁ v₂ => by simp [add_smul]) (fun c u v => by simp [smul_smul])) ∘ₗ comul (R := k)
      have hinner_LR : ∀ (γ : A →ₐ[k] k) (w : A), inner γ w = L γ (R γ w) := by
        intro γ w
        have hR : R γ w = ∑ i ∈ (ℛ k w).index, γ ((ℛ k w).right i) • (ℛ k w).left i := by
          dsimp only [R, LinearMap.comp_apply]; rw [← repr_eval]; rfl
        have hL : ∀ u, L γ u = ∑ j ∈ (ℛ k u).index, γ ((ℛ k u).left j) • (ℛ k u).right j := fun u => by
          dsimp only [L, LinearMap.comp_apply]; rw [← repr_eval]; rfl
        rw [hR, map_sum]
        let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
          { toFun := fun u =>
              LinearMap.mk₂ k (fun v w => (γ u * γ w) • v)
                (fun v₁ v₂ w => by simp [smul_add]) (fun c v w => by exact smul_comm _ _ _)
                (fun v w₁ w₂ => by simp [mul_add, add_smul]) (fun c v w => by simp [mul_left_comm, smul_smul])
            map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, add_smul]
            map_smul' := fun c u => by ext v w; simp [mul_assoc, smul_smul] }
        have hRHS :
            ∑ i ∈ (ℛ k w).index, L γ (γ ((ℛ k w).right i) • (ℛ k w).left i) =
            ∑ i ∈ (ℛ k w).index, ∑ j ∈ (ℛ k ((ℛ k w).left i)).index,
              g3 ((ℛ k ((ℛ k w).left i)).left j) ((ℛ k ((ℛ k w).left i)).right j) ((ℛ k w).right i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hL, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [g3, smul_smul, mul_comm]
        rw [hRHS, coassoc_eval g3 w]
        rfl
      have hL_comp : ∀ (γ₁ γ₂ : A →ₐ[k] k) (w : A), L γ₁ (L γ₂ w) = L (algConvMul γ₂ γ₁) w := by
        intro γ₁ γ₂ w
        have hL : ∀ (γ : A →ₐ[k] k) (u : A), L γ u = ∑ j ∈ (ℛ k u).index, γ ((ℛ k u).left j) • (ℛ k u).right j :=
          fun γ u => by dsimp only [L, LinearMap.comp_apply]; rw [← repr_eval]; rfl
        rw [hL γ₂ w, map_sum]
        let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
          { toFun := fun u =>
              LinearMap.mk₂ k (fun v w => (γ₂ u * γ₁ v) • w)
                (fun v₁ v₂ w => by simp [mul_add, add_smul]) (fun c v w => by simp [mul_left_comm, smul_smul])
                (fun v w₁ w₂ => by simp [smul_add]) (fun c v w => by exact smul_comm _ _ _)
            map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, add_smul]
            map_smul' := fun c u => by ext v w; simp [mul_assoc, smul_smul] }
        have h1 :
            ∑ i ∈ (ℛ k w).index, L γ₁ (γ₂ ((ℛ k w).left i) • (ℛ k w).right i) =
            ∑ i ∈ (ℛ k w).index, ∑ j ∈ (ℛ k ((ℛ k w).right i)).index,
              g3 ((ℛ k w).left i) ((ℛ k ((ℛ k w).right i)).left j) ((ℛ k ((ℛ k w).right i)).right j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hL, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [g3, smul_smul]
        rw [h1, ← coassoc_eval g3 w, hL]
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
      have hR_comp : ∀ (γ₁ γ₂ : A →ₐ[k] k) (w : A), R γ₁ (R γ₂ w) = R (algConvMul γ₁ γ₂) w := by
        intro γ₁ γ₂ w
        have hR : ∀ (γ : A →ₐ[k] k) (u : A), R γ u = ∑ j ∈ (ℛ k u).index, γ ((ℛ k u).right j) • (ℛ k u).left j :=
          fun γ u => by dsimp only [R, LinearMap.comp_apply]; rw [← repr_eval]; rfl
        rw [hR γ₂ w, map_sum]
        let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
          { toFun := fun u =>
              LinearMap.mk₂ k (fun v w => (γ₁ v * γ₂ w) • u)
                (fun v₁ v₂ w => by simp [add_mul, add_smul]) (fun c v w => by simp [mul_assoc, smul_smul])
                (fun v w₁ w₂ => by simp [mul_add, add_smul]) (fun c v w => by simp [mul_left_comm, smul_smul])
            map_add' := fun u₁ u₂ => by ext v w; simp [smul_add]
            map_smul' := fun c u => by ext v w; exact smul_comm _ _ _ }
        have h1 :
            ∑ i ∈ (ℛ k w).index, R γ₁ (γ₂ ((ℛ k w).right i) • (ℛ k w).left i) =
            ∑ i ∈ (ℛ k w).index, ∑ j ∈ (ℛ k ((ℛ k w).left i)).index,
              g3 ((ℛ k ((ℛ k w).left i)).left j) ((ℛ k ((ℛ k w).left i)).right j) ((ℛ k w).right i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hR, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [g3, smul_smul, mul_comm]
        rw [h1, coassoc_eval g3 w, hR]
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
      have hLR_comm : ∀ (γ₁ γ₂ : A →ₐ[k] k) (w : A), R γ₁ (L γ₂ w) = L γ₂ (R γ₁ w) := by
        intro γ₁ γ₂ w
        have hL : ∀ (γ : A →ₐ[k] k) (u : A), L γ u = ∑ j ∈ (ℛ k u).index, γ ((ℛ k u).left j) • (ℛ k u).right j :=
          fun γ u => by dsimp only [L, LinearMap.comp_apply]; rw [← repr_eval]; rfl
        have hR : ∀ (γ : A →ₐ[k] k) (u : A), R γ u = ∑ j ∈ (ℛ k u).index, γ ((ℛ k u).right j) • (ℛ k u).left j :=
          fun γ u => by dsimp only [R, LinearMap.comp_apply]; rw [← repr_eval]; rfl
        let g3 : A →ₗ[k] A →ₗ[k] A →ₗ[k] A :=
          { toFun := fun u =>
              LinearMap.mk₂ k (fun v w => (γ₂ u * γ₁ w) • v)
                (fun v₁ v₂ w => by simp [smul_add]) (fun c v w => by exact smul_comm _ _ _)
                (fun v w₁ w₂ => by simp [mul_add, add_smul]) (fun c v w => by simp [mul_left_comm, smul_smul])
            map_add' := fun u₁ u₂ => by ext v w; simp [add_mul, add_smul]
            map_smul' := fun c u => by ext v w; simp [mul_assoc, smul_smul] }
        have h1 : R γ₁ (L γ₂ w) =
            ∑ i ∈ (ℛ k w).index, ∑ j ∈ (ℛ k ((ℛ k w).right i)).index,
              g3 ((ℛ k w).left i) ((ℛ k ((ℛ k w).right i)).left j) ((ℛ k ((ℛ k w).right i)).right j) := by
          rw [hL, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hR, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [g3, smul_smul]
        have h2 : L γ₂ (R γ₁ w) =
            ∑ i ∈ (ℛ k w).index, ∑ j ∈ (ℛ k ((ℛ k w).left i)).index,
              g3 ((ℛ k ((ℛ k w).left i)).left j) ((ℛ k ((ℛ k w).left i)).right j) ((ℛ k w).right i) := by
          rw [hR, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hL, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [g3, smul_smul, mul_comm]
        rw [h1, h2, coassoc_eval g3 w]
      rw [hinner_LR D.alpha, hinner_LR (algConvPow D.alpha r), hLR_comm, hR_comp, hL_comp,
        hpow_comm r]
      exact (hinner_LR (algConvPow D.alpha (r + 1)) y).symm
    change D.g ^ r * (D.g * inner D.alpha (inner (algConvPow D.alpha r) y) * antipode k D.g) *
      (antipode k D.g) ^ r = _
    rw [hstep, pow_succ, pow_succ']
    simp only [mul_assoc]

/-- If `alpha^d = counit`, then `μ^(2d)(y) = g^d * y * S(g)^d` (inner!). -/
lemma nakayama_pow_two_mul_eq_conj {d : ℕ}
    (hd : algConvPow D.alpha d = Bialgebra.counitAlgHom k A) (y : A) :
    ((nakayamaEquiv D) ^ (2 * d)) y = D.g ^ d * y * (antipode k D.g) ^ d := by
  rw [nakayama_pow_two_mul D d y, hd]
  congr 1; congr 1
  simp only [Bialgebra.counitAlgHom_apply]
  calc
    ∑ i ∈ (ℛ k y).index, ∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
        (counit (R := k) ((ℛ k y).left i) *
          counit (R := k) ((ℛ k ((ℛ k y).right i)).right j)) •
          (ℛ k ((ℛ k y).right i)).left j
      = ∑ i ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).left i) •
          (∑ j ∈ (ℛ k ((ℛ k y).right i)).index,
            counit (R := k) ((ℛ k ((ℛ k y).right i)).right j) •
              (ℛ k ((ℛ k y).right i)).left j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => (smul_smul _ _ _).symm
    _ = ∑ i ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).left i) • (ℛ k y).right i := by
        refine Finset.sum_congr rfl fun i _ => by rw [sum_smul_counit]
    _ = y := Coalgebra.sum_counit_smul (ℛ k y)

/-- `counit ∘ μ^r = alpha^r`. -/
lemma counit_comp_nakayama_pow (r : ℕ) (a : A) :
    counit (R := k) (((nakayamaEquiv D) ^ r) a) = algConvPow D.alpha r a := by
  have hstep : ∀ (γ : A →ₐ[k] k) (x : A), γ (nakayamaHom D x) = algConvMul D.alpha γ x := by
    intro γ x
    change γ (∑ i ∈ (ℛ k x).index, D.alpha ((ℛ k x).left i) • antipode k (antipode k ((ℛ k x).right i))) =
      ∑ i ∈ (ℛ k x).index, D.alpha ((ℛ k x).left i) * γ ((ℛ k x).right i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, algHom_antipode_sq, smul_eq_mul]
  induction r generalizing a with
  | zero => simp [algConvPow]
  | succ r ih =>
    have hpow : ((nakayamaEquiv D) ^ (r + 1)) a = ((nakayamaEquiv D) ^ r) (nakayamaHom D a) := by
      rw [pow_succ, AlgEquiv.mul_apply]; rfl
    rw [hpow, ih (nakayamaHom D a)]
    exact hstep (algConvPow D.alpha r) a

end RadfordS4

section ModuleDuality

variable {k A : Type} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- Twisting a left `A`-module `M` by a `k`-algebra automorphism `τ : A ≃ₐ[k] A`. -/
structure Twist (τ : A ≃ₐ[k] A) (M : Type) where
  val : M

instance instAddCommGroupTwist (τ : A ≃ₐ[k] A) (M : Type) [AddCommGroup M] :
    AddCommGroup (Twist τ M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := congrArg Twist.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg Twist.mk (zero_add x.val)
  add_zero x := congrArg Twist.mk (add_zero x.val)
  nsmul_zero x := congrArg Twist.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg Twist.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg Twist.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg Twist.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg Twist.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg Twist.mk (neg_add_cancel x.val)
  add_comm x y := congrArg Twist.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg Twist.mk (sub_eq_add_neg x.val y.val)

instance instModuleTwist (τ : A ≃ₐ[k] A) (M : Type) [AddCommGroup M] [Module A M] :
    Module A (Twist τ M) where
  smul a x := ⟨(τ a) • x.val⟩
  one_smul x := congrArg Twist.mk (by rw [map_one, one_smul])
  mul_smul a b x := congrArg Twist.mk (by rw [map_mul, mul_smul]; rfl)
  smul_zero a := congrArg Twist.mk (smul_zero (τ a))
  smul_add a x y := congrArg Twist.mk (smul_add (τ a) x.val y.val)
  add_smul a b x := congrArg Twist.mk (by rw [map_add, add_smul]; rfl)
  zero_smul x := congrArg Twist.mk (by rw [map_zero, zero_smul])

/-- Order isomorphism between submodules of `M` and submodules of `Twist τ M`. -/
def twistSubmoduleOrderIso (τ : A ≃ₐ[k] A) (M : Type) [AddCommGroup M] [Module A M] :
    Submodule A M ≃o Submodule A (Twist τ M) where
  toFun N :=
    { carrier := { x : Twist τ M | x.val ∈ N }
      add_mem' := fun hx hy => N.add_mem hx hy
      zero_mem' := N.zero_mem
      smul_mem' := fun a _ hm => N.smul_mem (τ a) hm }
  invFun N :=
    { carrier := { x : M | (⟨x⟩ : Twist τ M) ∈ N }
      add_mem' := fun hx hy => N.add_mem hx hy
      zero_mem' := N.zero_mem
      smul_mem' := fun a x hm => by
        have h := N.smul_mem (τ.symm a) hm
        change (⟨(τ (τ.symm a)) • x⟩ : Twist τ M) ∈ N at h
        rwa [τ.apply_symm_apply] at h }
  left_inv N := by ext x; rfl
  right_inv N := by ext ⟨x⟩; rfl
  map_rel_iff' := ⟨fun h x hx => h (show (⟨x⟩ : Twist τ M) ∈ _ from hx), fun h ⟨x⟩ hx => h hx⟩

lemma isSimpleModule_twist (τ : A ≃ₐ[k] A) (M : Type) [AddCommGroup M] [Module A M]
    (hM : IsSimpleModule A M) : IsSimpleModule A (Twist τ M) := by
  have : IsSimpleOrder (Submodule A M) := (isSimpleModule_iff A M).mp hM
  rw [isSimpleModule_iff]
  exact (twistSubmoduleOrderIso τ M).symm.isSimpleOrder

def twistCongr (τ : A ≃ₐ[k] A) {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) : Twist τ M ≃ₗ[A] Twist τ N where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := congrArg Twist.mk (e.left_inv x.val)
  right_inv y := congrArg Twist.mk (e.right_inv y.val)
  map_add' x y := congrArg Twist.mk (e.map_add x.val y.val)
  map_smul' a x := congrArg Twist.mk (e.map_smul (τ a) x.val)

def twistComp (τ₁ τ₂ : A ≃ₐ[k] A) (M : Type) [AddCommGroup M] [Module A M] :
    Twist τ₁ (Twist τ₂ M) ≃ₗ[A] Twist (τ₁.trans τ₂) M where
  toFun x := ⟨x.val.val⟩
  invFun x := ⟨⟨x.val⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twistOne (M : Type) [AddCommGroup M] [Module A M] :
    Twist (1 : A ≃ₐ[k] A) M ≃ₗ[A] M where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `τ(a) = u * a * u⁻¹` is inner, then `Twist τ M ≃ₗ[A] M`. -/
def twistInnerEquiv (τ : A ≃ₐ[k] A) (u v : A) (huv : u * v = 1) (hvu : v * u = 1)
    (hτ : ∀ a : A, τ a = u * a * v)
    (M : Type) [AddCommGroup M] [Module A M] :
    Twist τ M ≃ₗ[A] M where
  toFun m := v • m.val
  invFun m := ⟨u • m⟩
  left_inv m := congrArg Twist.mk (by dsimp only; rw [← mul_smul, huv, one_smul])
  right_inv m := by dsimp only; rw [← mul_smul, hvu, one_smul]
  map_add' m₁ m₂ := smul_add v m₁.val m₂.val
  map_smul' a m := by
    change v • ((τ a) • m.val) = a • (v • m.val)
    rw [hτ a, ← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, hvu, one_mul]

/-- The Frobenius isomorphism `Hom_A(M, A) ≃ₗ[k] Hom_k(M, k)` induced by `lam`. -/
noncomputable def frobeniusHomEquiv (D : HopfIntegralData k A) (M : Type)
    [AddCommGroup M] [Module A M] :
    letI : Module k M := Module.compHom M (algebraMap k A)
    (M →ₗ[A] A) ≃ₗ[k] (M →ₗ[k] k) := by
  letI : Module k M := Module.compHom M (algebraMap k A)
  have hsmul : ∀ (c : k) (m : M), c • m = (algebraMap k A c) • m := fun _ _ => rfl
  -- `ψ : A ≃ₗ[k] A*` via `a ↦ (x ↦ lam(x * a))`
  let ψLin : A →ₗ[k] Module.Dual k A :=
    { toFun := fun a =>
        { toFun := fun x => D.lam (x * a)
          map_add' := fun x₁ x₂ => by simp [add_mul]
          map_smul' := fun c x => by simp }
      map_add' := fun a₁ a₂ => by ext x; simp [mul_add]
      map_smul' := fun c a => by ext x; simp }
  have hψ_inj : Function.Injective ψLin := by
    intro a₁ a₂ h
    apply sub_eq_zero.mp
    apply D.lam_nondeg_right (a₁ - a₂)
    intro x
    have h1 := LinearMap.congr_fun h x
    change D.lam (x * a₁) = D.lam (x * a₂) at h1
    rw [mul_sub, map_sub, sub_eq_zero]
    exact h1
  have hψ_surj : Function.Surjective ψLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hψ_inj
  let ψ : A ≃ₗ[k] Module.Dual k A := LinearEquiv.ofBijective ψLin ⟨hψ_inj, hψ_surj⟩
  let toFun : (M →ₗ[A] A) →ₗ[k] (M →ₗ[k] k) :=
    { toFun := fun φ =>
        { toFun := fun m => D.lam (φ m)
          map_add' := fun m₁ m₂ => by simp
          map_smul' := fun c m => by
            rw [hsmul, φ.map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul, RingHom.id_apply] }
      map_add' := fun φ₁ φ₂ => by ext m; simp
      map_smul' := fun c φ => by
        ext m
        change D.lam (c • φ m) = c * D.lam (φ m)
        rw [map_smul, smul_eq_mul] }
  let invFun : (M →ₗ[k] k) →ₗ[k] (M →ₗ[A] A) :=
    { toFun := fun f =>
        { toFun := fun m => ψ.symm
            { toFun := fun x => f (x • m)
              map_add' := fun x₁ x₂ => by simp [add_smul]
              map_smul' := fun c x => by
                rw [Algebra.smul_def, mul_smul, ← hsmul, f.map_smul, RingHom.id_apply] }
          map_add' := fun m₁ m₂ => by
            apply ψ.injective; ext x
            simp only [LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply]
            change f (x • (m₁ + m₂)) = f (x • m₁) + f (x • m₂)
            rw [smul_add, map_add]
          map_smul' := fun a m => by
            apply ψ.injective; ext x
            simp only [LinearEquiv.apply_symm_apply]
            change f (x • (a • m)) = D.lam (x * (a * ψ.symm _))
            rw [← mul_assoc]
            have h1 : D.lam ((x * a) * ψ.symm
                { toFun := fun y => f (y • m)
                  map_add' := fun y₁ y₂ => by simp [add_smul]
                  map_smul' := fun c y => by
                    rw [Algebra.smul_def, mul_smul, ← hsmul, f.map_smul, RingHom.id_apply] }) =
                f ((x * a) • m) := by
              have h2 := LinearMap.congr_fun (ψ.apply_symm_apply
                { toFun := fun y => f (y • m)
                  map_add' := fun y₁ y₂ => by simp [add_smul]
                  map_smul' := fun c y => by
                    rw [Algebra.smul_def, mul_smul, ← hsmul, f.map_smul, RingHom.id_apply] }) (x * a)
              exact h2
            rw [h1, mul_smul] }
      map_add' := fun f₁ f₂ => by
        ext m; apply ψ.injective; ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, map_add,
          LinearMap.add_apply]
      map_smul' := fun c f => by
        ext m; apply ψ.injective; ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
          LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul] }
  refine LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext fun f => ?_) (LinearMap.ext fun φ => ?_)
  · ext m
    have h1 := LinearMap.congr_fun (ψ.apply_symm_apply
      { toFun := fun y => f (y • m)
        map_add' := fun y₁ y₂ => by simp [add_smul]
        map_smul' := fun c y => by
          rw [Algebra.smul_def, mul_smul, ← hsmul, f.map_smul, RingHom.id_apply] }) (1 : A)
    change D.lam (1 * invFun f m) = f (1 • m) at h1
    rwa [one_mul, one_smul] at h1
  · ext m
    apply ψ.injective; ext x
    have h1 := LinearMap.congr_fun (ψ.apply_symm_apply
      { toFun := fun y => D.lam (φ (y • m))
        map_add' := fun y₁ y₂ => by simp [add_smul]
        map_smul' := fun c y => by
          rw [Algebra.smul_def, mul_smul, φ.map_smul, smul_eq_mul, ← Algebra.smul_def,
            map_smul, RingHom.id_apply] }) x
    change D.lam (x * invFun (toFun φ) m) = D.lam (φ (x • m)) at h1
    change D.lam (x * invFun (toFun φ) m) = D.lam (x * φ m)
    rw [h1, φ.map_smul, smul_eq_mul]

lemma frobeniusHomEquiv_apply (D : HopfIntegralData k A) (M : Type)
    [AddCommGroup M] [Module A M] (φ : M →ₗ[A] A) (m : M) :
    frobeniusHomEquiv D M φ m = D.lam (φ m) := rfl

/-- Right-multiplication compatibility of `frobeniusHomEquiv`:
`Θ(φ · a)(m) = Θ(φ)(μ(a) • m)`. -/
lemma frobeniusHomEquiv_mul_right (D : HopfIntegralData k A) (M : Type)
    [AddCommGroup M] [Module A M] (φ : M →ₗ[A] A) (a : A) (m : M) :
    D.lam (φ m * a) = D.lam (φ (nakayamaHom D a • m)) := by
  rw [lam_mul_eq_lam_nakayama_mul D, ← smul_eq_mul, ← φ.map_smul]

/-- Every nonzero `A`-module `M` contains a simple submodule (since `A` is finite-dimensional over `k`). -/
lemma exists_simple_submodule_of_ne_zero (_D : HopfIntegralData k A) (M : Type) [AddCommGroup M] [Module A M]
    (x : M) (hx : x ≠ 0) :
    ∃ N : Submodule A M, IsSimpleModule A N ∧ N ≤ Submodule.span A {x} := by
  let : Module k M := Module.compHom M (algebraMap k A)
  have : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let surj : A →ₗ[k] Submodule.span A ({x} : Set M) :=
    { toFun := fun a => ⟨a • x, Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩
      map_add' := fun a b => by ext; simp [add_smul]
      map_smul' := fun c a => by
        ext; change (c • a) • x = (algebraMap k A c) • (a • x)
        rw [Algebra.smul_def, mul_smul] }
  have hsurj : Function.Surjective surj := by
    intro ⟨y, hy⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  have hfin : FiniteDimensional k ((Submodule.span A ({x} : Set M)).restrictScalars k) :=
    Module.Finite.of_surjective surj hsurj
  -- Choose a nonzero `A`-submodule of `span A {x}` of minimal `finrank` over `k`
  let S : Set ℕ := { d | ∃ N : Submodule A M, N ≤ Submodule.span A {x} ∧ N ≠ ⊥ ∧
    Module.finrank k (N.restrictScalars k) = d }
  have hSne : S.Nonempty := by
    refine ⟨Module.finrank k ((Submodule.span A ({x} : Set M)).restrictScalars k),
      Submodule.span A {x}, le_rfl, ?_, rfl⟩
    intro hbot
    have : x ∈ (⊥ : Submodule A M) := hbot ▸ Submodule.subset_span rfl
    exact hx ((Submodule.mem_bot A).mp this)
  classical
  let d := Nat.find hSne
  obtain ⟨N, hNle, hNne, hNd⟩ := Nat.find_spec hSne
  refine ⟨N, ?_, hNle⟩
  rw [isSimpleModule_iff]
  have : Nontrivial (Submodule A N) := by
    refine ⟨⟨⊥, ⊤, fun h => hNne ?_⟩⟩
    ext y
    simp only [Submodule.mem_bot]
    refine ⟨fun hy => ?_, fun hy => hy ▸ Submodule.zero_mem N⟩
    have hy' : (⟨y, hy⟩ : N) ∈ (⊥ : Submodule A N) := h ▸ Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot A).mp hy')
  refine ⟨fun K => ?_⟩
  by_cases hKbot : K = ⊥
  · left; exact hKbot
  · right
    by_contra hKtop
    let K' : Submodule A M := K.map N.subtype
    have hK'le : K' ≤ N := Submodule.map_subtype_le N K
    have hK'lt : K' < N := lt_of_le_of_ne hK'le fun heq => hKtop (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_top, iff_true]
      have : y ∈ K' := heq ▸ hy
      rcases this with ⟨⟨z, hz⟩, hzK, rfl⟩
      exact hzK)
    have hK'ne : K' ≠ ⊥ := fun h => hKbot (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_bot]
      refine ⟨fun hyK => ?_, fun hy0 => hy0 ▸ Submodule.zero_mem K⟩
      have : y ∈ K' := ⟨⟨y, hy⟩, hyK, rfl⟩
      rw [h] at this
      exact Subtype.ext ((Submodule.mem_bot A).mp this))
    have : FiniteDimensional k (N.restrictScalars k) :=
      Submodule.finiteDimensional_of_le (show N.restrictScalars k ≤ (Submodule.span A {x}).restrictScalars k from hNle)
    have hlt : Module.finrank k (K'.restrictScalars k) < Module.finrank k (N.restrictScalars k) :=
      Submodule.finrank_lt_finrank_of_lt (show K'.restrictScalars k < N.restrictScalars k from hK'lt)
    have hmem : Module.finrank k (K'.restrictScalars k) ∈ S :=
      ⟨K', hK'le.trans hNle, hK'ne, rfl⟩
    exact Nat.find_min hSne (hNd ▸ hlt) hmem

/-- If `socle A M` is simple, then `M` embeds into `A`, hence `FiniteDimensional k M`. -/
lemma finiteDimensional_of_simple_socle (D : HopfIntegralData k A) (M : Type)
    [AddCommGroup M] [Module A M]
    (hsoc : IsSimpleModule A (socle A M)) :
    letI : Module k M := Module.compHom M (algebraMap k A)
    FiniteDimensional k M := by
  let : Module k M := Module.compHom M (algebraMap k A)
  have : IsSimpleOrder (Submodule A (socle A M)) := (isSimpleModule_iff A (socle A M)).mp hsoc
  -- `socle A M` is nontrivial since it is simple
  have hne : socle A M ≠ ⊥ := by
    intro hbot
    have hsub : Subsingleton (socle A M) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.1 ∈ (⊥ : Submodule A M) := hbot ▸ a.2
      have hb : b.1 ∈ (⊥ : Submodule A M) := hbot ▸ b.2
      rw [(Submodule.mem_bot A).mp ha, (Submodule.mem_bot A).mp hb]
    have hbt : (⊥ : Submodule A (socle A M)) = ⊤ := by
      ext y; simp only [Submodule.mem_bot, Submodule.mem_top, iff_true]
      exact hsub.elim y 0
    exact bot_ne_top hbt
  obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ socle A M, u ≠ 0 := by
    by_contra h; push Not at h
    apply hne; ext y; simp only [Submodule.mem_bot]
    exact ⟨fun hy => h y hy, fun hy => hy ▸ Submodule.zero_mem _⟩
  -- Pick a `k`-linear functional `f : M →ₗ[k] k` with `f u ≠ 0`
  obtain ⟨f, hf⟩ : ∃ f : M →ₗ[k] k, f u ≠ 0 := by
    have hsp := Submodule.exists_isCompl (Submodule.span k ({u} : Set M))
    rcases hsp with ⟨W, hW⟩
    let p : M →ₗ[k] Submodule.span k ({u} : Set M) := Submodule.projectionOnto _ W hW
    let g : Submodule.span k ({u} : Set M) →ₗ[k] k :=
      (LinearEquiv.toSpanNonzeroSingleton k M u hu_ne).symm.toLinearMap
    refine ⟨g.comp p, ?_⟩
    have hp : p u = ⟨u, Submodule.subset_span rfl⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨u, Submodule.subset_span rfl⟩
    have hg : g ⟨u, Submodule.subset_span rfl⟩ = 1 := by
      apply (LinearEquiv.toSpanNonzeroSingleton k M u hu_ne).injective
      change (LinearEquiv.toSpanNonzeroSingleton k M u hu_ne)
        ((LinearEquiv.toSpanNonzeroSingleton k M u hu_ne).symm ⟨u, Submodule.subset_span rfl⟩) = _
      rw [LinearEquiv.apply_symm_apply]
      ext; simp [LinearEquiv.toSpanNonzeroSingleton]
    change g (p u) ≠ 0
    rw [hp, hg]
    exact one_ne_zero
  -- Let `φ : M →ₗ[A] A` correspond to `f` under `frobeniusHomEquiv D M`
  let φ : M →ₗ[A] A := (frobeniusHomEquiv D M).symm f
  have hφu : φ u ≠ 0 := by
    intro h0
    have h1 : D.lam (φ u) = f u := by
      have := LinearMap.congr_fun ((frobeniusHomEquiv D M).apply_symm_apply f) u
      exact this
    rw [h0, map_zero] at h1
    exact hf h1.symm
  -- Show `φ` is injective!
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    obtain ⟨x, hx_ker, hx_ne⟩ : ∃ x ∈ LinearMap.ker φ, x ≠ 0 := by
      by_contra h; push Not at h
      apply hker; ext y; simp only [Submodule.mem_bot]
      exact ⟨fun hy => h y hy, fun hy => hy ▸ Submodule.zero_mem _⟩
    obtain ⟨N, hN_simple, hN_le⟩ := exists_simple_submodule_of_ne_zero D M x hx_ne
    have : IsSimpleOrder (Submodule A N) := (isSimpleModule_iff A N).mp hN_simple
    have hN_soc : N ≤ socle A M := le_sSup hN_simple
    have hN_ker : N ≤ LinearMap.ker φ :=
      hN_le.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_ker))
    -- Since `socle A M` is simple and `N ≤ socle A M` is nonzero, `N = socle A M`!
    have hN_ne : N ≠ ⊥ := by
      intro hbot
      have hsub : Subsingleton N := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 ∈ (⊥ : Submodule A M) := hbot ▸ a.2
        have hb : b.1 ∈ (⊥ : Submodule A M) := hbot ▸ b.2
        rw [(Submodule.mem_bot A).mp ha, (Submodule.mem_bot A).mp hb]
      have hbt : (⊥ : Submodule A N) = ⊤ := by
        ext y; simp only [Submodule.mem_bot, Submodule.mem_top, iff_true]
        exact hsub.elim y 0
      exact bot_ne_top hbt
    let N' : Submodule A (socle A M) := N.comap (socle A M).subtype
    have hN'_ne : N' ≠ ⊥ := by
      intro hbot
      apply hN_ne; ext y; simp only [Submodule.mem_bot]
      refine ⟨fun hy => ?_, fun hy => hy ▸ Submodule.zero_mem _⟩
      have hy' : (⟨y, hN_soc hy⟩ : socle A M) ∈ N' := hy
      rw [hbot] at hy'
      exact congrArg Subtype.val ((Submodule.mem_bot A).mp hy')
    have hN'_top : N' = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N').resolve_left hN'_ne
    have hu_N : u ∈ N := by
      have : (⟨u, hu_mem⟩ : socle A M) ∈ N' := hN'_top ▸ Submodule.mem_top
      exact this
    exact hφu (hN_ker hu_N)
  -- `φ` is `k`-linear and injective into finite-dimensional `A`!
  let φk : M →ₗ[k] A :=
    { toFun := φ
      map_add' := φ.map_add'
      map_smul' := fun c m => by
        change φ ((algebraMap k A c) • m) = c • φ m
        rw [φ.map_smul, smul_eq_mul, ← Algebra.smul_def] }
  exact FiniteDimensional.of_injective φk hφ_inj

/-- Fitting's Lemma for an endomorphism of a finite-dimensional `k`-vector space. -/
lemma fitting_decomposition {M : Type} [AddCommGroup M] [Module A M]
    (hfin : letI : Module k M := Module.compHom M (algebraMap k A); FiniteDimensional k M)
    (e : M →ₗ[A] M) :
    ∃ m : ℕ, 0 < m ∧ IsCompl (LinearMap.ker (e ^ m)) (LinearMap.range (e ^ m)) := by
  let : Module k M := Module.compHom M (algebraMap k A)
  have : IsScalarTower k A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : FiniteDimensional k M := hfin
  let d := Module.finrank k M
  let m := d + 1
  -- For `m = d + 1`, `ker (e^m) = ker (e^(m + m))` because `ker (e^n)` is an ascending chain in `M`!
  have hker_stab : LinearMap.ker (e ^ (m + m)) = LinearMap.ker (e ^ m) := by
    have hmono : ∀ i, LinearMap.ker (e ^ i) ≤ LinearMap.ker (e ^ (i + 1)) := fun i x hx => by
      simp only [LinearMap.mem_ker, Module.End.pow_apply] at hx ⊢
      rw [Function.iterate_succ_apply', hx, map_zero]
    have hex : ∃ i ≤ d, LinearMap.ker (e ^ i) = LinearMap.ker (e ^ (i + 1)) := by
      by_contra hall
      push Not at hall
      have hstrict : ∀ i ≤ d,
          Module.finrank k ((LinearMap.ker (e ^ i)).restrictScalars k) <
          Module.finrank k ((LinearMap.ker (e ^ (i + 1))).restrictScalars k) := fun i hi =>
        Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (hmono i) (fun h => hall i hi (by ext z; exact SetLike.ext_iff.mp h z)))
      have hge : ∀ i ≤ d + 1, i ≤ Module.finrank k ((LinearMap.ker (e ^ i)).restrictScalars k) := by
        intro i hi
        induction i with
        | zero => exact Nat.zero_le _
        | succ i ih =>
          have h1 := ih (by omega)
          have h2 := hstrict i (by omega)
          omega
      have htop := hge (d + 1) le_rfl
      have hle : Module.finrank k ((LinearMap.ker (e ^ (d + 1))).restrictScalars k) ≤ d :=
        Submodule.finrank_le _
      omega
    rcases hex with ⟨i, hi, heq⟩
    have hconst : ∀ r : ℕ, LinearMap.ker (e ^ (i + r)) = LinearMap.ker (e ^ i) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        apply le_antisymm
        · intro x hx
          have h1 : e x ∈ LinearMap.ker (e ^ (i + r)) := by
            simp only [LinearMap.mem_ker, Module.End.pow_apply] at hx ⊢
            rw [← Function.iterate_succ_apply]
            exact hx
          rw [ih] at h1
          have h2 : x ∈ LinearMap.ker (e ^ (i + 1)) := by
            simp only [LinearMap.mem_ker, Module.End.pow_apply] at h1 ⊢
            rw [Function.iterate_succ_apply]
            exact h1
          rwa [← heq] at h2
        · intro x hx
          have : LinearMap.ker (e ^ i) ≤ LinearMap.ker (e ^ (i + (r + 1))) := by
            rw [← ih]
            exact hmono (i + r)
          exact this hx
    have h1 := hconst (m - i)
    have h2 := hconst (m + m - i)
    have hd1 : i + (m - i) = m := by omega
    have hd2 : i + (m + m - i) = m + m := by omega
    rw [hd1] at h1; rw [hd2] at h2
    rw [h2, h1]
  refine ⟨m, Nat.succ_pos d, ?_⟩
  have hdisj : Disjoint (LinearMap.ker (e ^ m)) (LinearMap.range (e ^ m)) := by
    rw [Submodule.disjoint_def]
    intro x hx_ker hx_ran
    rcases hx_ran with ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (e ^ (m + m)) := by
      simp only [LinearMap.mem_ker, Module.End.pow_apply] at hx_ker ⊢
      rw [Function.iterate_add_apply]
      exact hx_ker
    rw [hker_stab] at hy
    exact LinearMap.mem_ker.mp hy
  let ek : M →ₗ[k] M :=
    { toFun := (e ^ m : M →ₗ[A] M)
      map_add' := (e ^ m).map_add'
      map_smul' := fun c x => by
        change (e ^ m) ((algebraMap k A c) • x) = (algebraMap k A c) • (e ^ m) x
        exact (e ^ m).map_smul _ _ }
  have hcodisj : Codisjoint (LinearMap.ker (e ^ m)) (LinearMap.range (e ^ m)) := by
    rw [codisjoint_iff]
    have hker_eq : (LinearMap.ker (e ^ m)).restrictScalars k = LinearMap.ker ek := rfl
    have hran_eq : (LinearMap.range (e ^ m)).restrictScalars k = LinearMap.range ek := rfl
    have hsup_eq : ((LinearMap.ker (e ^ m)) ⊔ (LinearMap.range (e ^ m))).restrictScalars k =
        LinearMap.ker ek ⊔ LinearMap.range ek := by
      ext y
      change y ∈ (LinearMap.ker (e ^ m)) ⊔ (LinearMap.range (e ^ m)) ↔
        y ∈ LinearMap.ker ek ⊔ LinearMap.range ek
      simp only [Submodule.mem_sup]; rfl
    have hsum : Module.finrank k (((LinearMap.ker (e ^ m)) ⊔ (LinearMap.range (e ^ m))).restrictScalars k) =
        Module.finrank k M := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        ((LinearMap.ker (e ^ m)).restrictScalars k) ((LinearMap.range (e ^ m)).restrictScalars k)
      have hinf : ((LinearMap.ker (e ^ m)).restrictScalars k) ⊓ ((LinearMap.range (e ^ m)).restrictScalars k) = ⊥ := by
        rw [← Submodule.restrictScalars_inf, hdisj.eq_bot]; rfl
      rw [hinf, finrank_bot, add_zero, hker_eq, hran_eq, add_comm] at h1
      rw [hsup_eq, h1]
      exact LinearMap.finrank_range_add_finrank_ker ek
    have htop_k : ((LinearMap.ker (e ^ m)) ⊔ (LinearMap.range (e ^ m))).restrictScalars k = ⊤ :=
      Submodule.eq_top_of_finrank_eq hsum
    ext x
    simp only [Submodule.mem_top, iff_true]
    change x ∈ ((LinearMap.ker (e ^ m)) ⊔ (LinearMap.range (e ^ m))).restrictScalars k
    rw [htop_k]
    trivial
  exact ⟨hdisj, hcodisj⟩

/-- If `P` is a finite-dimensional projective `A`-module and `M` is any `A`-module, then
a nonzero map `M →ₗ[A] P` gives a nonzero map `P →ₗ[A] Twist (nakayamaEquiv D) M`. -/
lemma exists_nonzero_hom_twist_of (D : HopfIntegralData k A) (P M : Type)
    [AddCommGroup P] [Module A P] [AddCommGroup M] [Module A M]
    (hP_proj : Projective (ModuleCat.of A P))
    (hP_fin : letI : Module k P := Module.compHom P (algebraMap k A); FiniteDimensional k P)
    (hf_ex : ∃ f : M →ₗ[A] P, f ≠ 0) :
    ∃ g : P →ₗ[A] Twist (nakayamaEquiv D) M, g ≠ 0 := by
  let : Module k P := Module.compHom P (algebraMap k A)
  let : Module k M := Module.compHom M (algebraMap k A)
  have : FiniteDimensional k P := hP_fin
  let r := Module.finrank k P
  let b := Module.finBasis k P
  let π : (Fin r → A) →ₗ[A] P :=
    { toFun := fun v => ∑ u : Fin r, v u • b u
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hπ_surj : Function.Surjective π := by
    intro p
    refine ⟨fun u => algebraMap k A (b.repr p u), ?_⟩
    change ∑ u : Fin r, (algebraMap k A (b.repr p u)) • b u = p
    exact b.sum_repr p
  have : Epi (ModuleCat.ofHom π) := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom π)).mpr hπ_surj
  obtain ⟨sCat, hsCat⟩ : ∃ s : ModuleCat.of A P ⟶ ModuleCat.of A (Fin r → A),
      s ≫ ModuleCat.ofHom π = 𝟙 (ModuleCat.of A P) :=
    ⟨Projective.factorThru (𝟙 (ModuleCat.of A P)) (ModuleCat.ofHom π),
      Projective.factorThru_comp _ _⟩
  let s : P →ₗ[A] (Fin r → A) := sCat.hom
  have hsπ : ∀ p : P, π (s p) = p := fun p =>
    congrArg (fun (h : ModuleCat.of A P ⟶ ModuleCat.of A P) => h.hom p) hsCat
  let e : Fin r → Fin r → A := fun u v => s (b u) v
  have hs_eq : ∀ (p : P) (v : Fin r), ∑ u : Fin r, s p u * e u v = s p v := by
    intro p v
    have h1 : s (π (s p)) v = s p v := by rw [hsπ p]
    dsimp only [π, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [map_sum] at h1
    simpa [e, map_smul, Pi.smul_apply, smul_eq_mul] using h1
  rcases hf_ex with ⟨f, hf⟩
  have hex_v : ∃ v : Fin r, ∃ m : M, s (f m) v ≠ 0 := by
    by_contra h; push Not at h
    apply hf; ext m
    rw [← hsπ (f m)]
    change ∑ v : Fin r, s (f m) v • b v = 0
    simp [h]
  rcases hex_v with ⟨v₀, m₀, hm₀⟩
  let ψ : Fin r → (M →ₗ[A] A) := fun v =>
    { toFun := fun m => s (f m) v
      map_add' := fun m₁ m₂ => by simp
      map_smul' := fun a m => by simp [smul_eq_mul] }
  have hψ_ne : ψ v₀ ≠ 0 := fun h => hm₀ (LinearMap.congr_fun h m₀)
  have hη_ne : frobeniusHomEquiv D M (ψ v₀) ≠ 0 := fun h =>
    hψ_ne ((frobeniusHomEquiv D M).injective (by simpa using h))
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : M, D.lam (s (f m₁) v₀) ≠ 0 := by
    by_contra h; push Not at h
    apply hη_ne; ext m; exact h m
  have hmat : ∀ (v : Fin r) (m : M),
      ∑ u : Fin r, D.lam (s (f (nakayamaHom D (e u v) • m)) u) = D.lam (s (f m) v) := by
    intro v m
    calc
      ∑ u : Fin r, D.lam (s (f (nakayamaHom D (e u v) • m)) u)
        = ∑ u : Fin r, D.lam (s (f m) u * e u v) := by
          refine Finset.sum_congr rfl fun u _ =>
            (frobeniusHomEquiv_mul_right D M (ψ u) (e u v) m).symm
      _ = D.lam (∑ u : Fin r, s (f m) u * e u v) := (map_sum _ _ _).symm
      _ = D.lam (s (f m) v) := by rw [hs_eq (f m) v]
  let g : P →ₗ[A] Twist (nakayamaEquiv D) M :=
    { toFun := fun p => ⟨(nakayamaHom D (s p v₀)) • m₁⟩
      map_add' := fun p₁ p₂ => congrArg Twist.mk (by
        rw [map_add, Pi.add_apply, map_add, add_smul])
      map_smul' := fun a p => congrArg Twist.mk (by
        change nakayamaHom D (s (a • p) v₀) • m₁ = (nakayamaEquiv D a) • (nakayamaHom D (s p v₀) • m₁)
        rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]
        rfl) }
  refine ⟨g, fun hg0 => hm₁ ?_⟩
  rw [← hmat v₀ m₁]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hgu : nakayamaHom D (e u v₀) • m₁ = 0 :=
    congrArg Twist.val (LinearMap.congr_fun hg0 (b u))
  rw [hgu, map_zero, map_zero, Pi.zero_apply, map_zero]

end ModuleDuality

section MainDisproof

open Coalgebra Bialgebra HopfAlgebra

/-- The permutation `(0 1 2)(3 4 5 6)` on `Fin 7`. -/
def σ7 : Equiv.Perm (Fin 7) where
  toFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨0, by omega⟩
    | ⟨3, _⟩ => ⟨4, by omega⟩
    | ⟨4, _⟩ => ⟨5, by omega⟩
    | ⟨5, _⟩ => ⟨6, by omega⟩
    | ⟨6, _⟩ => ⟨3, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨2, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨6, by omega⟩
    | ⟨4, _⟩ => ⟨3, by omega⟩
    | ⟨5, _⟩ => ⟨4, by omega⟩
    | ⟨6, _⟩ => ⟨5, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

lemma σ7_pow3_lt3 (i : Fin 7) (hi : i.val < 3) : (σ7 ^ 3) i = i := by
  revert i hi; decide

lemma σ7_pow4_ge3 (i : Fin 7) (hi : 3 ≤ i.val) : (σ7 ^ 4) i = i := by
  revert i hi; decide

lemma σ7_pow6_three : (σ7 ^ 6) ⟨3, by omega⟩ ≠ ⟨3, by omega⟩ := by
  decide

lemma σ7_pow8_zero : (σ7 ^ 8) ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
  decide

/-- Trivial `A`-module structure on `k` via `counit`. -/
structure TrivialMod (k A : Type) [Field k] [Ring A] [HopfAlgebra k A] where
  val : k

instance instAddCommGroupTrivialMod (k A : Type) [Field k] [Ring A] [HopfAlgebra k A] :
    AddCommGroup (TrivialMod k A) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := congrArg TrivialMod.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg TrivialMod.mk (zero_add x.val)
  add_zero x := congrArg TrivialMod.mk (add_zero x.val)
  nsmul_zero x := congrArg TrivialMod.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg TrivialMod.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg TrivialMod.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg TrivialMod.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg TrivialMod.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg TrivialMod.mk (neg_add_cancel x.val)
  add_comm x y := congrArg TrivialMod.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg TrivialMod.mk (sub_eq_add_neg x.val y.val)

instance instModuleTrivialMod (k A : Type) [Field k] [Ring A] [HopfAlgebra k A] :
    Module A (TrivialMod k A) where
  smul a c := ⟨counit (R := k) a * c.val⟩
  one_smul c := congrArg TrivialMod.mk (by rw [Bialgebra.counit_one, one_mul])
  mul_smul a b c := congrArg TrivialMod.mk (by rw [Bialgebra.counit_mul, mul_assoc]; rfl)
  smul_zero a := congrArg TrivialMod.mk (mul_zero _)
  smul_add a c₁ c₂ := congrArg TrivialMod.mk (mul_add _ _ _)
  add_smul a b c := congrArg TrivialMod.mk (by rw [map_add, add_mul]; rfl)
  zero_smul c := congrArg TrivialMod.mk (by rw [map_zero, zero_mul])

lemma isSimpleModule_trivialMod (k A : Type) [Field k] [Ring A] [HopfAlgebra k A] :
    IsSimpleModule A (TrivialMod k A) := by
  rw [isSimpleModule_iff]
  have : Nontrivial (Submodule A (TrivialMod k A)) := by
    refine ⟨⟨⊥, ⊤, fun h => zero_ne_one (α := k) ?_⟩⟩
    have h1 : (⟨1⟩ : TrivialMod k A) ∈ (⊥ : Submodule A (TrivialMod k A)) := h ▸ Submodule.mem_top
    exact (congrArg TrivialMod.val ((Submodule.mem_bot A).mp h1)).symm
  refine ⟨fun N => ?_⟩
  by_cases h0 : ∃ c : TrivialMod k A, c ∈ N ∧ c ≠ 0
  · right
    rcases h0 with ⟨c, hcN, hc0⟩
    have hc_val : c.val ≠ 0 := fun h => hc0 (by cases c; exact congrArg TrivialMod.mk h)
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hsmul : (algebraMap k A (x.val * c.val⁻¹)) • c ∈ N := N.smul_mem _ hcN
    have heq : (algebraMap k A (x.val * c.val⁻¹)) • c = x := by
      cases x
      apply congrArg TrivialMod.mk
      rw [Bialgebra.counit_algebraMap, mul_assoc, inv_mul_cancel₀ hc_val, mul_one]
    rwa [heq] at hsmul
  · left
    push Not at h0
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => h0 x hx, fun hx => hx ▸ Submodule.zero_mem N⟩

/-- Core contradiction: no finite-dimensional Hopf algebra has Nakayama permutation `σ7`. -/
lemma not_isNakayamaPermutation_σ7
    (k : Type) [Field k] (A : Type) [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] (hNak : IsNakayamaPermutation A 7 σ7) : False := by
  rcases hNak with ⟨S, P, hS_simple, hS_inj, hS_surj, hP_proj, hP_indec, hP_cover, hP_soc⟩
  -- `A` is nontrivial since `S 0` is simple (hence nontrivial)
  have hS_nontriv : ∀ i : Fin 7, Nontrivial (S i) := fun i => by
    have : IsSimpleOrder (Submodule A (S i)) := (isSimpleModule_iff A (S i)).mp (hS_simple i)
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hbt : (⊥ : Submodule A (S i)) = ⊤ := by
      ext x; simp only [Submodule.mem_bot, Submodule.mem_top, iff_true]
      exact Subsingleton.elim x 0
    exact bot_ne_top hbt
  have : Nontrivial A := by
    rcases hS_nontriv 0 with ⟨x, y, hxy⟩
    refine ⟨⟨0, 1, fun h01 => hxy ?_⟩⟩
    calc
      x = (1 : A) • x := (one_smul A x).symm
      _ = (0 : A) • x := by rw [← h01]
      _ = 0 := zero_smul A x
      _ = (0 : A) • y := (zero_smul A y).symm
      _ = (1 : A) • y := by rw [h01]
      _ = y := one_smul A y
  let D : HopfIntegralData k A := buildIntegralData (k := k) (A := A)
  -- Every `P i` is finite-dimensional over `k`
  have hP_fin : ∀ i : Fin 7,
      letI : Module k (P i) := Module.compHom (P i) (algebraMap k A)
      FiniteDimensional k (P i) := fun i => by
    obtain ⟨esoc⟩ := hP_soc i
    have hsoc_simple : IsSimpleModule A (socle A (P i)) :=
      (esoc.isSimpleModule_iff).mpr (hS_simple (σ7 i))
    exact finiteDimensional_of_simple_socle D (P i) hsoc_simple
  -- Fact B: if `q : P i →ₗ[A] S j` is nonzero, then `j = i`
  have hFactB : ∀ (i j : Fin 7) (q : P i →ₗ[A] S j), q ≠ 0 → j = i := by
    intro i j q hq
    -- Since `S j` is simple and `q ≠ 0`, `q` is surjective
    have : IsSimpleModule A (S j) := hS_simple j
    have hq_surj : Function.Surjective q := by
      have hran_ne : LinearMap.range q ≠ ⊥ := by
        intro hbot; apply hq; ext x
        have : q x ∈ (⊥ : Submodule A (S j)) := hbot ▸ ⟨x, rfl⟩
        exact (Submodule.mem_bot A).mp this
      have hran_top : LinearMap.range q = ⊤ :=
        (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range q)).resolve_left hran_ne
      intro y
      have : y ∈ LinearMap.range q := hran_top ▸ Submodule.mem_top
      exact this
    obtain ⟨pj, hpj_surj⟩ := hP_cover j
    have : Projective (P i) := hP_proj i
    have : Projective (P j) := hP_proj j
    have : Epi (ModuleCat.ofHom q) := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom q)).mpr hq_surj
    have : Epi pj := (ModuleCat.epi_iff_surjective pj).mpr hpj_surj
    let u : P j ⟶ P i := Projective.factorThru pj (ModuleCat.ofHom q)
    have hu : u ≫ ModuleCat.ofHom q = pj := Projective.factorThru_comp _ _
    let v : P i ⟶ P j := Projective.factorThru (ModuleCat.ofHom q) pj
    have hv : v ≫ pj = ModuleCat.ofHom q := Projective.factorThru_comp _ _
    let e : P i →ₗ[A] P i := (v ≫ u).hom
    have hqe : q.comp e = q := by
      have h1 : (v ≫ u) ≫ ModuleCat.ofHom q = ModuleCat.ofHom q := by
        rw [Category.assoc, hu, hv]
      exact congrArg ModuleCat.Hom.hom h1
    have hqe_pow : ∀ m : ℕ, q.comp (e ^ m) = q := by
      intro m
      induction m with
      | zero => ext x; rfl
      | succ m ih =>
        rw [pow_succ, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, hqe]
    -- Apply Fitting's Lemma to `e`
    obtain ⟨m, hm_pos, hcompl⟩ := fitting_decomposition (hP_fin i) e
    -- `P i ≅ ker (e^m) ⊞ range (e^m)`
    let isoSplit : P i ≅ ModuleCat.of A (LinearMap.ker (e ^ m)) ⊞ ModuleCat.of A (LinearMap.range (e ^ m)) :=
      (Submodule.prodEquivOfIsCompl _ _ hcompl).symm.toModuleIso ≪≫
        (ModuleCat.biprodIsoProd (ModuleCat.of A (LinearMap.ker (e ^ m)))
          (ModuleCat.of A (LinearMap.range (e ^ m)))).symm
    have hind := (hP_indec i).2 _ _ isoSplit
    have hran_nz : ¬ CategoryTheory.Limits.IsZero (ModuleCat.of A (LinearMap.range (e ^ m))) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      intro hsub
      apply hq; ext x
      have h1 : q ((e ^ m) x) = q x := LinearMap.congr_fun (hqe_pow m) x
      have h2 : (⟨(e ^ m) x, ⟨x, rfl⟩⟩ : LinearMap.range (e ^ m)) = 0 := Subsingleton.elim _ _
      have h3 : (e ^ m) x = 0 := congrArg Subtype.val h2
      rw [← h1, h3, map_zero, LinearMap.zero_apply]
    have hker_z : CategoryTheory.Limits.IsZero (ModuleCat.of A (LinearMap.ker (e ^ m))) := hind.resolve_right hran_nz
    rw [ModuleCat.isZero_iff_subsingleton] at hker_z
    have he_pow_inj : Function.Injective (e ^ m) := by
      rw [← LinearMap.ker_eq_bot]
      ext x
      simp only [Submodule.mem_bot]
      refine ⟨fun hx => ?_, fun hx => hx ▸ Submodule.zero_mem _⟩
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker (e ^ m)) 0)
    -- Since `e^m` is injective and `m ≥ 1`, `e` is injective, hence bijective!
    let : Module k (P i) := Module.compHom (P i) (algebraMap k A)
    have : FiniteDimensional k (P i) := hP_fin i
    have he_bij : Function.Bijective e := by
      cases m with
      | zero => omega
      | succ m' =>
        have he_inj : Function.Injective e := fun x y hxy => by
          apply he_pow_inj
          change (e ^ m') (e x) = (e ^ m') (e y)
          rw [hxy]
        let ek1 : P i →ₗ[k] P i :=
          { toFun := e
            map_add' := e.map_add'
            map_smul' := fun c x => e.map_smul (algebraMap k A c) x }
        exact ⟨he_inj, (LinearMap.injective_iff_surjective (f := ek1)).mp he_inj⟩
    -- Now `e = u ∘ v` is bijective, so `v : P i → P j` is a split monomorphism!
    let eEquiv : P i ≃ₗ[A] P i := LinearEquiv.ofBijective e he_bij
    let r : P j →ₗ[A] P i := eEquiv.symm.toLinearMap.comp u.hom
    have hrv : ∀ x : P i, r (v.hom x) = x := fun x => eEquiv.symm_apply_apply x
    have hcompl_j : IsCompl (LinearMap.ker r) (LinearMap.range v.hom) := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        rintro _ hx ⟨y, rfl⟩
        have hy : y = 0 := by rw [← hrv y]; exact LinearMap.mem_ker.mp hx
        rw [hy, map_zero]
      · rw [codisjoint_iff]; ext y
        simp only [Submodule.mem_top, iff_true]
        have hy : y = (y - v.hom (r y)) + v.hom (r y) := by abel
        rw [hy]
        refine Submodule.add_mem_sup ?_ ⟨r y, rfl⟩
        simp [LinearMap.mem_ker, hrv]
    let isoSplit_j : P j ≅ ModuleCat.of A (LinearMap.ker r) ⊞ ModuleCat.of A (LinearMap.range v.hom) :=
      (Submodule.prodEquivOfIsCompl _ _ hcompl_j).symm.toModuleIso ≪≫
        (ModuleCat.biprodIsoProd (ModuleCat.of A (LinearMap.ker r))
          (ModuleCat.of A (LinearMap.range v.hom))).symm
    have hind_j := (hP_indec j).2 _ _ isoSplit_j
    have hv_nz : ¬ CategoryTheory.Limits.IsZero (ModuleCat.of A (LinearMap.range v.hom)) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      intro hsub
      apply hq; ext x
      have h1 : v.hom x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨v.hom x, ⟨x, rfl⟩⟩ : LinearMap.range v.hom) 0)
      have h2 : pj.hom (v.hom x) = q x := congrArg (fun (h : P i ⟶ S j) => h.hom x) hv
      rw [← h2, h1, map_zero, LinearMap.zero_apply]
    have hker_r_z : CategoryTheory.Limits.IsZero (ModuleCat.of A (LinearMap.ker r)) := hind_j.resolve_right hv_nz
    rw [ModuleCat.isZero_iff_subsingleton] at hker_r_z
    have hr_inj : Function.Injective r := by
      rw [← LinearMap.ker_eq_bot]
      ext y; simp only [Submodule.mem_bot]
      refine ⟨fun hy => congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : LinearMap.ker r) 0),
        fun hy => hy ▸ Submodule.zero_mem _⟩
    have hv_bij : Function.Bijective v.hom := by
      refine ⟨fun x₁ x₂ h => by rw [← hrv x₁, ← hrv x₂, h], fun y => ⟨r y, hr_inj (by rw [hrv])⟩⟩
    let vEquiv : P i ≃ₗ[A] P j := LinearEquiv.ofBijective v.hom hv_bij
    -- `P i ≃ₗ[A] P j` implies `socle A (P i) ≃ₗ[A] socle A (P j)`, so `S (σ7 i) ≅ S (σ7 j)`
    have hsoc_eq : socle A (P i) = (socle A (P j)).comap vEquiv.toLinearMap := by
      -- `vEquiv.mapSubmodule` preserves `IsSimpleModule` and `sSup`!
      have hmap : (socle A (P i)).map vEquiv.toLinearMap = socle A (P j) := by
        apply le_antisymm
        · rw [Submodule.map_le_iff_le_comap]
          apply sSup_le
          intro K hK
          rw [← Submodule.map_le_iff_le_comap]
          exact le_sSup ((vEquiv.submoduleMap K).isSimpleModule_iff.mp hK)
        · apply sSup_le
          intro N hN
          have hcomap_eq : N.comap vEquiv.toLinearMap = N.map vEquiv.symm.toLinearMap := by
            ext x; simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
            exact ⟨fun hx => ⟨vEquiv x, hx, vEquiv.symm_apply_apply x⟩,
              fun ⟨y, hy, hxy⟩ => by rw [← hxy, vEquiv.apply_symm_apply]; exact hy⟩
          have hK_simple : IsSimpleModule A (N.comap vEquiv.toLinearMap) := by
            rw [hcomap_eq]
            exact (vEquiv.symm.submoduleMap N).isSimpleModule_iff.mp hN
          have hle : N.comap vEquiv.toLinearMap ≤ socle A (P i) := le_sSup hK_simple
          have hmap_le := Submodule.map_mono (f := vEquiv.toLinearMap) hle
          rwa [Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top)] at hmap_le
      rw [← hmap, Submodule.comap_map_eq_self (by rw [LinearEquiv.ker]; exact bot_le)]
    let socEquiv : socle A (P i) ≃ₗ[A] socle A (P j) :=
      (LinearEquiv.ofEq _ _ hsoc_eq).trans (vEquiv.submoduleMap (socle A (P i)) |> fun _ =>
        { toFun := fun x => ⟨vEquiv x.1, x.2⟩
          invFun := fun y => ⟨vEquiv.symm y.1, by
            change vEquiv (vEquiv.symm y.1) ∈ socle A (P j)
            rw [vEquiv.apply_symm_apply]; exact y.2⟩
          left_inv := fun x => Subtype.ext (vEquiv.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (vEquiv.apply_symm_apply y.1)
          map_add' := fun x y => Subtype.ext (vEquiv.map_add x.1 y.1)
          map_smul' := fun a x => Subtype.ext (vEquiv.map_smul a x.1) })
    obtain ⟨ei⟩ := hP_soc i
    obtain ⟨ej⟩ := hP_soc j
    have hSij : S (σ7 i) ≅ S (σ7 j) := (ei.symm.trans (socEquiv.trans ej)).toModuleIso
    have hσeq : σ7 i = σ7 j := hS_inj (σ7 i) (σ7 j) ⟨hSij⟩
    exact (σ7.injective hσeq).symm
  -- Key Nakayama permutation theorem: `Twist (nakayamaEquiv D) (S (σ7 i)) ≃ₗ[A] S i`
  have hTwist_step : ∀ i : Fin 7, Nonempty (Twist (nakayamaEquiv D) (S (σ7 i)) ≃ₗ[A] S i) := by
    intro i
    obtain ⟨esoc⟩ := hP_soc i
    -- `S (σ7 i) ≃ₗ[A] socle A (P i) ↪ P i` is a nonzero `A`-linear map!
    let emb : S (σ7 i) →ₗ[A] P i := (socle A (P i)).subtype.comp esoc.symm.toLinearMap
    have hemb_ne : emb ≠ 0 := by
      intro h0
      have : Nontrivial (S (σ7 i)) := hS_nontriv (σ7 i)
      obtain ⟨x, hx⟩ : ∃ x : S (σ7 i), x ≠ 0 := exists_ne 0
      have h1 : (esoc.symm x).1 = 0 := LinearMap.congr_fun h0 x
      exact hx (esoc.symm.injective (by rw [map_zero]; exact Subtype.ext h1))
    -- By Frobenius duality, there is a nonzero map `P i →ₗ[A] Twist (nakayamaEquiv D) (S (σ7 i))`
    obtain ⟨g, hg⟩ := exists_nonzero_hom_twist_of D (P i) (S (σ7 i)) (hP_proj i) (hP_fin i) ⟨emb, hemb_ne⟩
    have htw_simple : IsSimpleModule A (Twist (nakayamaEquiv D) (S (σ7 i))) :=
      isSimpleModule_twist (nakayamaEquiv D) (S (σ7 i)) (hS_simple (σ7 i))
    obtain ⟨j, ⟨ej⟩⟩ := hS_surj (ModuleCat.of A (Twist (nakayamaEquiv D) (S (σ7 i)))) htw_simple
    let ejLin : Twist (nakayamaEquiv D) (S (σ7 i)) ≃ₗ[A] S j := ej.toLinearEquiv
    have hcomp_ne : ejLin.toLinearMap.comp g ≠ 0 := by
      intro h0; apply hg; ext p
      exact ejLin.injective (by simpa using LinearMap.congr_fun h0 p)
    have hji : j = i := hFactB i j (ejLin.toLinearMap.comp g) hcomp_ne
    subst hji
    exact ⟨ejLin⟩
  -- Iterate: `Twist ((nakayamaEquiv D) ^ r) (S ((σ7 ^ r) i)) ≃ₗ[A] S i`
  have hTwist_pow : ∀ (r : ℕ) (i : Fin 7),
      Nonempty (Twist ((nakayamaEquiv D) ^ r) (S ((σ7 ^ r) i)) ≃ₗ[A] S i) := by
    intro r
    induction r with
    | zero =>
      intro i
      simpa using ⟨twistOne (S i)⟩
    | succ r ih =>
      intro i
      obtain ⟨e1⟩ := hTwist_step ((σ7 ^ r) i)
      obtain ⟨e2⟩ := ih i
      have hpow_σ : (σ7 ^ (r + 1)) i = σ7 ((σ7 ^ r) i) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      have hpow_μ : (nakayamaEquiv D) ^ (r + 1) = ((nakayamaEquiv D) ^ r).trans (nakayamaEquiv D) := by
        ext x; rw [pow_succ', AlgEquiv.mul_apply]; rfl
      rw [hpow_σ, hpow_μ]
      exact ⟨(twistComp ((nakayamaEquiv D) ^ r) (nakayamaEquiv D) (S (σ7 ((σ7 ^ r) i)))).symm.trans
        ((twistCongr ((nakayamaEquiv D) ^ r) e1).trans e2)⟩
  -- Find `i₀ : Fin 7` with `TrivialMod k A ≃ₗ[A] S i₀`
  obtain ⟨i₀, ⟨ei₀⟩⟩ := hS_surj (ModuleCat.of A (TrivialMod k A)) (isSimpleModule_trivialMod k A)
  let ei₀Lin : TrivialMod k A ≃ₗ[A] S i₀ := ei₀.toLinearEquiv
  -- Helper: if `(σ7 ^ d) i₀ = i₀`, then `σ7 ^ (2 * d) = 1`
  have horder : ∀ d : ℕ, (σ7 ^ d) i₀ = i₀ → ∀ i : Fin 7, (σ7 ^ (2 * d)) i = i := by
    intro d hd i
    -- First show `algConvPow D.alpha d = counitAlgHom k A`
    obtain ⟨ed⟩ := hTwist_pow d i₀
    rw [hd] at ed
    let etriv : Twist ((nakayamaEquiv D) ^ d) (TrivialMod k A) ≃ₗ[A] TrivialMod k A :=
      (twistCongr ((nakayamaEquiv D) ^ d) ei₀Lin).trans (ed.trans ei₀Lin.symm)
    have hαd : algConvPow D.alpha d = Bialgebra.counitAlgHom k A := by
      ext a
      let e1 : Twist ((nakayamaEquiv D) ^ d) (TrivialMod k A) := ⟨⟨1⟩⟩
      have hc0 : (etriv e1).val ≠ 0 := by
        intro h0
        have heq0 : etriv e1 = 0 := by
          cases h : etriv e1 with
          | mk v =>
            rw [h] at h0
            exact congrArg TrivialMod.mk h0
        have : e1 = 0 := etriv.injective (by rw [heq0, map_zero])
        exact one_ne_zero (congrArg (fun z => z.val.val) this)
      have hsm := congrArg TrivialMod.val (etriv.map_smul a e1)
      change (etriv ⟨⟨counit (R := k) (((nakayamaEquiv D) ^ d) a) * 1⟩⟩).val =
        counit (R := k) a * (etriv e1).val at hsm
      rw [mul_one] at hsm
      have hsm2 : (etriv ⟨⟨counit (R := k) (((nakayamaEquiv D) ^ d) a)⟩⟩).val =
          counit (R := k) (((nakayamaEquiv D) ^ d) a) * (etriv e1).val := by
        have h' := congrArg TrivialMod.val
          (etriv.map_smul (algebraMap k A (counit (R := k) (((nakayamaEquiv D) ^ d) a))) e1)
        have htwL : (((nakayamaEquiv D) ^ d) (algebraMap k A (counit (R := k) (((nakayamaEquiv D) ^ d) a)))) =
            algebraMap k A (counit (R := k) (((nakayamaEquiv D) ^ d) a)) :=
          AlgEquiv.commutes _ _
        change (etriv ⟨⟨counit (R := k) (((nakayamaEquiv D) ^ d) (algebraMap k A _)) * 1⟩⟩).val =
          counit (R := k) (algebraMap k A _) * (etriv e1).val at h'
        rw [htwL, Bialgebra.counit_algebraMap, mul_one] at h'
        exact h'
      rw [hsm2] at hsm
      have heq := mul_right_cancel₀ hc0 hsm
      rw [← counit_comp_nakayama_pow D d a]
      exact heq
    -- Therefore `((nakayamaEquiv D) ^ (2 * d))` is inner: `a ↦ g^d * a * S(g)^d`!
    have hmul1 : ∀ m : ℕ, D.g ^ m * (antipode k D.g) ^ m = 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc D.g (antipode k D.g),
          g_mul_antipode_g D, one_mul, ih]
    have hmul2 : ∀ m : ℕ, (antipode k D.g) ^ m * D.g ^ m = 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (antipode k D.g) D.g,
          antipode_g_mul_g D, one_mul, ih]
    obtain ⟨e2d⟩ := hTwist_pow (2 * d) i
    let einner : Twist ((nakayamaEquiv D) ^ (2 * d)) (S ((σ7 ^ (2 * d)) i)) ≃ₗ[A] S ((σ7 ^ (2 * d)) i) :=
      twistInnerEquiv ((nakayamaEquiv D) ^ (2 * d)) (D.g ^ d) ((antipode k D.g) ^ d)
        (hmul1 d) (hmul2 d) (nakayama_pow_two_mul_eq_conj D hαd) (S ((σ7 ^ (2 * d)) i))
    have hSiso : S ((σ7 ^ (2 * d)) i) ≅ S i := (einner.symm.trans e2d).toModuleIso
    exact hS_inj ((σ7 ^ (2 * d)) i) i ⟨hSiso⟩
  -- Case split on `i₀.val < 3` vs `3 ≤ i₀.val`
  by_cases hi₀ : i₀.val < 3
  · exact σ7_pow6_three (horder 3 (σ7_pow3_lt3 i₀ hi₀) ⟨3, by omega⟩)
  · exact σ7_pow8_zero (horder 4 (σ7_pow4_ge3 i₀ (by omega)) ⟨0, by omega⟩)

end MainDisproof

end OMA.P_mo_277013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277013.main) := by
  intro hmain
  rcases hmain 7 (by omega) OMA.P_mo_277013.σ7 with ⟨k, hk, A, hA, hHopf, hfin, _, hNak⟩
  exact OMA.P_mo_277013.not_isNakayamaPermutation_σ7 k A hNak
