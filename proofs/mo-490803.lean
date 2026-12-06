import OMAStatements.S_mo_490803

open scoped Quaternion ContDiff Manifold RealInnerProductSpace
open HolonomyGroupModel OMA.S_mo_490803

namespace OMA.P_mo_490803

noncomputable section

private lemma normSq_eq_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) :
    Quaternion.normSq q = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, hq, mul_one]

private lemma quat_star_mul_eq_one {q : ℍ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, normSq_eq_one_of_norm_eq_one hq]
  simp

private lemma unitQuat_coe_inv (q : UnitQuaternions) : ((q⁻¹ : UnitQuaternions) : ℍ) = star (q : ℍ) := by
  have h1 : (q : ℍ) * ((q⁻¹ : UnitQuaternions) : ℍ) = 1 := by
    change ((q * q⁻¹ : UnitQuaternions) : ℍ) = 1
    rw [mul_inv_cancel]
    rfl
  have h2 : star (q : ℍ) * (q : ℍ) = 1 := quat_star_mul_eq_one (by simpa using q.2)
  calc
    ((q⁻¹ : UnitQuaternions) : ℍ) = 1 * ((q⁻¹ : UnitQuaternions) : ℍ) := (one_mul _).symm
    _ = (star (q : ℍ) * (q : ℍ)) * ((q⁻¹ : UnitQuaternions) : ℍ) := by rw [h2]
    _ = star (q : ℍ) * ((q : ℍ) * ((q⁻¹ : UnitQuaternions) : ℍ)) := by rw [mul_assoc]
    _ = star (q : ℍ) := by rw [h1, mul_one]

private def starQuatLM : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' r q := by
    apply QuaternionAlgebra.ext <;> simp

private def starQuatCLM : ℍ →L[ℝ] ℍ := starQuatLM.toContinuousLinearMap

private lemma instLieGroupUnitQuat : LieGroup (𝓡 3) ∞ UnitQuaternions where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere
    have h₂ : ContMDiff (𝓘(ℝ, ℍ).prod 𝓘(ℝ, ℍ)) 𝓘(ℝ, ℍ) ∞ (fun z : ℍ × ℍ => z.1 * z.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    exact h₂.comp (contMDiff_coe_sphere.prodMap contMDiff_coe_sphere)
  contMDiff_inv := by
    apply ContMDiff.codRestrict_sphere
    have hfun : (fun q : UnitQuaternions => (q : ℍ)⁻¹) =
        starQuatCLM ∘ (Subtype.val : UnitQuaternions → ℍ) := by
      funext q
      exact unitQuat_coe_inv q
    rw [hfun]
    exact starQuatCLM.contDiff.contMDiff.comp contMDiff_coe_sphere

private lemma instLieGroupMultComplex : LieGroup 𝓘(ℝ, ℂ) ∞ (Multiplicative ℂ) where
  compatible := (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ ℂ).compatible
  contMDiff_mul := by
    change ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1 + p.2)
    rw [contMDiff_iff]
    exact ⟨continuous_add, fun _ _ => contDiff_add.contDiffOn⟩
  contMDiff_inv := by
    change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => -z)
    rw [contMDiff_iff]
    exact ⟨continuous_neg, fun _ _ => contDiff_neg.contDiffOn⟩

private def qI : ℍ := ⟨0, 1, 0, 0⟩

private lemma norm_qI : ‖qI‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  norm_num [qI]

private lemma qI_re : qI.re = 0 := rfl
private lemma qI_imI : qI.imI = 1 := rfl
private lemma qI_imJ : qI.imJ = 0 := rfl
private lemma qI_imK : qI.imK = 0 := rfl

private lemma quatFlip_eq_conj (q : ℍ) : quatFlip q = qI * q * star qI := by
  apply QuaternionAlgebra.ext <;>
    simp [quatFlip, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      qI_re, qI_imI, qI_imJ, qI_imK]

private lemma quatFlip_involutive : Function.Involutive quatFlip := by
  intro q
  apply QuaternionAlgebra.ext <;> simp [quatFlip]

private lemma isSymmetricPair_proof : IsSymmetricPair := by
  have : LieGroup (𝓡 3) ∞ UnitQuaternions := instLieGroupUnitQuat
  have : LieGroup 𝓘(ℝ, ℂ) ∞ (Multiplicative ℂ) := instLieGroupMultComplex
  have : ConnectedSpace UnitQuaternions := by
    rw [← isConnected_iff_connectedSpace]
    have hrank : (1 : Cardinal) < Module.rank ℝ ℍ := by
      rw [← Module.finrank_eq_rank, quaternionFinrank.out]
      norm_num
    exact isConnected_sphere hrank (0 : ℍ) zero_le_one
  have : ConnectedSpace (Multiplicative ℂ) := inferInstanceAs (ConnectedSpace ℂ)
  have : IsManifold (𝓡 3) ∞ UnitQuaternions := inferInstance
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (Multiplicative ℂ) := inferInstanceAs (IsManifold 𝓘(ℝ, ℂ) ∞ ℂ)
  have : CompactSpace UnitQuaternions :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℍ) 1)
  refine ⟨inferInstance, inferInstance, ?_, inferInstance, ?_, ?_, ?_, ?_⟩
  · ext ⟨q, z⟩
    simp only [Set.mem_range, groupModel, Set.mem_setOf_eq, embed, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨q', hq'⟩, z'⟩, rfl, rfl⟩
      simpa using hq'
    · intro hq
      exact ⟨(⟨q, by simpa using hq⟩, Multiplicative.ofAdd z), rfl, rfl⟩
  · rfl
  · intro p q
    rfl
  · intro p
    apply Prod.ext
    · exact unitQuat_coe_inv p.1
    · rfl
  · let uI : UnitQuaternions := ⟨qI, by simpa using norm_qI⟩
    let sQuat : UnitQuaternions ≃* UnitQuaternions :=
      { toFun := fun q => uI * q * uI⁻¹
        invFun := fun q => uI * q * uI⁻¹
        left_inv := fun q => by
          apply Subtype.ext
          have h : ∀ x : UnitQuaternions, ((uI * x * uI⁻¹ : UnitQuaternions) : ℍ) = quatFlip (x : ℍ) := by
            intro x
            change (uI : ℍ) * (x : ℍ) * ((uI⁻¹ : UnitQuaternions) : ℍ) = quatFlip (x : ℍ)
            rw [unitQuat_coe_inv, quatFlip_eq_conj]
          rw [h, h, quatFlip_involutive]
        right_inv := fun q => by
          apply Subtype.ext
          have h : ∀ x : UnitQuaternions, ((uI * x * uI⁻¹ : UnitQuaternions) : ℍ) = quatFlip (x : ℍ) := by
            intro x
            change (uI : ℍ) * (x : ℍ) * ((uI⁻¹ : UnitQuaternions) : ℍ) = quatFlip (x : ℍ)
            rw [unitQuat_coe_inv, quatFlip_eq_conj]
          rw [h, h, quatFlip_involutive]
        map_mul' := fun x y => by group }
    let sComplex : Multiplicative ℂ ≃* Multiplicative ℂ :=
      { toFun := fun z => z⁻¹
        invFun := fun z => z⁻¹
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := fun x y => by rw [mul_inv, mul_comm] }
    let s : G ≃* G := sQuat.prodCongr sComplex
    have hs_mdiff : ContMDiff groupCharts groupCharts ∞ s := by
      have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ sQuat := by
        change ContMDiff (𝓡 3) (𝓡 3) ∞ (fun q : UnitQuaternions => uI * q * uI⁻¹)
        exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const
      have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ sComplex := by
        change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : Multiplicative ℂ => z⁻¹)
        exact instLieGroupMultComplex.contMDiff_inv
      exact (h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd)
    have hs_inv : Function.Involutive s := s.left_inv
    have hs_embed : ∀ p : G, embed (s p) = sigma (embed p) := by
      intro p
      apply Prod.ext
      · change (uI : ℍ) * (p.1 : ℍ) * ((uI⁻¹ : UnitQuaternions) : ℍ) = quatFlip (p.1 : ℍ)
        rw [unitQuat_coe_inv, quatFlip_eq_conj]
      · rfl
    let K : Subgroup G :=
      { carrier := {p | s p = p}
        one_mem' := map_one s
        mul_mem' := fun ha hb => by
          change s (_ * _) = _ * _
          rw [map_mul, show s _ = _ from ha, show s _ = _ from hb]
        inv_mem' := fun ha => by
          change s _⁻¹ = _⁻¹
          rw [map_inv, show s _ = _ from ha] }
    refine ⟨s, hs_mdiff, hs_inv, hs_embed, K, ?_, rfl, ?_⟩
    · have hclosed : IsClosed (K : Set G) := isClosed_eq hs_mdiff.continuous continuous_id
      have hsub : (K : Set G) ⊆ Set.univ ×ˢ ({1} : Set (Multiplicative ℂ)) := by
        intro p hp
        refine ⟨trivial, ?_⟩
        have h2 : sComplex p.2 = p.2 := congr_arg Prod.snd hp
        have hneg : -p.2.toAdd = p.2.toAdd := h2
        have hzero : p.2.toAdd = 0 := by
          have : p.2.toAdd + p.2.toAdd = 0 := by
            calc
              p.2.toAdd + p.2.toAdd = -p.2.toAdd + p.2.toAdd := by rw [hneg]
              _ = 0 := neg_add_cancel _
          have htwo : (2 : ℂ) * p.2.toAdd = 0 := by rw [two_mul]; exact this
          exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
        exact Multiplicative.toAdd.injective (by simpa using hzero)
      exact (isCompact_univ.prod isCompact_singleton).of_isClosed_subset hclosed hsub
    · ext ⟨q, z⟩
      simp only [Set.mem_image, SetLike.mem_coe, fixedModel, groupModel, Set.mem_setOf_eq, embed]
      constructor
      · rintro ⟨p, hp, hpeq⟩
        rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
        refine ⟨by simpa using p.1.2, ?_⟩
        change sigma (embed p) = embed p
        rw [← hs_embed p, show s p = p from hp]
      · rintro ⟨hq, hsig⟩
        refine ⟨(⟨q, by simpa using hq⟩, Multiplicative.ofAdd z), ?_, rfl⟩
        apply Prod.ext
        · apply Subtype.ext
          have h1 : quatFlip q = q := congr_arg Prod.fst hsig
          change (uI : ℍ) * q * ((uI⁻¹ : UnitQuaternions) : ℍ) = q
          rw [unitQuat_coe_inv, ← quatFlip_eq_conj, h1]
        · exact Multiplicative.toAdd.injective (congr_arg Prod.snd hsig)

private def sigmaLM : A →ₗ[ℝ] A where
  toFun := sigma
  map_add' p q := by
    apply Prod.ext
    · change quatFlip (p.1 + q.1) = quatFlip p.1 + quatFlip q.1
      rw [quatFlip_eq_conj, quatFlip_eq_conj, quatFlip_eq_conj, mul_add, add_mul]
    · change -(p.2 + q.2) = -p.2 + -q.2
      ring
  map_smul' r p := by
    apply Prod.ext
    · change quatFlip (r • p.1) = r • quatFlip p.1
      rw [quatFlip_eq_conj, quatFlip_eq_conj, mul_smul_comm, smul_mul_assoc]
    · change -(r • p.2) = r • (-p.2)
      rw [smul_neg]

private def sigmaCLM : A →L[ℝ] A := sigmaLM.toContinuousLinearMap

private lemma hasDerivAt_sigma (c : ℝ → A) (v : A) (hc : HasDerivAt c v 0) :
    HasDerivAt (sigma ∘ c) (sigma v) 0 :=
  sigmaCLM.hasFDerivAt.comp_hasDerivAt 0 hc

private lemma inner_one_quat (q : ℍ) : ⟪(1 : ℍ), q⟫ = q.re := by
  rw [Quaternion.inner_def]
  simp

private def tangentCurve (v : A) (t : ℝ) : A :=
  ((Real.sqrt (1 + t ^ 2 * Quaternion.normSq v.1))⁻¹ • (1 + t • v.1), t • v.2)

private lemma curve_props (v : A) (hre : v.1.re = 0) :
    tangentCurve v 0 = groupOne ∧ (∀ t, tangentCurve v t ∈ groupModel) ∧
      HasDerivAt (tangentCurve v) v 0 := by
  let r : ℝ := Quaternion.normSq v.1
  let f : ℝ → ℝ := fun t => 1 + t ^ 2 * r
  let s : ℝ → ℝ := fun t => (Real.sqrt (f t))⁻¹
  have hr : 0 ≤ r := Quaternion.normSq_nonneg
  refine ⟨?_, ?_, ?_⟩
  · simp [tangentCurve, groupOne]
  · intro t
    have hfpos : 0 < f t := by positivity
    have hsq : Quaternion.normSq (1 + t • v.1) = f t := by
      simp [Quaternion.normSq_def', f, r, hre]
      ring
    change ‖s t • (1 + t • v.1)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hfpos)),
      norm_eq_sqrt_real_inner, Quaternion.inner_self, hsq]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hfpos)
  · have hf0 : f 0 = 1 := by simp [f]
    have hfderiv : HasDerivAt f 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ (2 - 1)) 0 := hasDerivAt_pow 2 0
      have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * r) (0 + (2 * (0 : ℝ) ^ (2 - 1)) * r) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add (h1.mul_const r)
      simpa [f] using h2
    have hsqrt : HasDerivAt (fun t => Real.sqrt (f t)) 0 0 := by
      have h := hfderiv.sqrt (by rw [hf0]; norm_num)
      simpa [hf0] using h
    have hsderiv : HasDerivAt s 0 0 := by
      have h := (hasDerivAt_inv (by rw [hf0]; norm_num : Real.sqrt (f 0) ≠ 0)).comp 0 hsqrt
      simpa [s, Function.comp_def] using h
    have hqderiv : HasDerivAt (fun t : ℝ => (1 : ℍ) + t • v.1) v.1 0 :=
      ((hasDerivAt_const 0 (1 : ℍ)).add ((hasDerivAt_id' (0 : ℝ)).smul_const v.1)).congr_deriv (by simp)
    have h1deriv : HasDerivAt (fun t : ℝ => s t • ((1 : ℍ) + t • v.1)) v.1 0 :=
      (hsderiv.smul hqderiv).congr_deriv (by simp [s, hf0])
    have h2deriv : HasDerivAt (fun t : ℝ => t • v.2) v.2 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const v.2).congr_deriv (by simp)
    exact h1deriv.prodMk h2deriv

private lemma tangentAtOne_iff (v : A) : v ∈ tangentAtOne ↔ v.1.re = 0 := by
  constructor
  · rintro ⟨c, hc0, hcmem, hcderiv⟩
    have hc1 : HasDerivAt (fun t => (c t).1) v.1 0 :=
      (ContinuousLinearMap.fst ℝ ℍ ℂ).hasFDerivAt.comp_hasDerivAt 0 hcderiv
    have hinner : HasDerivAt (fun t => ⟪(c t).1, (c t).1⟫)
        (⟪(c 0).1, v.1⟫ + ⟪v.1, (c 0).1⟫) 0 := hc1.inner ℝ hc1
    have hconst : (fun t => ⟪(c t).1, (c t).1⟫) = fun _ => (1 : ℝ) := by
      funext t
      rw [Quaternion.inner_self, normSq_eq_one_of_norm_eq_one (hcmem t)]
    have hzero : HasDerivAt (fun t => ⟪(c t).1, (c t).1⟫) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 (1 : ℝ)
    have heq := hinner.unique hzero
    have hc01 : (c 0).1 = 1 := congr_arg Prod.fst hc0
    rw [hc01, real_inner_comm (1 : ℍ) v.1, inner_one_quat] at heq
    linarith
  · intro hre
    exact ⟨tangentCurve v, curve_props v hre⟩

private lemma fixedTangent_eq : fixedTangent = {v | v ∈ tangentAtOne ∧ sigma v = v} := by
  ext v
  constructor
  · rintro ⟨c, hc0, hcmem, hcderiv⟩
    refine ⟨⟨c, hc0, fun t => (hcmem t).1, hcderiv⟩, ?_⟩
    have h1 := hasDerivAt_sigma c v hcderiv
    have hcomp : sigma ∘ c = c := by
      funext t
      exact (hcmem t).2
    rw [hcomp] at h1
    exact h1.unique hcderiv
  · rintro ⟨hv, hsig⟩
    have hre : v.1.re = 0 := (tangentAtOne_iff v).mp hv
    have himJ : v.1.imJ = 0 := by
      have h : -v.1.imJ = v.1.imJ := congr_arg (fun p : A => p.1.imJ) hsig
      linarith
    have himK : v.1.imK = 0 := by
      have h : -v.1.imK = v.1.imK := congr_arg (fun p : A => p.1.imK) hsig
      linarith
    have hv2 : v.2 = 0 := by
      have h : -v.2 = v.2 := congr_arg Prod.snd hsig
      have htwo : (2 : ℂ) * v.2 = 0 := by
        rw [two_mul]
        calc
          v.2 + v.2 = -v.2 + v.2 := by rw [h]
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
    have ⟨hc0, hcmem, hcderiv⟩ := curve_props v hre
    refine ⟨tangentCurve v, hc0, ?_, hcderiv⟩
    intro t
    refine ⟨hcmem t, ?_⟩
    apply Prod.ext
    · apply QuaternionAlgebra.ext <;> simp [tangentCurve, sigma, quatFlip, himJ, himK]
    · simp [tangentCurve, sigma, hv2]

private def adjointLM (k : A) : A →ₗ[ℝ] A where
  toFun v := adjoint k v
  map_add' u v := by
    apply Prod.ext
    · simp [adjoint, mul_add, add_mul]
    · rfl
  map_smul' r v := by
    apply Prod.ext
    · simp [adjoint, mul_smul_comm, smul_mul_assoc]
    · rfl

private def adjointCLM (k : A) : A →L[ℝ] A := (adjointLM k).toContinuousLinearMap

private lemma hasDerivAt_conj (k : A) (c : ℝ → A) (v : A) (hc : HasDerivAt c v 0) :
    HasDerivAt (fun t => groupMul (groupMul k (c t)) (groupInv k)) (adjoint k v) 0 := by
  have hfun : (fun t => groupMul (groupMul k (c t)) (groupInv k)) = adjointCLM k ∘ c := by
    funext t
    apply Prod.ext
    · rfl
    · change k.2 + (c t).2 + -k.2 = (c t).2
      ring
  rw [hfun]
  exact (adjointCLM k).hasFDerivAt.comp_hasDerivAt 0 hc

private lemma tangentVector_fst_re (x : V) : (tangentVector x).1.re = 0 := rfl
private lemma tangentVector_fst_imI (x : V) : (tangentVector x).1.imI = 0 := rfl
private lemma tangentVector_fst_imJ (x : V) : (tangentVector x).1.imJ = x.fst.re := rfl
private lemma tangentVector_fst_imK (x : V) : (tangentVector x).1.imK = x.fst.im := rfl

private lemma range_tangentVector_eq : Set.range tangentVector = negativeTangent := by
  ext v
  simp only [Set.mem_range, negativeTangent, Set.mem_setOf_eq, tangentAtOne_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨rfl, ?_⟩
    apply Prod.ext
    · apply QuaternionAlgebra.ext <;>
        simp [sigma, quatFlip, tangentVector_fst_re, tangentVector_fst_imI,
          tangentVector_fst_imJ, tangentVector_fst_imK]
    · simp [tangentVector, sigma]
  · rintro ⟨hre, hsig⟩
    have himI : v.1.imI = 0 := by
      have h : v.1.imI = -v.1.imI := congr_arg (fun p : A => p.1.imI) hsig
      linarith
    refine ⟨WithLp.toLp 2 (⟨v.1.imJ, v.1.imK⟩, v.2), ?_⟩
    apply Prod.ext
    · apply QuaternionAlgebra.ext <;> simp [tangentVector, hre, himI]
    · rfl

private lemma injective_tangentVector : Function.Injective tangentVector := by
  intro x y h
  have h1 := congr_arg Prod.fst h
  have h2 := congr_arg Prod.snd h
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Complex.ext
    · exact congr_arg QuaternionAlgebra.imJ h1
    · exact congr_arg QuaternionAlgebra.imK h1
  · exact h2

private def rotFirst (u : ℂ) (hu : ‖u‖ = 1) : O :=
  { toFun := fun x => WithLp.toLp 2 (u * x.fst, x.snd)
    invFun := fun x => WithLp.toLp 2 (u⁻¹ * x.fst, x.snd)
    map_add' := fun x y => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change u * (x.fst + y.fst) = u * x.fst + u * y.fst
        ring
      · rfl
    map_smul' := fun r x => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change u * ((r : ℂ) * x.fst) = (r : ℂ) * (u * x.fst)
        ring
      · rfl
    left_inv := fun x => by
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, norm_zero] at hu
        exact zero_ne_one hu
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change u⁻¹ * (u * x.fst) = x.fst
        rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      · rfl
    right_inv := fun x => by
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, norm_zero] at hu
        exact zero_ne_one hu
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change u * (u⁻¹ * x.fst) = x.fst
        rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      · rfl
    norm_map' := fun x => by
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      simp [norm_mul, hu] }

private def rotSecond (u : ℂ) (hu : ‖u‖ = 1) : O :=
  { toFun := fun x => WithLp.toLp 2 (x.fst, u * x.snd)
    invFun := fun x => WithLp.toLp 2 (x.fst, u⁻¹ * x.snd)
    map_add' := fun x y => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rfl
      · change u * (x.snd + y.snd) = u * x.snd + u * y.snd
        ring
    map_smul' := fun r x => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rfl
      · change u * ((r : ℂ) * x.snd) = (r : ℂ) * (u * x.snd)
        ring
    left_inv := fun x => by
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, norm_zero] at hu
        exact zero_ne_one hu
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rfl
      · change u⁻¹ * (u * x.snd) = x.snd
        rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    right_inv := fun x => by
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, norm_zero] at hu
        exact zero_ne_one hu
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · rfl
      · change u * (u⁻¹ * x.snd) = x.snd
        rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    norm_map' := fun x => by
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
      simp [norm_mul, hu] }

private lemma fixedModel_coords {k : A} (hk : k ∈ fixedModel) :
    k.1.imJ = 0 ∧ k.1.imK = 0 ∧ k.1.re ^ 2 + k.1.imI ^ 2 = 1 := by
  have himJ : k.1.imJ = 0 := by
    have h : -k.1.imJ = k.1.imJ := congr_arg (fun p : A => p.1.imJ) hk.2
    linarith
  have himK : k.1.imK = 0 := by
    have h : -k.1.imK = k.1.imK := congr_arg (fun p : A => p.1.imK) hk.2
    linarith
  have hsq : Quaternion.normSq k.1 = 1 := normSq_eq_one_of_norm_eq_one hk.1
  rw [Quaternion.normSq_def', himJ, himK] at hsq
  refine ⟨himJ, himK, ?_⟩
  linarith

private lemma adjoint_fixed_eq_rotFirst {k : A} (hk : k ∈ fixedModel) :
    let u : ℂ := ⟨k.1.re, k.1.imI⟩
    have hu : ‖u ^ 2‖ = 1 := by
      have ⟨_, _, hsq⟩ := fixedModel_coords hk
      have h1 : ‖u‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [u, ← sq, hsq, Real.sqrt_one]
      rw [norm_pow, h1, one_pow]
    ∀ x : V, tangentVector (rotFirst (u ^ 2) hu x) = adjoint k (tangentVector x) := by
  intro u hu x
  have ⟨himJ, himK, _⟩ := fixedModel_coords hk
  apply Prod.ext
  · apply QuaternionAlgebra.ext <;>
    ( simp [adjoint, rotFirst, u, sq, Complex.mul_re, Complex.mul_im,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        tangentVector_fst_re, tangentVector_fst_imI, tangentVector_fst_imJ, tangentVector_fst_imK,
        himJ, himK]
      try ring )
  · rfl

private lemma exists_isotropy_for_fixed (k : A) (hk : k ∈ fixedModel) :
    ∃ T : O, ∀ x, tangentVector (T x) = adjoint k (tangentVector x) := by
  let u : ℂ := ⟨k.1.re, k.1.imI⟩
  have hu : ‖u ^ 2‖ = 1 := by
    have ⟨_, _, hsq⟩ := fixedModel_coords hk
    have h1 : ‖u‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [u, ← sq, hsq, Real.sqrt_one]
    rw [norm_pow, h1, one_pow]
  exact ⟨rotFirst (u ^ 2) hu, adjoint_fixed_eq_rotFirst hk⟩

private lemma noncomm_negativeTangent :
    ∃ x ∈ negativeTangent, ∃ y ∈ negativeTangent, x.1 * y.1 ≠ y.1 * x.1 := by
  let x : A := tangentVector (WithLp.toLp 2 (1, 0))
  let y : A := tangentVector (WithLp.toLp 2 (Complex.I, 0))
  refine ⟨x, ?_, y, ?_, ?_⟩
  · rw [← range_tangentVector_eq]
    exact ⟨_, rfl⟩
  · rw [← range_tangentVector_eq]
    exact ⟨_, rfl⟩
  · intro h
    have hI := congr_arg QuaternionAlgebra.imI h
    rw [Quaternion.imI_mul, Quaternion.imI_mul] at hI
    simp [x, y, tangentVector] at hI
    norm_num at hI

private lemma isIsotropy_iff_rotFirst (T : O) :
    IsIsotropy T ↔ ∃ (u : ℂ) (hu : ‖u‖ = 1), T = rotFirst u hu := by
  constructor
  · rintro ⟨k, hk, hT⟩
    let u : ℂ := ⟨k.1.re, k.1.imI⟩
    have hu : ‖u ^ 2‖ = 1 := by
      have ⟨_, _, hsq⟩ := fixedModel_coords hk
      have h1 : ‖u‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [u, ← sq, hsq, Real.sqrt_one]
      rw [norm_pow, h1, one_pow]
    refine ⟨u ^ 2, hu, ?_⟩
    ext x
    exact injective_tangentVector (by rw [hT x, adjoint_fixed_eq_rotFirst hk x])
  · rintro ⟨u, hu, rfl⟩
    let w : ℂ := Complex.exp ((Complex.arg u / 2 : ℝ) * Complex.I)
    have hw_sq : w ^ 2 = u := by
      rw [sq, ← Complex.exp_add]
      have harg : ((Complex.arg u / 2 : ℝ) : ℂ) * Complex.I +
          ((Complex.arg u / 2 : ℝ) : ℂ) * Complex.I = (Complex.arg u : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg]
      have := Complex.norm_mul_exp_arg_mul_I u
      rw [hu, Complex.ofReal_one, one_mul] at this
      exact this
    have hw_norm : ‖w‖ = 1 := by
      simpa [w] using Complex.norm_exp_ofReal_mul_I (Complex.arg u / 2)
    let k : A := (⟨w.re, w.im, 0, 0⟩, 0)
    have hk : k ∈ fixedModel := by
      refine ⟨?_, ?_⟩
      · change ‖k.1‖ = 1
        rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
        have hsq : w.re * w.re + w.im * w.im = 1 := by
          have := congr_arg (fun t : ℝ => t ^ 2) hw_norm
          rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w), Complex.normSq_apply] at this
          simpa using this
        have : k.1.re ^ 2 + k.1.imI ^ 2 + k.1.imJ ^ 2 + k.1.imK ^ 2 = 1 := by
          simp only [k]
          nlinarith
        rw [this, Real.sqrt_one]
      · apply Prod.ext
        · apply QuaternionAlgebra.ext <;> simp [k, sigma, quatFlip]
        · simp [k, sigma]
    refine ⟨k, hk, ?_⟩
    intro x
    have h := adjoint_fixed_eq_rotFirst hk x
    have heq : (⟨k.1.re, k.1.imI⟩ : ℂ) ^ 2 = u := by
      change w ^ 2 = u
      exact hw_sq
    simpa [heq] using h

private lemma isotropySubgroup_and_quotient :
    ∃ K : Subgroup O, (∀ T, T ∈ K ↔ IsIsotropy T) ∧
      (∃ T ∈ K, T ≠ 1) ∧
      Infinite (Subgroup.normalizer (K : Set O) ⧸ K.subgroupOf (Subgroup.normalizer (K : Set O))) := by
  let K : Subgroup O :=
    { carrier := {T | IsIsotropy T}
      one_mem' := by
        rw [Set.mem_setOf_eq, isIsotropy_iff_rotFirst]
        refine ⟨1, norm_one, ?_⟩
        ext x
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [rotFirst]
      mul_mem' := by
        intro T₁ T₂ h₁ h₂
        rw [Set.mem_setOf_eq, isIsotropy_iff_rotFirst] at h₁ h₂ ⊢
        rcases h₁ with ⟨u₁, hu₁, rfl⟩
        rcases h₂ with ⟨u₂, hu₂, rfl⟩
        refine ⟨u₁ * u₂, by rw [norm_mul, hu₁, hu₂, mul_one], ?_⟩
        ext x
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change u₁ * (u₂ * x.fst) = (u₁ * u₂) * x.fst
          ring
        · rfl
      inv_mem' := by
        intro T hT
        rw [Set.mem_setOf_eq, isIsotropy_iff_rotFirst] at hT ⊢
        rcases hT with ⟨u, hu, rfl⟩
        refine ⟨u⁻¹, by rw [norm_inv, hu, inv_one], ?_⟩
        ext x <;> rfl }
  refine ⟨K, fun T => Iff.rfl, ?_, ?_⟩
  · refine ⟨rotFirst (-1) (by simp), ?_, ?_⟩
    · show IsIsotropy (rotFirst (-1) (by simp))
      rw [isIsotropy_iff_rotFirst]
      exact ⟨-1, by simp, rfl⟩
    · intro h
      have h1 := congr_arg (fun T : O => (T (WithLp.toLp 2 (1, 0))).fst) h
      simp [rotFirst] at h1
      norm_num at h1
  · let uSeq : ℕ → ℂ := fun n =>
      ⟨(Real.sqrt (1 + (n : ℝ) ^ 2))⁻¹, (n : ℝ) * (Real.sqrt (1 + (n : ℝ) ^ 2))⁻¹⟩
    have huSeq_norm : ∀ n, ‖uSeq n‖ = 1 := by
      intro n
      have hpos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
      rw [Complex.norm_def, Complex.normSq_apply]
      have hsq : (uSeq n).re * (uSeq n).re + (uSeq n).im * (uSeq n).im = 1 := by
        simp only [uSeq]
        have hsqrt : Real.sqrt (1 + (n : ℝ) ^ 2) * Real.sqrt (1 + (n : ℝ) ^ 2) = 1 + (n : ℝ) ^ 2 :=
          Real.mul_self_sqrt hpos.le
        have hne : Real.sqrt (1 + (n : ℝ) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
        field_simp [hne]
        nlinarith [hsqrt]
      rw [hsq, Real.sqrt_one]
    have huSeq_inj : Function.Injective uSeq := by
      intro n m h
      have hposn : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
      have hposm : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
      have hre : (uSeq n).re = (uSeq m).re := congr_arg Complex.re h
      have him : (uSeq n).im = (uSeq m).im := congr_arg Complex.im h
      simp only [uSeq] at hre him
      have hnen : (Real.sqrt (1 + (n : ℝ) ^ 2))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_ne_zero'.mpr hposn)
      rw [hre] at him
      have hnat : (n : ℝ) = (m : ℝ) := mul_right_cancel₀ (by rwa [← hre]) him
      exact Nat.cast_injective hnat
    have hcomm : ∀ (w : ℂ) (hw : ‖w‖ = 1) (T : O), T ∈ K →
        rotSecond w hw * T = T * rotSecond w hw := by
      intro w hw T hT
      have hT' : IsIsotropy T := hT
      rw [isIsotropy_iff_rotFirst] at hT'
      rcases hT' with ⟨u, hu, rfl⟩
      ext x <;> rfl
    have hnorm_mem : ∀ n, rotSecond (uSeq n) (huSeq_norm n) ∈ Subgroup.normalizer (K : Set O) := by
      intro n
      rw [Subgroup.mem_normalizer_iff]
      intro T
      constructor
      · intro hT
        have hc := hcomm (uSeq n) (huSeq_norm n) T hT
        rw [hc, mul_inv_cancel_right]
        exact hT
      · intro hconj
        have hconj' : rotSecond (uSeq n) (huSeq_norm n) * T * (rotSecond (uSeq n) (huSeq_norm n))⁻¹ ∈ K := hconj
        have hc := hcomm (uSeq n) (huSeq_norm n) _ hconj'
        have hT : T = rotSecond (uSeq n) (huSeq_norm n) * T * (rotSecond (uSeq n) (huSeq_norm n))⁻¹ := by
          calc
            T = (rotSecond (uSeq n) (huSeq_norm n))⁻¹ *
                (rotSecond (uSeq n) (huSeq_norm n) * T * (rotSecond (uSeq n) (huSeq_norm n))⁻¹) *
                rotSecond (uSeq n) (huSeq_norm n) := by group
            _ = (rotSecond (uSeq n) (huSeq_norm n))⁻¹ *
                (rotSecond (uSeq n) (huSeq_norm n) *
                  (rotSecond (uSeq n) (huSeq_norm n) * T * (rotSecond (uSeq n) (huSeq_norm n))⁻¹)) := by
              rw [mul_assoc, ← hc]
            _ = rotSecond (uSeq n) (huSeq_norm n) * T * (rotSecond (uSeq n) (huSeq_norm n))⁻¹ := by group
        rw [hT]
        exact hconj'
    let f : ℕ → Subgroup.normalizer (K : Set O) ⧸ K.subgroupOf (Subgroup.normalizer (K : Set O)) :=
      fun n => QuotientGroup.mk ⟨rotSecond (uSeq n) (huSeq_norm n), hnorm_mem n⟩
    have hf_inj : Function.Injective f := by
      intro n m h
      rw [QuotientGroup.eq] at h
      have hK : (rotSecond (uSeq n) (huSeq_norm n))⁻¹ * rotSecond (uSeq m) (huSeq_norm m) ∈ K := h
      have hK' : IsIsotropy ((rotSecond (uSeq n) (huSeq_norm n))⁻¹ * rotSecond (uSeq m) (huSeq_norm m)) := hK
      rw [isIsotropy_iff_rotFirst] at hK'
      rcases hK' with ⟨u, hu, heq⟩
      have hval := congr_arg (fun T : O => (T (WithLp.toLp 2 (0, 1))).snd) heq
      change (uSeq n)⁻¹ * (uSeq m * 1) = 1 at hval
      rw [mul_one] at hval
      have hun0 : uSeq n ≠ 0 := by
        intro hz
        have := huSeq_norm n
        rw [hz, norm_zero] at this
        exact zero_ne_one this
      have humeq : uSeq m = uSeq n := by
        calc
          uSeq m = uSeq n * ((uSeq n)⁻¹ * uSeq m) := by rw [← mul_assoc, mul_inv_cancel₀ hun0, one_mul]
          _ = uSeq n * 1 := by rw [hval]
          _ = uSeq n := mul_one _
      exact huSeq_inj humeq.symm
    exact Infinite.of_injective f hf_inj

end

end OMA.P_mo_490803

theorem OMA.solution : type_of% @OMA.S_mo_490803.main := by
  refine ⟨OMA.P_mo_490803.isSymmetricPair_proof,
    OMA.P_mo_490803.hasDerivAt_sigma,
    OMA.P_mo_490803.fixedTangent_eq,
    fun k _ c v hc => OMA.P_mo_490803.hasDerivAt_conj k c v hc,
    OMA.P_mo_490803.range_tangentVector_eq,
    OMA.P_mo_490803.injective_tangentVector,
    OMA.P_mo_490803.exists_isotropy_for_fixed,
    OMA.P_mo_490803.noncomm_negativeTangent,
    OMA.P_mo_490803.isotropySubgroup_and_quotient⟩
