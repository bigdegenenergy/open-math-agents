import OMAStatements.S_mo_108188

open OMA.S_mo_108188
open scoped BigOperators TensorProduct RealInnerProductSpace

namespace OMA.P_mo_108188

universe u

section HilbertWitness

abbrev HilbWitness : Type u := lp (fun _ : ULift.{u} ℕ => ℂ) 2

lemma not_finiteDimensional_hilbWitness : ¬ FiniteDimensional ℂ HilbWitness.{u} := by
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ => lp.single (E := fun _ : ULift.{u} ℕ => ℂ) 2 (ULift.up n) (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have heval := congrArg (fun x : HilbWitness.{u} => x (ULift.up i)) hg
    simp only [lp.coeFn_zero, Pi.zero_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul] at heval
    have hsum : ∑ j ∈ s, g j * lp.single (E := fun _ : ULift.{u} ℕ => ℂ) 2 (ULift.up j) (1 : ℂ) (ULift.up i) = g i := by
      rw [Finset.sum_eq_single i]
      · simp [lp.single_apply]
      · intro j _ hji
        have hne : ULift.up.{u} i ≠ ULift.up.{u} j := fun h => hji (ULift.up.inj h).symm
        simp [lp.single_apply, hne]
      · intro hni
        exact False.elim (hni hi)
    rw [hsum] at heval
    exact heval
  let d : ℕ := Module.finrank ℂ HilbWitness.{u}
  have hli_fin : LinearIndependent ℂ
      (fun k : Fin (d + 1) => lp.single (E := fun _ : ULift.{u} ℕ => ℂ) 2 (ULift.up k.val) (1 : ℂ)) :=
    hli.comp Fin.val Fin.val_injective
  have hle : Fintype.card (Fin (d + 1)) ≤ Module.finrank ℂ HilbWitness.{u} :=
    hli_fin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

end HilbertWitness

section ProjectiveNormHelpers

lemma exists_tensor_decomp {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (t : A ⊗[ℂ] B) :
    ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B), (∑ j, a j ⊗ₜ[ℂ] b j) = t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul x y =>
    exact ⟨1, fun _ => x, fun _ => y, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨n₁, a₁, b₁, rfl⟩
    rcases hy with ⟨n₂, a₂, b₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp

lemma projectiveNorm_tmul_le {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (a : A) (b : B) :
    projectiveNorm (a ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖ := by
  unfold projectiveNorm
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨n, a', b', -, rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact ⟨1, fun _ => a, fun _ => b, by simp, by simp⟩

lemma norm_linearMap_le_of_tmul_bound {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (Φ : (A ⊗[ℂ] B) →ₗ[ℂ] ℂ) {M : ℝ} (hM : 0 < M)
    (hΦ : ∀ a b, ‖Φ (a ⊗ₜ[ℂ] b)‖ ≤ M * (‖a‖ * ‖b‖)) (t : A ⊗[ℂ] B) :
    ‖Φ t‖ ≤ M * projectiveNorm t := by
  unfold projectiveNorm
  have hne : {r : ℝ | ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      (∑ j, a j ⊗ₜ[ℂ] b j) = t ∧ r = ∑ j, ‖a j‖ * ‖b j‖}.Nonempty := by
    rcases exists_tensor_decomp t with ⟨n, a, b, hsum⟩
    exact ⟨∑ j, ‖a j‖ * ‖b j‖, n, a, b, hsum, rfl⟩
  have hle : ‖Φ t‖ / M ≤ sInf {r : ℝ | ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      (∑ j, a j ⊗ₜ[ℂ] b j) = t ∧ r = ∑ j, ‖a j‖ * ‖b j‖} := by
    apply le_csInf hne
    rintro r ⟨n, a, b, rfl, rfl⟩
    rw [div_le_iff₀ hM]
    calc
      ‖Φ (∑ j, a j ⊗ₜ[ℂ] b j)‖ = ‖∑ j, Φ (a j ⊗ₜ[ℂ] b j)‖ := by rw [map_sum]
      _ ≤ ∑ j, ‖Φ (a j ⊗ₜ[ℂ] b j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, M * (‖a j‖ * ‖b j‖) := Finset.sum_le_sum fun j _ => hΦ (a j) (b j)
      _ = M * ∑ j, ‖a j‖ * ‖b j‖ := by rw [← Finset.mul_sum]
      _ = (∑ j, ‖a j‖ * ‖b j‖) * M := mul_comm _ _
  rwa [div_le_iff₀ hM, mul_comm] at hle

end ProjectiveNormHelpers

section DualInfiniteDim

lemma exists_linearIndependent_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hinf : ¬ FiniteDimensional ℂ E) :
    ∀ m : ℕ, ∃ v : Fin m → (E →L[ℂ] ℂ), LinearIndependent ℝ v := by
  intro m
  suffices h : ∀ m : ℕ, ∃ v : Fin m → (E →L[ℂ] ℂ), LinearIndependent ℂ v by
    rcases h m with ⟨v, hv⟩
    exact ⟨v, hv.restrict_scalars' ℝ⟩
  intro k
  induction k with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ k ih =>
    rcases ih with ⟨v, hv⟩
    let Ψ : E →ₗ[ℂ] (Fin k → ℂ) :=
      { toFun := fun x i => v i x
        map_add' := fun x y => by ext i; simp
        map_smul' := fun c x => by ext i; simp }
    have hker : ∃ x : E, x ≠ 0 ∧ ∀ i : Fin k, v i x = 0 := by
      by_contra hall
      push_neg at hall
      have hinj : Function.Injective Ψ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        by_contra hx0
        rcases hall x hx0 with ⟨i, hi⟩
        have hxi : Ψ x i = 0 := congrFun hx i
        exact hi hxi
      have : FiniteDimensional ℂ E := FiniteDimensional.of_injective Ψ hinj
      exact hinf this
    rcases hker with ⟨x, hx0, hvx⟩
    obtain ⟨φ, -, hφx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx0)
    have hφ_not_mem : φ ∉ Submodule.span ℂ (Set.range v) := by
      intro hmem
      have hzero_all : ∀ ψ ∈ Submodule.span ℂ (Set.range v), ψ x = 0 := by
        intro ψ hψ
        induction hψ using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨i, rfl⟩
          exact hvx i
        | zero => simp
        | add y z _ _ hy hz => simp [hy, hz]
        | smul c y _ hy => simp [hy]
      have hzero : φ x = 0 := hzero_all φ hmem
      rw [hφx] at hzero
      exact norm_ne_zero_iff.mpr hx0 (Complex.ofReal_eq_zero.mp hzero)
    refine ⟨Fin.cons φ v, ?_⟩
    rw [linearIndependent_fin_cons]
    exact ⟨hv, hφ_not_mem⟩

end DualInfiniteDim

section DvoretzkyRogers

lemma bernoulli_det_gt_one {k m : ℕ} (hkm : 2 * k < m) :
    0 < (1 / (2 * (k : ℝ) + 2)) ∧ (1 / (2 * (k : ℝ) + 2)) < 1 ∧
      1 < (1 - 1 / (2 * (k : ℝ) + 2)) ^ k * (1 + 1 / (2 * (k : ℝ) + 2)) ^ (m - k) := by
  let t : ℝ := 1 / (2 * (k : ℝ) + 2)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have ht_pos : 0 < t := one_div_pos.mpr hk_pos
  have ht_le_half : t ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) hk_nonneg)
  have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
  have h1mt_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht_lt_one)
  have h1pt_ge_one : 1 ≤ 1 + t := le_add_of_nonneg_right (le_of_lt ht_pos)
  have h1pt_pos : 0 < 1 + t := lt_of_lt_of_le zero_lt_one h1pt_ge_one
  refine ⟨ht_pos, ht_lt_one, ?_⟩
  have h1 : 1 - (k : ℝ) * t ^ 2 ≤ (1 - t ^ 2) ^ k := by
    have ht_sq_le : t ^ 2 ≤ 1 := by
      have : t ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (le_of_lt ht_pos) (le_of_lt ht_lt_one) 2
      simpa using this
    have hneg : (-2 : ℝ) ≤ -(t ^ 2) := by
      calc
        (-2 : ℝ) ≤ -1 := by norm_num
        _ ≤ -(t ^ 2) := neg_le_neg ht_sq_le
    have hbern := one_add_mul_le_pow hneg k
    have hL : 1 - (k : ℝ) * t ^ 2 = 1 + (k : ℝ) * -(t ^ 2) := by ring
    have hR : (1 - t ^ 2) ^ k = (1 + -(t ^ 2)) ^ k := by ring
    rw [hL, hR]
    exact hbern
  have h2 : (1 - t) ^ k * (1 + t) ^ k = (1 - t ^ 2) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have h3 : 1 < (1 - (k : ℝ) * t ^ 2) * (1 + t) := by
    have hkt1 : (k : ℝ) * t < 1 / 2 := by
      dsimp only [t]
      rw [mul_one_div, div_lt_iff₀ hk_pos]
      have hhalf : (1 / 2 : ℝ) * (2 * (k : ℝ) + 2) = (k : ℝ) + 1 := by ring
      rw [hhalf]
      exact lt_add_one (k : ℝ)
    have h1t : 1 + t ≤ 3 / 2 := by
      have : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [this]
      exact add_le_add le_rfl ht_le_half
    have hkt : (k : ℝ) * t * (1 + t) < 1 := by
      have hkt_nonneg : 0 ≤ (k : ℝ) * t := mul_nonneg hk_nonneg (le_of_lt ht_pos)
      calc
        (k : ℝ) * t * (1 + t) ≤ (k : ℝ) * t * (3 / 2) := mul_le_mul_of_nonneg_left h1t hkt_nonneg
        _ < (1 / 2) * (3 / 2) := mul_lt_mul_of_pos_right hkt1 (by norm_num)
        _ < 1 := by norm_num
    have hprod : (1 - (k : ℝ) * t ^ 2) * (1 + t) = 1 + t * (1 - (k : ℝ) * t * (1 + t)) := by ring
    rw [hprod]
    exact lt_add_of_pos_right 1 (mul_pos ht_pos (sub_pos.mpr hkt))
  have hpow : 1 < (1 - t) ^ k * (1 + t) ^ (k + 1) := by
    calc
      (1 : ℝ) < (1 - (k : ℝ) * t ^ 2) * (1 + t) := h3
      _ ≤ (1 - t ^ 2) ^ k * (1 + t) := mul_le_mul_of_nonneg_right h1 (le_of_lt h1pt_pos)
      _ = ((1 - t) ^ k * (1 + t) ^ k) * (1 + t) := by rw [← h2]
      _ = (1 - t) ^ k * (1 + t) ^ (k + 1) := by rw [pow_succ]; ring
  have hle_exp : k + 1 ≤ m - k := by omega
  have hmono : (1 + t) ^ (k + 1) ≤ (1 + t) ^ (m - k) :=
    pow_le_pow_right₀ h1pt_ge_one hle_exp
  have hnonneg : 0 ≤ (1 - t) ^ k := pow_nonneg h1mt_nonneg k
  calc
    (1 : ℝ) < (1 - t) ^ k * (1 + t) ^ (k + 1) := hpow
    _ ≤ (1 - t) ^ k * (1 + t) ^ (m - k) := mul_le_mul_of_nonneg_left hmono hnonneg

lemma dvoretzky_rogers_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hinf : ¬ FiniteDimensional ℂ E) (n : ℕ) (hn : 1 ≤ n) :
    ∃ φ : Fin n → (E →L[ℂ] ℂ),
      (∀ j, (1 / 2 : ℝ) ≤ ‖φ j‖) ∧
      (∀ x : E, ∑ j : Fin n, ‖φ j x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2) := by
  let m : ℕ := 2 * n
  have hm_pos : 0 < m := by omega
  rcases exists_linearIndependent_dual hinf m with ⟨v, hv⟩
  let Em := EuclideanSpace ℝ (Fin m)
  let Llin : Em →ₗ[ℝ] (E →L[ℂ] ℂ) :=
    { toFun := fun x => ∑ i : Fin m, x i • v i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_smul (x i) (y i) (v i)
      map_smul' := fun c x => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_smul c (x i) (v i) }
  let L : Em →L[ℝ] (E →L[ℂ] ℂ) := Llin.toContinuousLinearMap
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have hsub : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 : ∑ i : Fin m, (x - y) i • v i = 0 := hsub
    have hcoeff : ∀ i : Fin m, (x - y) i = 0 := by
      have := Fintype.linearIndependent_iff.mp hv (fun i => (x - y) i) h0
      exact this
    ext i
    exact sub_eq_zero.mp (hcoeff i)
  let ν : Em → ℝ := fun x => ‖L x‖
  have hν_cont : Continuous ν := continuous_norm.comp L.continuous
  have hν_nonneg : ∀ x, 0 ≤ ν x := fun x => norm_nonneg _
  have hν_add : ∀ x y, ν (x + y) ≤ ν x + ν y := fun x y => by
    dsimp only [ν]; rw [map_add]; exact norm_add_le _ _
  have hν_smul : ∀ (c : ℝ) (x : Em), ν (c • x) = |c| * ν x := fun c x => by
    dsimp only [ν]; rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hν_pos : ∀ x : Em, x ≠ 0 → 0 < ν x := by
    intro x hx
    dsimp only [ν]
    rw [norm_pos_iff]
    intro hLx
    exact hx (hL_inj (by simpa using hLx))
  have hSphere_ne : (Metric.sphere (0 : Em) 1).Nonempty := by
    let e0 : Em := EuclideanSpace.single ⟨0, hm_pos⟩ (1 : ℝ)
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [e0]
    rw [EuclideanSpace.norm_single, norm_one]
  have hSphere_cpt : IsCompact (Metric.sphere (0 : Em) 1) := isCompact_sphere 0 1
  obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
    hSphere_cpt.exists_isMinOn hSphere_ne hν_cont.continuousOn
  obtain ⟨x_max, hx_max_mem, hx_max_ge⟩ :=
    hSphere_cpt.exists_isMaxOn hSphere_ne hν_cont.continuousOn
  have hc_min_pos : 0 < ν x_min := by
    apply hν_pos
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx_min_mem
    norm_num at hx_min_mem
  have hc_max_pos : 0 < ν x_max := lt_of_lt_of_le hc_min_pos (hx_min_le hx_max_mem)
  have hν_lower : ∀ x : Em, ν x_min * ‖x‖ ≤ ν x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, ν]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Em) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hle : ν x_min ≤ ν (‖x‖⁻¹ • x) := hx_min_le hunit
      rw [hν_smul, abs_of_pos (inv_pos.mpr hnorm_pos)] at hle
      rwa [le_inv_mul_iff₀ hnorm_pos, mul_comm] at hle
  have hν_upper : ∀ x : Em, ν x ≤ ν x_max * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx, ν]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Em) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hge : ν (‖x‖⁻¹ • x) ≤ ν x_max := hx_max_ge hunit
      rw [hν_smul, abs_of_pos (inv_pos.mpr hnorm_pos)] at hge
      rwa [inv_mul_le_iff₀ hnorm_pos, mul_comm] at hge
  let K : Set (Em →L[ℝ] Em) := {T | ∀ x : Em, ν (T x) ≤ ‖x‖}
  have hK_closed : IsClosed K := by
    have hK_eq : K = ⋂ x : Em, {T : Em →L[ℝ] Em | ν (T x) ≤ ‖x‖} := by
      ext T; simp [K]
    rw [hK_eq]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    exact hν_cont.comp (ContinuousLinearMap.apply ℝ Em x).continuous
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨(ν x_min)⁻¹, fun T hT => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (le_of_lt hc_min_pos))
    intro x
    have h1 : ν x_min * ‖T x‖ ≤ ‖x‖ := le_trans (hν_lower (T x)) (hT x)
    rwa [inv_mul_eq_div, le_div_iff₀' hc_min_pos]
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  let r0 : ℝ := (ν x_max)⁻¹
  have hr0_pos : 0 < r0 := inv_pos.mpr hc_max_pos
  have hr0_mem : r0 • ContinuousLinearMap.id ℝ Em ∈ K := by
    intro x
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    rw [hν_smul, abs_of_pos hr0_pos]
    calc
      r0 * ν x ≤ r0 * (ν x_max * ‖x‖) := mul_le_mul_of_nonneg_left (hν_upper x) (le_of_lt hr0_pos)
      _ = ‖x‖ := by dsimp only [r0]; field_simp
  have hK_ne : K.Nonempty := ⟨r0 • ContinuousLinearMap.id ℝ Em, hr0_mem⟩
  let detFn : (Em →L[ℝ] Em) → ℝ := fun T => |LinearMap.det T.toLinearMap|
  have hdet_cont : Continuous detFn := by
    have htoMat : Continuous (fun T : Em →L[ℝ] Em =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis T.toLinearMap) := by
      let Φ : (Em →L[ℝ] Em) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis).toLinearMap.comp
          (ContinuousLinearMap.coeLM ℝ)
      exact Φ.continuous_of_finiteDimensional
    have hdet_eq : detFn = fun T =>
        |(LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis T.toLinearMap).det| := by
      ext T
      dsimp only [detFn]
      rw [LinearMap.det_toMatrix]
    rw [hdet_eq]
    exact continuous_abs.comp (continuous_id.matrix_det.comp htoMat)
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := hK_cpt.exists_isMaxOn hK_ne hdet_cont.continuousOn
  have hdetT₀_pos : 0 < detFn T₀ := by
    have hr0_det : detFn (r0 • ContinuousLinearMap.id ℝ Em) = r0 ^ m := by
      dsimp only [detFn]
      have hfin : Module.finrank ℝ Em = m := by simp [Em]
      have hcoe : (r0 • ContinuousLinearMap.id ℝ Em).toLinearMap = r0 • LinearMap.id := by ext x; rfl
      rw [hcoe, LinearMap.det_smul, LinearMap.det_id, mul_one, hfin, abs_of_pos (pow_pos hr0_pos m)]
    have hle : detFn (r0 • ContinuousLinearMap.id ℝ Em) ≤ detFn T₀ := hT₀_max hr0_mem
    rw [hr0_det] at hle
    exact lt_of_lt_of_le (pow_pos hr0_pos m) hle
  let N : Em → ℝ := fun x => ν (T₀ x)
  have hN_le : ∀ x : Em, N x ≤ ‖x‖ := hT₀_mem
  have hN_add : ∀ x y : Em, N (x + y) ≤ N x + N y := fun x y => by
    dsimp only [N]; rw [map_add]; exact hν_add _ _
  have hN_smul : ∀ (c : ℝ) (x : Em), N (c • x) = |c| * N x := fun c x => by
    dsimp only [N]; rw [map_smul]; exact hν_smul c _
  have hN_det_max : ∀ S : Em →L[ℝ] Em, (∀ x, N (S x) ≤ ‖x‖) → |LinearMap.det S.toLinearMap| ≤ 1 := by
    intro S hS
    have hcomp_mem : T₀.comp S ∈ K := fun x => hS x
    have hle : detFn (T₀.comp S) ≤ detFn T₀ := hT₀_max hcomp_mem
    dsimp only [detFn] at hle hdetT₀_pos
    have hcomp_eq : (T₀.comp S).toLinearMap = T₀.toLinearMap.comp S.toLinearMap := by ext x; rfl
    rw [hcomp_eq, LinearMap.det_comp, abs_mul] at hle
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hle) hdetT₀_pos
  have hbuild : ∀ k ≤ n, ∃ u : Fin k → Em, Orthonormal ℝ u ∧ ∀ j : Fin k, (1 / 2 : ℝ) ≤ N (u j) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨Fin.elim0, orthonormal_iff_ite.mpr fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨u, hu_ortho, hu_norm⟩
      let U : Submodule ℝ Em := Submodule.span ℝ (Set.range u)
      have hU_ortho_exists : ∃ z ∈ Uᗮ, (1 / 2 : ℝ) * ‖z‖ < N z := by
        by_contra hall
        push Not at hall
        have hkm : 2 * k < m := by omega
        obtain ⟨ht_pos, ht_lt_one, hdet_gt⟩ := bernoulli_det_gt_one hkm
        let t : ℝ := 1 / (2 * (k : ℝ) + 2)
        let P : Em →L[ℝ] Em := Uᗮ.subtypeL.comp Uᗮ.orthogonalProjectionOnto
        let S : Em →L[ℝ] Em := (1 - t) • ContinuousLinearMap.id ℝ Em + (2 * t) • P
        have hS_contr : ∀ x : Em, N (S x) ≤ ‖x‖ := by
          intro x
          have hSx : S x = (1 - t) • x + (2 * t) • (P x) := by simp [S]
          rw [hSx]
          have hPx_mem : P x ∈ Uᗮ := (Uᗮ.orthogonalProjectionOnto x).property
          have hPx_norm : ‖P x‖ ≤ ‖x‖ := by
            simpa [P] using Uᗮ.norm_orthogonalProjectionOnto_apply_le x
          calc
            N ((1 - t) • x + (2 * t) • P x)
                ≤ N ((1 - t) • x) + N ((2 * t) • P x) := hN_add _ _
            _ = |1 - t| * N x + |2 * t| * N (P x) := by rw [hN_smul, hN_smul]
            _ = (1 - t) * N x + (2 * t) * N (P x) := by
              rw [abs_of_pos (sub_pos.mpr ht_lt_one), abs_of_pos (mul_pos zero_lt_two ht_pos)]
            _ ≤ (1 - t) * ‖x‖ + (2 * t) * ((1 / 2 : ℝ) * ‖P x‖) := by
              have h1 := mul_le_mul_of_nonneg_left (hN_le x) (sub_nonneg.mpr (le_of_lt ht_lt_one))
              have h2 := mul_le_mul_of_nonneg_left (hall (P x) hPx_mem) (le_of_lt (mul_pos zero_lt_two ht_pos))
              exact add_le_add h1 h2
            _ = (1 - t) * ‖x‖ + t * ‖P x‖ := by ring
            _ ≤ (1 - t) * ‖x‖ + t * ‖x‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hPx_norm (le_of_lt ht_pos))
            _ = ‖x‖ := by ring
        have hS_det_le : |LinearMap.det S.toLinearMap| ≤ 1 := hN_det_max S hS_contr
        let sIdx : Set (Fin m) := {j : Fin m | j.val < k}
        let vExt : Fin m → Em := fun j => if h : j.val < k then u ⟨j.val, h⟩ else 0
        have hvExt_ortho : Orthonormal ℝ (sIdx.domRestrict vExt) := by
          rw [orthonormal_iff_ite]
          intro i j
          have hi : i.val.val < k := i.property
          have hj : j.val.val < k := j.property
          simp only [Set.domRestrict_apply, vExt, dif_pos hi, dif_pos hj]
          rw [orthonormal_iff_ite.mp hu_ortho]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.val.val, hi⟩ : Fin k) ≠ ⟨j.val.val, hj⟩ :=
              fun h => hij (Subtype.ext (Fin.ext (congrArg (Fin.val (n := k)) h)))
            simp [hij, hne]
        have hcard_m : Module.finrank ℝ Em = Fintype.card (Fin m) := by
          simp [Em]
        obtain ⟨b, hb⟩ := hvExt_ortho.exists_orthonormalBasis_extension_of_card_eq hcard_m
        have hS_diag : ∀ j : Fin m, S (b j) = (if j.val < k then (1 - t) else (1 + t)) • b j := by
          intro j
          by_cases hj : j.val < k
          · have hbj_mem : b j ∈ U := by
              have hbj_eq : b j = u ⟨j.val, hj⟩ := by
                have := hb j hj
                simpa [vExt, dif_pos hj] using this
              rw [hbj_eq]
              exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
            have hP_zero : P (b j) = 0 := by
              have hmem : b j ∈ Uᗮᗮ := by rwa [Submodule.orthogonal_orthogonal]
              have hproj : Uᗮ.orthogonalProjectionOnto (b j) = 0 :=
                (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr hmem
              simp [P, hproj]
            simp [S, hj, hP_zero]
          · have hbj_perp : b j ∈ Uᗮ := by
              rw [Submodule.mem_orthogonal]
              intro w hw
              induction hw using Submodule.span_induction with
              | mem y hy =>
                rcases hy with ⟨i, rfl⟩
                have hi_lt : i.val < m := by omega
                let i' : Fin m := ⟨i.val, hi_lt⟩
                have hi'_eq : b i' = u i := by
                  have hbi := hb i' i.isLt
                  dsimp only [vExt, i'] at hbi
                  rw [dif_pos i.isLt] at hbi
                  exact hbi
                rw [← hi'_eq]
                have hne : i' ≠ j := by
                  intro heq
                  apply hj
                  rw [← heq]
                  exact i.isLt
                exact (orthonormal_iff_ite.mp b.orthonormal i' j).trans (if_neg hne)
              | zero => simp
              | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
              | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]
            have hP_self : P (b j) = b j := by
              simp [P, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨b j, hbj_perp⟩]
            simp only [S, hj, ↓reduceIte, add_apply, smul_apply, ContinuousLinearMap.id_apply, hP_self]
            rw [← add_smul]
            congr 1
            ring
        have hmat : LinearMap.toMatrix b.toBasis b.toBasis S.toLinearMap =
            Matrix.diagonal (fun j : Fin m => if j.val < k then (1 - t) else (1 + t)) := by
          apply Matrix.ext
          intro i j
          rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b.coe_toBasis, hS_diag j,
            map_smul, Finsupp.smul_apply, smul_eq_mul, ← b.coe_toBasis, b.toBasis.repr_self,
            Finsupp.single_apply, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        have hdet_S : LinearMap.det S.toLinearMap = (1 - t) ^ k * (1 + t) ^ (m - k) := by
          rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal]
          have hcard_lt : (Finset.univ.filter (fun j : Fin m => j.val < k)).card = k := by
            have hbij : Finset.univ.filter (fun j : Fin m => j.val < k) =
                Finset.univ.image (Fin.castLE (by omega : k ≤ m)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
              · rintro ⟨i, rfl⟩; exact i.isLt
            rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
          have hcard_ge : (Finset.univ.filter (fun j : Fin m => ¬ j.val < k)).card = m - k := by
            have heq : Finset.univ.filter (fun j : Fin m => ¬ j.val < k) =
                Finset.univ \ Finset.univ.filter (fun j : Fin m => j.val < k) := by
              ext j; simp
            rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_lt]
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_lt, hcard_ge]
        rw [hdet_S, abs_of_pos (lt_trans zero_lt_one hdet_gt)] at hS_det_le
        exact not_lt_of_ge hS_det_le hdet_gt
      rcases hU_ortho_exists with ⟨z, hz_perp, hz_gt⟩
      have hz_ne : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero, mul_zero] at hz_gt
        have hN0 : N 0 = 0 := by simp [N, ν]
        rw [hN0] at hz_gt
        exact lt_irrefl 0 hz_gt
      have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      let u_new : Em := ‖z‖⁻¹ • z
      have hu_new_norm : ‖u_new‖ = 1 := by
        dsimp only [u_new]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hznorm_pos),
          inv_mul_cancel₀ (ne_of_gt hznorm_pos)]
      have hu_new_N : (1 / 2 : ℝ) ≤ N u_new := by
        dsimp only [u_new]
        rw [hN_smul, abs_of_pos (inv_pos.mpr hznorm_pos)]
        exact (le_inv_mul_iff₀ hznorm_pos).mpr (by rw [mul_comm]; exact le_of_lt hz_gt)
      have hu_new_perp : ∀ j : Fin k, ⟪u_new, u j⟫ = 0 := by
        intro j
        have huj : u j ∈ U := Submodule.subset_span ⟨j, rfl⟩
        have hinner := hz_perp (u j) huj
        dsimp only [u_new]
        rw [inner_smul_left, real_inner_comm, hinner, mul_zero]
      refine ⟨Fin.snoc u u_new, ?_, ?_⟩
      · rw [orthonormal_iff_ite]
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [real_inner_self_eq_norm_sq, hu_new_norm]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, hu_new_perp j']
          rw [if_neg (Fin.castSucc_ne_last j').symm]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [real_inner_comm, hu_new_perp i', if_neg (Fin.castSucc_ne_last i')]
        · simp only [Fin.snoc_castSucc]
          rw [orthonormal_iff_ite.mp hu_ortho i' j']
          simp [Fin.castSucc_inj]
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa using hu_new_N
        · simpa using hu_norm j'
  rcases hbuild n le_rfl with ⟨u, hu_ortho, hu_N⟩
  let φ : Fin n → (E →L[ℂ] ℂ) := fun j => L (T₀ (u j))
  refine ⟨φ, hu_N, ?_⟩
  intro x
  have hreal_bound : ∀ a : Fin n → ℝ, ‖∑ j : Fin n, a j • φ j‖ ≤ √(∑ j : Fin n, a j ^ 2) := by
    intro a
    have hsum_eq : ∑ j : Fin n, a j • φ j = L (T₀ (∑ j : Fin n, a j • u j)) := by
      simp [φ, map_sum, map_smul]
    rw [hsum_eq]
    have hnorm_u : ‖∑ j : Fin n, a j • u j‖ = √(∑ j : Fin n, a j ^ 2) := by
      have hsq : ‖∑ j : Fin n, a j • u j‖ ^ 2 = ∑ j : Fin n, a j ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hu_ortho]
        simp [sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [← hnorm_u]
    exact hN_le (∑ j : Fin n, a j • u j)
  have hre : ∑ j : Fin n, (φ j x).re ^ 2 ≤ ‖x‖ ^ 2 := by
    let a : Fin n → ℝ := fun j => (φ j x).re
    have h1 : ∑ j : Fin n, a j ^ 2 ≤ √(∑ j : Fin n, a j ^ 2) * ‖x‖ := by
      have heval : ((∑ j : Fin n, a j • φ j) x).re = ∑ j : Fin n, a j ^ 2 := by
        simp [a, sq]
      calc
        ∑ j : Fin n, a j ^ 2 = ((∑ j : Fin n, a j • φ j) x).re := heval.symm
        _ ≤ ‖(∑ j : Fin n, a j • φ j) x‖ := Complex.re_le_norm _
        _ ≤ ‖∑ j : Fin n, a j • φ j‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ √(∑ j : Fin n, a j ^ 2) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hreal_bound a) (norm_nonneg x)
    have hnonneg : 0 ≤ ∑ j : Fin n, a j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsq : √(∑ j : Fin n, a j ^ 2) ≤ ‖x‖ := by
      by_cases hz : √(∑ j : Fin n, a j ^ 2) = 0
      · rw [hz]; exact norm_nonneg x
      · have hpos : 0 < √(∑ j : Fin n, a j ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
        have hmul : √(∑ j : Fin n, a j ^ 2) * √(∑ j : Fin n, a j ^ 2) ≤
            √(∑ j : Fin n, a j ^ 2) * ‖x‖ := by
          rwa [Real.mul_self_sqrt hnonneg]
        exact le_of_mul_le_mul_left hmul hpos
    calc
      ∑ j : Fin n, a j ^ 2 = (√(∑ j : Fin n, a j ^ 2)) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  have him : ∑ j : Fin n, (φ j x).im ^ 2 ≤ ‖x‖ ^ 2 := by
    let b : Fin n → ℝ := fun j => (φ j x).im
    have h1 : ∑ j : Fin n, b j ^ 2 ≤ √(∑ j : Fin n, b j ^ 2) * ‖x‖ := by
      have heval : ((∑ j : Fin n, b j • φ j) x).im = ∑ j : Fin n, b j ^ 2 := by
        simp [b, sq]
      calc
        ∑ j : Fin n, b j ^ 2 = ((∑ j : Fin n, b j • φ j) x).im := heval.symm
        _ ≤ ‖(∑ j : Fin n, b j • φ j) x‖ := Complex.im_le_norm _
        _ ≤ ‖∑ j : Fin n, b j • φ j‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ √(∑ j : Fin n, b j ^ 2) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hreal_bound b) (norm_nonneg x)
    have hnonneg : 0 ≤ ∑ j : Fin n, b j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsq : √(∑ j : Fin n, b j ^ 2) ≤ ‖x‖ := by
      by_cases hz : √(∑ j : Fin n, b j ^ 2) = 0
      · rw [hz]; exact norm_nonneg x
      · have hpos : 0 < √(∑ j : Fin n, b j ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
        have hmul : √(∑ j : Fin n, b j ^ 2) * √(∑ j : Fin n, b j ^ 2) ≤
            √(∑ j : Fin n, b j ^ 2) * ‖x‖ := by
          rwa [Real.mul_self_sqrt hnonneg]
        exact le_of_mul_le_mul_left hmul hpos
    calc
      ∑ j : Fin n, b j ^ 2 = (√(∑ j : Fin n, b j ^ 2)) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  calc
    ∑ j : Fin n, ‖φ j x‖ ^ 2 = ∑ j : Fin n, ((φ j x).re ^ 2 + (φ j x).im ^ 2) := by
      congr 1; ext j; exact hnorm_sq (φ j x)
    _ = (∑ j : Fin n, (φ j x).re ^ 2) + ∑ j : Fin n, (φ j x).im ^ 2 := Finset.sum_add_distrib
    _ ≤ ‖x‖ ^ 2 + ‖x‖ ^ 2 := add_le_add hre him
    _ = 2 * ‖x‖ ^ 2 := by ring

end DvoretzkyRogers

section SignedProducts

def signVal (b : Bool) : ℝ := if b then 1 else -1

lemma signVal_sq (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

lemma norm_signVal_cast (b : Bool) : ‖(signVal b : ℂ)‖ = 1 := by
  cases b <;> simp [signVal]

lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> norm_num [signVal]

lemma sum_signVal_smul_eq_zero {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a : Fin n) (F : (Fin n → Bool) → M)
    (hF : ∀ ε : Fin n → Bool, F (Function.update ε a (!ε a)) = F ε) :
    ∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • F ε = 0 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε => Function.update ε a (!ε a)
      invFun := fun ε => Function.update ε a (!ε a)
      left_inv := fun ε => by
        ext j
        by_cases h : j = a
        · subst h; simp
        · simp [Function.update, h]
      right_inv := fun ε => by
        ext j
        by_cases h : j = a
        · subst h; simp
        · simp [Function.update, h] }
  have hneg : ∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • F ε =
      -(∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • F ε) := by
    calc
      ∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • F ε
          = ∑ ε : Fin n → Bool, (signVal ((flip ε) a) : ℂ) • F (flip ε) :=
            (Equiv.sum_comp flip _).symm
      _ = ∑ ε : Fin n → Bool, -((signVal (ε a) : ℂ) • F ε) := by
            congr 1; ext ε
            simp only [flip, Equiv.coe_fn_mk, Function.update_self, signVal_not,
              Complex.ofReal_neg, neg_smul, hF ε]
      _ = -(∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • F ε) := by rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) • ∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • F ε = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • F ε)]
    exact congrArg ((∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • F ε) + ·) hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

def signedProd {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (A : Fin n → R)
    (l : List (Fin n)) (ε : Fin n → Bool) : R :=
  (l.map (fun j => (1 : R) + (signVal (ε j) : ℂ) • A j)).prod

lemma signedProd_indep {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (A : Fin n → R)
    (l : List (Fin n)) (a : Fin n) (ha : a ∉ l) (ε : Fin n → Bool) :
    signedProd A l (Function.update ε a (!ε a)) = signedProd A l ε := by
  dsimp only [signedProd]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hne : j ≠ a := fun h => ha (h ▸ hj)
  simp [Function.update, hne]

lemma sum_signedProd {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (A : Fin n → R) :
    ∀ l : List (Fin n), l.Nodup →
      (∑ ε : Fin n → Bool, signedProd A l ε = ((2 : ℂ) ^ n) • (1 : R)) ∧
      (∀ k : Fin n, ∑ ε : Fin n → Bool, (signVal (ε k) : ℂ) • signedProd A l ε =
        if k ∈ l then ((2 : ℂ) ^ n) • A k else 0) := by
  intro l hl
  induction l with
  | nil =>
    constructor
    · simp [signedProd, Finset.card_univ, Algebra.smul_def, map_ofNat]
    · intro k
      simp only [signedProd, List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte]
      exact sum_signVal_smul_eq_zero k (fun _ => (1 : R)) (fun _ => rfl)
  | cons a l' ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨ha_not_mem, hl'_nodup⟩
    rcases ih hl'_nodup with ⟨ih0, ihk⟩
    have hcons : ∀ ε : Fin n → Bool,
        signedProd A (a :: l') ε = signedProd A l' ε + (signVal (ε a) : ℂ) • (A a * signedProd A l' ε) := by
      intro ε
      simp [signedProd, add_mul, smul_mul_assoc]
    have h0 : ∑ ε : Fin n → Bool, signedProd A (a :: l') ε = ((2 : ℂ) ^ n) • (1 : R) := by
      simp_rw [hcons]
      rw [Finset.sum_add_distrib, ih0]
      have hvanish : ∑ ε : Fin n → Bool, (signVal (ε a) : ℂ) • (A a * signedProd A l' ε) = 0 := by
        apply sum_signVal_smul_eq_zero a
        intro ε
        rw [signedProd_indep A l' a ha_not_mem ε]
      rw [hvanish, add_zero]
    refine ⟨h0, fun k => ?_⟩
    by_cases hka : k = a
    · subst hka
      simp only [List.mem_cons, true_or, ↓reduceIte]
      simp_rw [hcons, smul_add, smul_smul]
      rw [Finset.sum_add_distrib]
      have hfirst : ∑ ε : Fin n → Bool, (signVal (ε k) : ℂ) • signedProd A l' ε = 0 := by
        rw [ihk k, if_neg ha_not_mem]
      have hsecond : ∑ ε : Fin n → Bool, ((signVal (ε k) : ℂ) * (signVal (ε k) : ℂ)) •
          (A k * signedProd A l' ε) = ((2 : ℂ) ^ n) • A k := by
        have hsq : ∀ ε : Fin n → Bool, (signVal (ε k) : ℂ) * (signVal (ε k) : ℂ) = 1 := by
          intro ε; exact_mod_cast signVal_sq (ε k)
        simp_rw [hsq, one_smul, ← Finset.mul_sum, ih0, mul_smul_comm, mul_one]
      rw [hfirst, zero_add, hsecond]
    · simp only [List.mem_cons, hka, false_or]
      simp_rw [hcons, smul_add]
      rw [Finset.sum_add_distrib, ihk k]
      have hsecond : ∑ ε : Fin n → Bool, (signVal (ε k) : ℂ) • ((signVal (ε a) : ℂ) •
          (A a * signedProd A l' ε)) = 0 := by
        have hswap : ∀ ε : Fin n → Bool,
            (signVal (ε k) : ℂ) • ((signVal (ε a) : ℂ) • (A a * signedProd A l' ε)) =
            (signVal (ε a) : ℂ) • ((signVal (ε k) : ℂ) • (A a * signedProd A l' ε)) := by
          intro ε; rw [smul_comm]
        simp_rw [hswap]
        apply sum_signVal_smul_eq_zero a
        intro ε
        rw [signedProd_indep A l' a ha_not_mem ε, Function.update_of_ne hka]
      rw [hsecond, add_zero]

lemma norm_one_add_I_smul_selfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hsa : ContinuousLinearMap.adjoint T = T)
    (hT : ‖T‖ ≤ 1) (r : ℝ) :
    ‖(1 : H →L[ℂ] H) + ((r : ℂ) * Complex.I) • T‖ ≤ √(1 + r ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hsq : ‖((1 : H →L[ℂ] H) + ((r : ℂ) * Complex.I) • T) x‖ ^ 2 ≤ (1 + r ^ 2) * ‖x‖ ^ 2 := by
    have hinner_real : (inner ℂ x (T x)).im = 0 := by
      have hconj : starRingEnd ℂ (inner ℂ x (T x)) = inner ℂ x (T x) := by
        rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hsa]
      exact Complex.conj_eq_iff_im.mp hconj
    have hre_zero : (inner ℂ x (((r : ℂ) * Complex.I) • T x)).re = 0 := by
      rw [inner_smul_right]
      simp [hinner_real]
    have hnorm_sq : ‖x + ((r : ℂ) * Complex.I) • T x‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * (inner ℂ x (((r : ℂ) * Complex.I) • T x)).re + ‖((r : ℂ) * Complex.I) • T x‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) x (((r : ℂ) * Complex.I) • T x)
    have happly : ((1 : H →L[ℂ] H) + ((r : ℂ) * Complex.I) • T) x = x + ((r : ℂ) * Complex.I) • T x := by
      simp
    rw [happly, hnorm_sq, hre_zero, mul_zero, add_zero]
    have hTx : ‖((r : ℂ) * Complex.I) • T x‖ ≤ |r| * ‖x‖ := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      calc
        |r| * ‖T x‖ ≤ |r| * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (abs_nonneg r)
        _ ≤ |r| * (1 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (norm_nonneg x)) (abs_nonneg r)
        _ = |r| * ‖x‖ := by rw [one_mul]
    have hTx_sq : ‖((r : ℂ) * Complex.I) • T x‖ ^ 2 ≤ r ^ 2 * ‖x‖ ^ 2 := by
      calc
        ‖((r : ℂ) * Complex.I) • T x‖ ^ 2 ≤ (|r| * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hTx 2
        _ = r ^ 2 * ‖x‖ ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  have hsqrt : √(‖((1 : H →L[ℂ] H) + ((r : ℂ) * Complex.I) • T) x‖ ^ 2) ≤
      √((1 + r ^ 2) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

lemma norm_signedProd_le_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (hn : 1 ≤ n) (T : Fin n → (H →L[ℂ] H))
    (hsa : ∀ j, ContinuousLinearMap.adjoint (T j) = T j)
    (hT : ∀ j, ‖T j‖ ≤ 1) (ε : Fin n → Bool) :
    ‖signedProd (fun j => (((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.I) • T j) (List.finRange n) ε‖ ≤ 2 := by
  let A : Fin n → (H →L[ℂ] H) := fun j => (((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.I) • T j
  have hfactor : ∀ j : Fin n, ‖(1 : H →L[ℂ] H) + (signVal (ε j) : ℂ) • A j‖ ≤ √(1 + 1 / (n : ℝ)) := by
    intro j
    have heq : (signVal (ε j) : ℂ) • A j = (((signVal (ε j) / √(n : ℝ) : ℝ) : ℂ) * Complex.I) • T j := by
      dsimp only [A]
      rw [smul_smul]
      congr 1
      push_cast
      ring
    rw [heq]
    have hsq : (signVal (ε j) / √(n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      rw [div_pow, sq, signVal_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    simpa [hsq] using norm_one_add_I_smul_selfAdjoint (T j) (hsa j) (hT j) (signVal (ε j) / √(n : ℝ))
  have hlist_norm : ∀ l : List (Fin n),
      ‖signedProd A l ε‖ ≤ (√(1 + 1 / (n : ℝ))) ^ l.length := by
    intro l
    induction l with
    | nil =>
      simp only [signedProd, List.map_nil, List.prod_nil, List.length_nil, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | cons a l' ih =>
      simp only [signedProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      calc
        ‖((1 : H →L[ℂ] H) + (signVal (ε a) : ℂ) • A a) * signedProd A l' ε‖
            ≤ ‖(1 : H →L[ℂ] H) + (signVal (ε a) : ℂ) • A a‖ * ‖signedProd A l' ε‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ √(1 + 1 / (n : ℝ)) * (√(1 + 1 / (n : ℝ))) ^ l'.length :=
              mul_le_mul (hfactor a) ih (norm_nonneg _) (Real.sqrt_nonneg _)
  have h1 := hlist_norm (List.finRange n)
  rw [List.length_finRange] at h1
  have hexp_step : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  have hpow : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc
      (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hexp_step n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
  have hsqrt_pow : (√(1 + 1 / (n : ℝ))) ^ n ≤ 2 := by
    have hnonneg : 0 ≤ 1 + 1 / (n : ℝ) := by positivity
    have hsq : ((√(1 + 1 / (n : ℝ))) ^ n) ^ 2 ≤ 4 := by
      calc
        ((√(1 + 1 / (n : ℝ))) ^ n) ^ 2 = ((√(1 + 1 / (n : ℝ))) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (1 + 1 / (n : ℝ)) ^ n := by rw [Real.sq_sqrt hnonneg]
        _ ≤ Real.exp 1 := hpow
        _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hpow_nonneg : 0 ≤ (√(1 + 1 / (n : ℝ))) ^ n := pow_nonneg (Real.sqrt_nonneg _) n
    nlinarith
  exact le_trans h1 hsqrt_pow

end SignedProducts

end OMA.P_mo_108188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108188.main) := by
  intro hmain
  open OMA.P_mo_108188 in
  rcases hmain HilbWitness not_finiteDimensional_hilbWitness with
    ⟨A, B, hA_inf, hB_inf, f, hf_dense, C, hC_pos, hf_bound⟩
  let δ : ℝ := 1 / (16 * C)
  have hδ_pos : 0 < δ := by positivity
  let n : ℕ := Nat.ceil ((128 * C ^ 2) ^ 2) + 1
  have hn_pos : 1 ≤ n := Nat.le_add_left 1 _
  have hn_gt : (128 * C ^ 2) ^ 2 < (n : ℝ) := by
    dsimp only [n]
    push_cast
    linarith [Nat.le_ceil ((128 * C ^ 2) ^ 2)]
  have hsqrt_n_gt : 128 * C ^ 2 < √(n : ℝ) := by
    have hnonneg : 0 ≤ 128 * C ^ 2 := by positivity
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  obtain ⟨φ, hφ_lb, hφ_sq⟩ := dvoretzky_rogers_dual hA_inf n hn_pos
  obtain ⟨ψ, hψ_lb, hψ_sq⟩ := dvoretzky_rogers_dual hB_inf n hn_pos
  let Φ : Fin n → (A.Carrier ⊗[ℂ] B.Carrier) →ₗ[ℂ] ℂ := fun j =>
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b => φ j a * ψ j b)
      (fun a₁ a₂ b => by simp [add_mul])
      (fun c a b => by simp [mul_assoc])
      (fun a b₁ b₂ => by simp [mul_add])
      (fun c a b => by simp [mul_left_comm]))
  have hΦ_tmul : ∀ j a b, Φ j (a ⊗ₜ[ℂ] b) = φ j a * ψ j b := fun j a b => rfl
  have hΦ_comb_bound : ∀ (ζ : Fin n → ℂ), (∀ j, ‖ζ j‖ ≤ 1) →
      ∀ t : A.Carrier ⊗[ℂ] B.Carrier, ‖(∑ j : Fin n, ζ j • Φ j) t‖ ≤ (2 * C) * ‖f t‖ := by
    intro ζ hζ t
    have htmul : ∀ a b, ‖(∑ j : Fin n, ζ j • Φ j) (a ⊗ₜ[ℂ] b)‖ ≤ 2 * (‖a‖ * ‖b‖) := by
      intro a b
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hΦ_tmul]
      calc
        ‖∑ j : Fin n, ζ j * (φ j a * ψ j b)‖
            ≤ ∑ j : Fin n, ‖ζ j * (φ j a * ψ j b)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, ‖φ j a‖ * ‖ψ j b‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, norm_mul]
          calc
            ‖ζ j‖ * (‖φ j a‖ * ‖ψ j b‖) ≤ 1 * (‖φ j a‖ * ‖ψ j b‖) :=
              mul_le_mul_of_nonneg_right (hζ j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖φ j a‖ * ‖ψ j b‖ := one_mul _
        _ ≤ √(∑ j : Fin n, ‖φ j a‖ ^ 2) * √(∑ j : Fin n, ‖ψ j b‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ √(2 * ‖a‖ ^ 2) * √(2 * ‖b‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (hφ_sq a)) (Real.sqrt_le_sqrt (hψ_sq b))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * (‖a‖ * ‖b‖) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (norm_nonneg a), Real.sqrt_sq (norm_nonneg b)]
          ring_nf
          rw [Real.sq_sqrt (by norm_num)]
          ring
    calc
      ‖(∑ j : Fin n, ζ j • Φ j) t‖ ≤ 2 * projectiveNorm t :=
        norm_linearMap_le_of_tmul_bound _ (by norm_num) htmul t
      _ ≤ 2 * (C * ‖f t‖) := mul_le_mul_of_nonneg_left (hf_bound t).1 (by norm_num)
      _ = (2 * C) * ‖f t‖ := by ring
  have hΦ_single_bound : ∀ j : Fin n, ∀ t : A.Carrier ⊗[ℂ] B.Carrier,
      ‖Φ j t‖ ≤ (2 * C) * ‖f t‖ := by
    intro j t
    let ζ : Fin n → ℂ := fun i => if i = j then 1 else 0
    have hζ : ∀ i, ‖ζ i‖ ≤ 1 := by
      intro i; dsimp only [ζ]; split_ifs <;> simp
    have hsum : (∑ i : Fin n, ζ i • Φ i) t = Φ j t := by
      simp [ζ]
    rw [← hsum]
    exact hΦ_comb_bound ζ hζ t
  let fLin : (A.Carrier ⊗[ℂ] B.Carrier) →ₗ[ℂ] (HilbWitness →L[ℂ] HilbWitness) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := map_smul f }
  have hfLin_dense : DenseRange fLin := hf_dense
  let Λ : Fin n → (HilbWitness →L[ℂ] HilbWitness) →L[ℂ] ℂ := fun j =>
    (Φ j).extendOfNorm fLin
  have hΛ_eq : ∀ j t, Λ j (f t) = Φ j t := fun j t =>
    LinearMap.extendOfNorm_eq hfLin_dense ⟨2 * C, hΦ_single_bound j⟩ t
  have hΛ_comb_bound : ∀ (ζ : Fin n → ℂ), (∀ j, ‖ζ j‖ ≤ 1) →
      ∀ X : HilbWitness →L[ℂ] HilbWitness, ‖(∑ j : Fin n, ζ j • Λ j) X‖ ≤ (2 * C) * ‖X‖ := by
    intro ζ hζ
    have hmem : ∀ X ∈ LinearMap.range fLin, ‖(∑ j : Fin n, ζ j • Λ j) X‖ ≤ (2 * C) * ‖X‖ := by
      rintro _ ⟨t, rfl⟩
      change ‖(∑ j : Fin n, ζ j • Λ j) (f t)‖ ≤ (2 * C) * ‖f t‖
      have heq : (∑ j : Fin n, ζ j • Λ j) (f t) = (∑ j : Fin n, ζ j • Φ j) t := by
        simp [hΛ_eq]
      rw [heq]
      exact hΦ_comb_bound ζ hζ t
    exact hfLin_dense.induction hmem (isClosed_le (by fun_prop) (by fun_prop))
  have hΛ_sa_exists : ∀ j : Fin n, ∃ T : HilbWitness →L[ℂ] HilbWitness,
      ContinuousLinearMap.adjoint T = T ∧ ‖T‖ ≤ 1 ∧ δ / 2 ≤ ‖Λ j T‖ := by
    intro j
    have ha_exists : ∃ a : A.Carrier, ‖a‖ ≤ 1 ∧ (1 / 4 : ℝ) ≤ ‖φ j a‖ := by
      have hlt : (1 / 4 : ℝ) < ‖φ j‖ := lt_of_lt_of_le (by norm_num) (hφ_lb j)
      by_contra hall
      push_neg at hall
      have hle : ‖φ j‖ ≤ 1 / 4 := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro a
        by_cases ha0 : a = 0
        · simp [ha0]
        · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
          have hunit : ‖((‖a‖⁻¹ : ℝ) : ℂ) • a‖ ≤ 1 := by
            rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hpos)]
          have h1 := le_of_lt (hall (((‖a‖⁻¹ : ℝ) : ℂ) • a) hunit)
          rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm] at h1
          rwa [inv_mul_le_iff₀ hpos, mul_comm] at h1
      linarith
    have hb_exists : ∃ b : B.Carrier, ‖b‖ ≤ 1 ∧ (1 / 4 : ℝ) ≤ ‖ψ j b‖ := by
      have hlt : (1 / 4 : ℝ) < ‖ψ j‖ := lt_of_lt_of_le (by norm_num) (hψ_lb j)
      by_contra hall
      push_neg at hall
      have hle : ‖ψ j‖ ≤ 1 / 4 := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro b
        by_cases hb0 : b = 0
        · simp [hb0]
        · have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
          have hunit : ‖((‖b‖⁻¹ : ℝ) : ℂ) • b‖ ≤ 1 := by
            rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hpos)]
          have h1 := le_of_lt (hall (((‖b‖⁻¹ : ℝ) : ℂ) • b) hunit)
          rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm] at h1
          rwa [inv_mul_le_iff₀ hpos, mul_comm] at h1
      linarith
    rcases ha_exists with ⟨a, ha_norm, ha_lb⟩
    rcases hb_exists with ⟨b, hb_norm, hb_lb⟩
    let X : HilbWitness →L[ℂ] HilbWitness := ((C⁻¹ : ℝ) : ℂ) • f (a ⊗ₜ[ℂ] b)
    have hX_norm : ‖X‖ ≤ 1 := by
      dsimp only [X]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC_pos)]
      have hft : ‖f (a ⊗ₜ[ℂ] b)‖ ≤ C := by
        calc
          ‖f (a ⊗ₜ[ℂ] b)‖ ≤ C * projectiveNorm (a ⊗ₜ[ℂ] b) := (hf_bound _).2
          _ ≤ C * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left (projectiveNorm_tmul_le a b) (le_of_lt hC_pos)
          _ ≤ C * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ha_norm hb_norm (norm_nonneg b) zero_le_one) (le_of_lt hC_pos)
          _ = C := by ring
      calc
        C⁻¹ * ‖f (a ⊗ₜ[ℂ] b)‖ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left hft (inv_nonneg.mpr (le_of_lt hC_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hC_pos)
    have hΛX_lb : δ ≤ ‖Λ j X‖ := by
      dsimp only [X, δ]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC_pos),
        hΛ_eq, hΦ_tmul, norm_mul]
      have hmul : (1 / 16 : ℝ) ≤ ‖φ j a‖ * ‖ψ j b‖ := by
        nlinarith [norm_nonneg (φ j a), norm_nonneg (ψ j b)]
      calc
        1 / (16 * C) = C⁻¹ * (1 / 16) := by field_simp
        _ ≤ C⁻¹ * (‖φ j a‖ * ‖ψ j b‖) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hC_pos))
    let T1 : HilbWitness →L[ℂ] HilbWitness := ((1 / 2 : ℝ) : ℂ) • (X + ContinuousLinearMap.adjoint X)
    let T2 : HilbWitness →L[ℂ] HilbWitness := (((1 / 2 : ℝ) : ℂ) * (-Complex.I)) • (X - ContinuousLinearMap.adjoint X)
    have hX_decomp : X = T1 + Complex.I • T2 := by
      dsimp only [T1, T2]
      rw [smul_smul]
      have h1 : Complex.I * (((1 / 2 : ℝ) : ℂ) * -Complex.I) = ((1 / 2 : ℝ) : ℂ) := by
        have hI : Complex.I * -Complex.I = 1 := by simp
        calc
          Complex.I * (((1 / 2 : ℝ) : ℂ) * -Complex.I)
              = ((1 / 2 : ℝ) : ℂ) * (Complex.I * -Complex.I) := by ring
          _ = ((1 / 2 : ℝ) : ℂ) := by rw [hI, mul_one]
      rw [h1, ← smul_add]
      have hsum : (X + ContinuousLinearMap.adjoint X) + (X - ContinuousLinearMap.adjoint X) = (2 : ℂ) • X := by
        ext x; simp [two_smul]
      rw [hsum, smul_smul]
      have hhalf : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by norm_num
      rw [hhalf, one_smul]
    have hT1_sa : ContinuousLinearMap.adjoint T1 = T1 := by
      dsimp only [T1]
      rw [map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm, Complex.conj_ofReal]
    have hT2_sa : ContinuousLinearMap.adjoint T2 = T2 := by
      dsimp only [T2]
      rw [map_smulₛₗ, map_sub, ContinuousLinearMap.adjoint_adjoint]
      have hstar : starRingEnd ℂ (((1 / 2 : ℝ) : ℂ) * -Complex.I) = -(((1 / 2 : ℝ) : ℂ) * -Complex.I) := by
        rw [map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I]
        ring
      rw [hstar, neg_smul, ← smul_neg, neg_sub]
    have hT1_norm : ‖T1‖ ≤ 1 := by
      dsimp only [T1]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hadj : ‖ContinuousLinearMap.adjoint X‖ = ‖X‖ := ContinuousLinearMap.adjoint.norm_map X
      have hadd := norm_add_le X (ContinuousLinearMap.adjoint X)
      linarith
    have hT2_norm : ‖T2‖ ≤ 1 := by
      dsimp only [T2]
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        norm_neg, Complex.norm_I, mul_one]
      have hadj : ‖ContinuousLinearMap.adjoint X‖ = ‖X‖ := ContinuousLinearMap.adjoint.norm_map X
      have hsub := norm_sub_le X (ContinuousLinearMap.adjoint X)
      linarith
    have htri : δ ≤ ‖Λ j T1‖ + ‖Λ j T2‖ := by
      calc
        δ ≤ ‖Λ j X‖ := hΛX_lb
        _ = ‖Λ j T1 + Complex.I • Λ j T2‖ := by rw [hX_decomp, map_add, (Λ j).map_smul Complex.I T2]
        _ ≤ ‖Λ j T1‖ + ‖Complex.I • Λ j T2‖ := norm_add_le _ _
        _ = ‖Λ j T1‖ + ‖Λ j T2‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    by_cases h1 : δ / 2 ≤ ‖Λ j T1‖
    · exact ⟨T1, hT1_sa, hT1_norm, h1⟩
    · exact ⟨T2, hT2_sa, hT2_norm, by linarith⟩
  choose T hT_sa hT_norm hT_lb using hΛ_sa_exists
  let ζ : Fin n → ℂ := fun j => starRingEnd ℂ (Λ j (T j)) / (‖Λ j (T j)‖ : ℂ)
  have hζ_norm : ∀ j : Fin n, ‖ζ j‖ = 1 := by
    intro j
    have hpos : 0 < ‖Λ j (T j)‖ := lt_of_lt_of_le (half_pos hδ_pos) (hT_lb j)
    dsimp only [ζ]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      div_self (ne_of_gt hpos)]
  have hζ_mul : ∀ j : Fin n, ζ j * Λ j (T j) = (‖Λ j (T j)‖ : ℂ) := by
    intro j
    have hpos : 0 < ‖Λ j (T j)‖ := lt_of_lt_of_le (half_pos hδ_pos) (hT_lb j)
    have hne : (‖Λ j (T j)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    dsimp only [ζ]
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ hne]
  let Aop : Fin n → (HilbWitness →L[ℂ] HilbWitness) :=
    fun j => (((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.I) • T j
  let U : (Fin n → Bool) → (HilbWitness →L[ℂ] HilbWitness) :=
    fun ε => signedProd Aop (List.finRange n) ε
  have hU_avg : ∀ k : Fin n,
      ∑ ε : Fin n → Bool, (signVal (ε k) : ℂ) • U ε = ((2 : ℂ) ^ n) • Aop k := by
    intro k
    have h := (sum_signedProd Aop (List.finRange n) (List.nodup_finRange n)).2 k
    simpa [U, List.mem_finRange] using h
  let S_total : ℂ :=
    ∑ ε : Fin n → Bool, (∑ k : Fin n, ((signVal (ε k) : ℂ) * ζ k) • Λ k) (U ε)
  have hS_upper : ‖S_total‖ ≤ (2 : ℝ) ^ n * (4 * C) := by
    dsimp only [S_total]
    calc
      ‖∑ ε : Fin n → Bool, (∑ k : Fin n, ((signVal (ε k) : ℂ) * ζ k) • Λ k) (U ε)‖
          ≤ ∑ ε : Fin n → Bool, ‖(∑ k : Fin n, ((signVal (ε k) : ℂ) * ζ k) • Λ k) (U ε)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _ε : Fin n → Bool, 4 * C := by
        apply Finset.sum_le_sum
        intro ε _
        have hζ'_norm : ∀ k : Fin n, ‖(signVal (ε k) : ℂ) * ζ k‖ ≤ 1 := by
          intro k; rw [norm_mul, norm_signVal_cast, hζ_norm k, mul_one]
        have h1 := hΛ_comb_bound (fun k => (signVal (ε k) : ℂ) * ζ k) hζ'_norm (U ε)
        have h2 : ‖U ε‖ ≤ 2 := norm_signedProd_le_two hn_pos T hT_sa hT_norm ε
        calc
          ‖(∑ k : Fin n, ((signVal (ε k) : ℂ) * ζ k) • Λ k) (U ε)‖
              ≤ (2 * C) * ‖U ε‖ := h1
          _ ≤ (2 * C) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 4 * C := by ring
      _ = (2 : ℝ) ^ n * (4 * C) := by
        simp [Finset.card_univ]
  have hS_eq : S_total =
      ((2 : ℂ) ^ n) * (((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.I) *
        (∑ k : Fin n, (‖Λ k (T k)‖ : ℂ)) := by
    dsimp only [S_total]
    have h1 : ∀ ε : Fin n → Bool,
        (∑ k : Fin n, ((signVal (ε k) : ℂ) * ζ k) • Λ k) (U ε) =
        ∑ k : Fin n, ζ k * Λ k ((signVal (ε k) : ℂ) • U ε) := by
      intro ε
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, map_smul]
      congr 1; ext k; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ k : Fin n,
        ∑ ε : Fin n → Bool, ζ k * Λ k ((signVal (ε k) : ℂ) • U ε) =
        ((2 : ℂ) ^ n) * (((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.I) * (‖Λ k (T k)‖ : ℂ) := by
      intro k
      rw [← Finset.mul_sum, ← map_sum, hU_avg k]
      dsimp only [Aop]
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc
        ζ k * ((2 : ℂ) ^ n * ((((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.I) * Λ k (T k)))
            = ((2 : ℂ) ^ n) * (((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.I) * (ζ k * Λ k (T k)) := by ring
        _ = ((2 : ℂ) ^ n) * (((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.I) * (‖Λ k (T k)‖ : ℂ) := by
            rw [hζ_mul k]
    simp_rw [h2, ← Finset.mul_sum]
  have hS_lower : (2 : ℝ) ^ n * (√(n : ℝ) * (δ / 2)) ≤ ‖S_total‖ := by
    rw [hS_eq, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / √(n : ℝ)),
      Complex.norm_I, mul_one]
    have hsum_cast : (∑ k : Fin n, (‖Λ k (T k)‖ : ℂ)) = ((∑ k : Fin n, ‖Λ k (T k)‖ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum_cast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)]
    have hsum_lb : (n : ℝ) * (δ / 2) ≤ ∑ k : Fin n, ‖Λ k (T k)‖ := by
      calc
        (n : ℝ) * (δ / 2) = ∑ _k : Fin n, (δ / 2) := by simp
        _ ≤ ∑ k : Fin n, ‖Λ k (T k)‖ := Finset.sum_le_sum fun k _ => hT_lb k
    have hmul : (2 : ℝ) ^ n * (1 / √(n : ℝ)) * ((n : ℝ) * (δ / 2)) ≤
        (2 : ℝ) ^ n * (1 / √(n : ℝ)) * ∑ k : Fin n, ‖Λ k (T k)‖ :=
      mul_le_mul_of_nonneg_left hsum_lb (by positivity)
    have hsimp : (2 : ℝ) ^ n * (1 / √(n : ℝ)) * ((n : ℝ) * (δ / 2)) =
        (2 : ℝ) ^ n * (√(n : ℝ) * (δ / 2)) := by
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hne : √(n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      calc
        (2 : ℝ) ^ n * (1 / √(n : ℝ)) * ((n : ℝ) * (δ / 2))
            = (2 : ℝ) ^ n * (1 / √(n : ℝ)) * (√(n : ℝ) * √(n : ℝ) * (δ / 2)) := by rw [hsq]
        _ = (2 : ℝ) ^ n * (√(n : ℝ) * (δ / 2)) := by field_simp [hne]
    rwa [hsimp] at hmul
  have hcomb : (2 : ℝ) ^ n * (√(n : ℝ) * (δ / 2)) ≤ (2 : ℝ) ^ n * (4 * C) :=
    le_trans hS_lower hS_upper
  have hcancel : √(n : ℝ) * (δ / 2) ≤ 4 * C :=
    le_of_mul_le_mul_left hcomb (by positivity)
  have hle_bound : √(n : ℝ) ≤ 128 * C ^ 2 := by
    dsimp only [δ] at hcancel
    have hmul : √(n : ℝ) ≤ (4 * C) * (32 * C) := by
      have hpos : (0 : ℝ) < 32 * C := by positivity
      have : √(n : ℝ) / (32 * C) ≤ 4 * C := by
        convert hcancel using 1
        ring
      rwa [div_le_iff₀ hpos] at this
    linarith
  exact not_lt_of_ge hle_bound hsqrt_n_gt
