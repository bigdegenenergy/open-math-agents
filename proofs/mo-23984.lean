import OMAStatements.S_mo_23984

open OMA.S_mo_23984
open scoped ENNReal BigOperators

namespace OMA.P_mo_23984

noncomputable section

variable {G : Type} [Group G]

private theorem two_pos : 0 < (2 : ℝ≥0∞).toReal := by
  norm_num

private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by
  norm_num

open Classical in
private theorem delta_apply (x y : G) : delta y x = if x = y then 1 else 0 := by
  classical
  simp [delta, lp.single_apply, Pi.single_apply]

open Classical in
private theorem single_eq_smul (x : G) (z : ℂ) :
    lp.single (E := fun _ : G => ℂ) 2 x z = z • delta x := by
  classical
  simpa [delta, smul_eq_mul] using
    (lp.single_smul (E := fun _ : G => ℂ) 2 x z (1 : ℂ))

private theorem left_apply (g x : G) (f : H G) :
    leftRegular g f x = f (g⁻¹ * x) := rfl

private def rightRegular (g : G) : Operator G :=
  reindex (Equiv.mulRight g)

private theorem right_apply (g x : G) (f : H G) :
    rightRegular g f x = f (x * g) := rfl

private theorem left_delta (g y : G) : leftRegular g (delta y) = delta (g * y) := by
  apply lp.ext
  funext x
  classical
  rw [left_apply, delta_apply, delta_apply]
  rw [inv_mul_eq_iff_eq_mul]

private theorem right_delta (g y : G) : rightRegular g (delta y) = delta (y * g⁻¹) := by
  apply lp.ext
  funext x
  classical
  rw [right_apply, delta_apply, delta_apply]
  rw [← eq_mul_inv_iff_mul_eq]

private theorem operator_ext {T U : Operator G}
    (h : ∀ y : G, T (delta y) = U (delta y)) : T = U := by
  classical
  apply lp.ext_continuousLinearMap two_ne_top
  intro i
  apply ContinuousLinearMap.ext
  intro z
  change T (lp.single 2 i z) = U (lp.single 2 i z)
  rw [single_eq_smul i z, map_smul, map_smul, h]

private theorem right_in_left_commutant (g : G) :
    rightRegular g ∈ Set.centralizer (Set.range (leftRegular (G := G))) := by
  rintro _ ⟨h, rfl⟩
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  simp only [mul_apply_eq_comp, left_apply, right_apply, mul_assoc]

private theorem right_kernel {T : Operator G} (hT : T ∈ groupVN G) (x y : G) :
    T (delta y) x = T (delta 1) (x * y⁻¹) := by
  have h := congrArg (fun A : Operator G => A (delta 1) x)
    (hT (rightRegular y⁻¹) (right_in_left_commutant y⁻¹))
  simpa only [mul_apply_eq_comp, right_apply, right_delta, inv_inv, one_mul]
    using h.symm

private theorem left_kernel {S : Operator G}
    (hS : S ∈ Set.centralizer (Set.range (leftRegular (G := G)))) (x y : G) :
    S (delta y) x = S (delta 1) (y⁻¹ * x) := by
  have h := congrArg (fun A : Operator G => A (delta 1) x)
    (hS (leftRegular y) ⟨y, rfl⟩)
  simpa only [mul_apply_eq_comp, left_apply, left_delta, mul_one] using h.symm

private theorem matrix_action (T : Operator G) (f : H G) (x : G) :
    T f x = ∑' y : G, f y * T (delta y) x := by
  classical
  let L : H G →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : G => ℂ) 2 x).comp T
  have hs := L.hasSum (lp.hasSum_single two_ne_top f)
  have ht (y : G) : L (lp.single 2 y (f y)) = f y * T (delta y) x := by
    rw [single_eq_smul y (f y), map_smul]
    rfl
  change L f = _
  simpa only [ht] using hs.tsum_eq.symm

private theorem vn_of_kernel {T : Operator G} {a : G → ℂ}
    (hT : ∀ x y : G, T (delta y) x = a (x * y⁻¹)) : T ∈ groupVN G := by
  intro S hS
  apply operator_ext
  intro y
  apply lp.ext
  funext x
  change S (T (delta y)) x = T (S (delta y)) x
  rw [matrix_action S (T (delta y)), matrix_action T (S (delta y))]
  let e : Equiv.Perm G := (Equiv.inv G).trans ((Equiv.mulLeft x).trans (Equiv.mulRight y))
  calc
    (∑' z : G, T (delta y) z * S (delta z) x) =
        ∑' z : G, a (z * y⁻¹) * S (delta 1) (z⁻¹ * x) := by
      apply tsum_congr
      intro z
      rw [hT z y, left_kernel hS x z]
    _ =
        ∑' z : G, a (e z * y⁻¹) * S (delta 1) ((e z)⁻¹ * x) :=
      (e.tsum_eq _).symm
    _ = ∑' z : G, S (delta 1) (y⁻¹ * z) * a (x * z⁻¹) := by
      apply tsum_congr
      intro z
      have he : e z = x * z⁻¹ * y := rfl
      have h₁ : e z * y⁻¹ = x * z⁻¹ := by rw [he]; group
      have h₂ : (e z)⁻¹ * x = y⁻¹ * z := by rw [he]; group
      rw [h₁, h₂, mul_comm]
    _ = ∑' z : G, S (delta y) z * T (delta z) x := by
      apply tsum_congr
      intro z
      rw [left_kernel hS z y, hT x z]

private def finiteVec (s : Finset G) (c : G → ℂ) : H G :=
  ∑ y ∈ s, c y • delta y

open Classical in
private theorem finiteVec_apply (s : Finset G) (c : G → ℂ) (x : G) :
    finiteVec s c x = if x ∈ s then c x else 0 := by
  classical
  simp only [finiteVec, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, delta_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private theorem norm_sq_eq (f : H G) : ‖f‖ ^ 2 = ∑' x : G, ‖f x‖ ^ 2 := by
  simpa [Real.rpow_natCast] using lp.norm_rpow_eq_tsum two_pos f

private theorem finiteVec_norm_sq (s : Finset G) (c : G → ℂ) :
    ‖finiteVec s c‖ ^ 2 = ∑ x ∈ s, ‖c x‖ ^ 2 := by
  classical
  rw [norm_sq_eq, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun x hx => by simp [finiteVec_apply, hx]
  · intro x hx
    simp [finiteVec_apply, hx]

private theorem finite_sum_sq_le (f : H G) (s : Finset G) :
    (∑ x ∈ s, ‖f x‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  have h := (memℓp_gen_iff' two_pos).mp (lp.memℓp f) s
  simpa [Real.rpow_natCast, norm_sq_eq f] using h

private theorem finiteBound_of_operator {a : G → ℂ} {C : ℝ} (hC : 0 ≤ C)
    {T : Operator G} (hN : ‖T‖ ≤ C)
    (hT : ∀ x y : G, T (delta y) x = a (x * y⁻¹)) : finiteBound a C := by
  intro R S c
  have hc (x : G) : T (finiteVec S c) x = ∑ y ∈ S, c y * a (x * y⁻¹) := by
    simp only [finiteVec, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hT]
  have h := (T.le_opNorm (finiteVec S c)).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg (T (finiteVec S c))) (mul_nonneg hC (norm_nonneg _))).2 h
  rw [mul_pow, finiteVec_norm_sq] at hs
  simpa only [hc] using (finite_sum_sq_le (T (finiteVec S c)) R).trans hs

private def embed : (G →₀ ℂ) →ₗ[ℂ] H G :=
  Finsupp.linearCombination ℂ delta

private theorem embed_eq (f : G →₀ ℂ) : embed f = finiteVec f.support f := rfl

private theorem embed_dense : DenseRange (embed (G := G)) := by
  change ∀ f : H G, f ∈ closure (Set.range (embed (G := G)))
  intro f
  classical
  have hr : Set.range (embed (G := G)) = (LinearMap.range (embed (G := G)) : Set (H G)) := rfl
  rw [hr]
  apply mem_closure_of_tendsto (lp.hasSum_single two_ne_top f)
  apply Filter.Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro i _
  refine ⟨Finsupp.single i (f i), ?_⟩
  rw [embed, Finsupp.linearCombination_single, single_eq_smul i (f i)]

private def rawMatrix (a : G → ℂ) : (G →₀ ℂ) →ₗ[ℂ] (G → ℂ) :=
  Finsupp.linearCombination ℂ (fun y x : G => a (x * y⁻¹))

private theorem rawMatrix_apply (a : G → ℂ) (f : G →₀ ℂ) (x : G) :
    rawMatrix a f x = ∑ y ∈ f.support, f y * a (x * y⁻¹) := by
  simp [rawMatrix, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

private def finiteOp {a : G → ℂ} {C : ℝ} (h : finiteBound a C) :
    (G →₀ ℂ) →ₗ[ℂ] H G where
  toFun f := ⟨rawMatrix a f, memℓp_gen' (C := C ^ 2 * ∑ y ∈ f.support, ‖f y‖ ^ 2)
    (fun R => by
      simpa [Real.rpow_natCast, rawMatrix_apply] using h R f.support f)⟩
  map_add' f g := lp.ext (map_add (rawMatrix a) f g)
  map_smul' z f := lp.ext (map_smul (rawMatrix a) z f)

private theorem finiteOp_le {a : G → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : finiteBound a C)
    (f : G →₀ ℂ) : ‖finiteOp h f‖ ≤ C * ‖embed f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
  rw [norm_sq_eq, mul_pow, embed_eq, finiteVec_norm_sq]
  have hs := (memℓp_gen_iff two_pos).mp (lp.memℓp (finiteOp h f))
  have hsum : Summable (fun x : G => ‖finiteOp h f x‖ ^ 2) := by
    simpa [Real.rpow_natCast] using hs
  apply hsum.tsum_le_of_sum_le
  intro R
  change (∑ x ∈ R, ‖rawMatrix a f x‖ ^ 2) ≤ _
  simp only [rawMatrix_apply]
  exact h R f.support f

private theorem operator_of_finiteBound {a : G → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : finiteBound a C) :
    ∃ T : Operator G, ‖T‖ ≤ C ∧ ∀ x y : G, T (delta y) x = a (x * y⁻¹) := by
  let T := (finiteOp h).extendOfNorm embed
  refine ⟨T, LinearMap.opNorm_extendOfNorm_le embed_dense hC (finiteOp_le hC h), ?_⟩
  intro x y
  let f := Finsupp.single y (1 : ℂ)
  have he : embed f = delta y := by
    simp [embed, f, Finsupp.linearCombination_single]
  rw [← he, LinearMap.extendOfNorm_eq embed_dense ⟨C, finiteOp_le hC h⟩]
  change rawMatrix a f x = _
  simp [f, rawMatrix, Finsupp.linearCombination_single]

end

end OMA.P_mo_23984

theorem OMA.solution : type_of% @OMA.S_mo_23984.main := by
  open OMA.P_mo_23984 in
  intro G _
  refine ⟨fun T => ⟨fun h => right_kernel h, fun h => vn_of_kernel h⟩, ?_⟩
  intro a C hC
  constructor
  · intro h
    obtain ⟨T, hN, hT⟩ := operator_of_finiteBound hC h
    refine ⟨T, ⟨vn_of_kernel hT, hN, hT⟩, ?_⟩
    rintro U ⟨_, _, hU⟩
    exact operator_ext fun y => lp.ext (funext fun x => (hU x y).trans (hT x y).symm)
  · rintro ⟨T, ⟨_, hN, hT⟩, _⟩
    exact finiteBound_of_operator hC hN hT
