import OMAStatements.S_mo_307722

open OMA.S_mo_307722
open ContinuousLinearMap Filter Set TopologicalSpace
open scoped ENNReal Topology unitInterval

namespace OMA.P_mo_307722

noncomputable section

abbrev H := lp (fun _ : ℕ => ℝ) 2

def basis : HilbertBasis ℕ ℝ H :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)

lemma infinite_dim : ¬ FiniteDimensional ℝ H := by
  intro h
  let := h
  exact (not_lt_of_ge (Cardinal.aleph0_le_mk ℕ)) basis.orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional

lemma separable : SeparableSpace H := by
  have h := (Set.countable_range basis).isSeparable.span (R := ℝ)
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr basis.dense_span
  exact hd.isSeparable_iff.mp h

def scale (n : ℕ) : ℝ := n.factorial

lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  exact_mod_cast Nat.factorial_pos n

lemma scale_le {m n : ℕ} (h : m ≤ n) : scale m ≤ scale n := by
  unfold scale
  exact_mod_cast Nat.factorial_le h

lemma inv_scale_nonneg (n : ℕ) : 0 ≤ (scale n)⁻¹ :=
  inv_nonneg.mpr (scale_pos n).le

lemma scale_succ (n : ℕ) : scale (n + 1) = (n + 1 : ℝ) * scale n := by
  simp [scale, Nat.factorial_succ]

lemma coordinate_mul_bound (a c u : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) :
    ‖a * u‖ ≤ ‖c * u‖ := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (ha.trans hac)]
  exact mul_le_mul_of_nonneg_right hac (norm_nonneg _)

def diagonalLinear : H →ₗ[ℝ] H where
  toFun x := ⟨fun n => (scale n)⁻¹ * x n,
    (lp.memℓp x).mono' fun n => by
      simpa using coordinate_mul_bound (scale n)⁻¹ 1 (x n) (inv_scale_nonneg n)
        ((inv_le_one_of_one_le₀ (by simpa [scale] using scale_le (Nat.zero_le n))))⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change _ * (x i + y i) = _ * x i + _ * y i
    ring
  map_smul' c x := by
    apply lp.ext
    funext i
    change _ * (c * x i) = c * (_ * x i)
    ring

/-- Divide the n-th coordinate by n factorial. -/
def diagonal : H →L[ℝ] H :=
  diagonalLinear.mkContinuous 1 fun x => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    change ‖(scale n)⁻¹ * x n‖ ≤ ‖x n‖
    simpa using coordinate_mul_bound (scale n)⁻¹ 1 (x n) (inv_scale_nonneg n)
      (inv_le_one_of_one_le₀ (by simpa [scale] using scale_le (Nat.zero_le n)))

lemma diagonal_apply (x : H) (i : ℕ) : diagonal x i = (scale i)⁻¹ * x i := rfl

lemma diagonal_injective : Function.Injective diagonal := by
  intro x y h
  apply lp.ext
  funext i
  have hi := congrArg (fun z : H => z i) h
  simp only [diagonal_apply] at hi
  exact mul_left_cancel₀ (inv_ne_zero (scale_pos i).ne') hi

lemma diagonal_dense : DenseRange diagonal := by
  have hspan : (Submodule.span ℝ (range basis) : Set H) ⊆ range diagonal := by
    change (Submodule.span ℝ (range basis) : Set H) ⊆ (diagonal.toLinearMap.range : Set H)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨lp.single 2 i (scale i), ?_⟩
    rw [← basis.repr_symm_single]
    apply lp.ext
    funext k
    change diagonal (lp.single 2 i (scale i)) k = lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) k
    rw [diagonal_apply]
    by_cases h : k = i
    · subst k
      simp [(scale_pos i).ne']
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero]
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr basis.dense_span).mono hspan

def project (n : ℕ) : H →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n => lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i.val

def embed (n : ℕ) : (Fin n → ℝ) →L[ℝ] H :=
  ∑ i : Fin n, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 i.val).comp
    (ContinuousLinearMap.proj i)

lemma project_apply (n : ℕ) (x : H) (i : Fin n) : project n x i = x i.val := rfl

lemma embed_apply (n : ℕ) (x : Fin n → ℝ) (k : ℕ) :
    embed n x k = if hk : k < n then x ⟨k, hk⟩ else 0 := by
  simp only [embed, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    lp.singleContinuousLinearMap_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · exact lp.single_apply_self _ _ _
    · intro j _ hj
      exact lp.single_apply_ne _ _ _ (fun h => hj (Fin.ext h.symm))
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    exact lp.single_apply_ne _ _ _ (fun h => hk (h.symm ▸ j.isLt))

lemma project_embed (n : ℕ) (x : Fin n → ℝ) : project n (embed n x) = x := by
  funext i
  simp [project_apply, embed_apply, i.isLt]

lemma tail_bound (n : ℕ) (x : H) (h : ∀ i < n, diagonal x i = 0) :
    ‖diagonal x‖ ≤ (scale n)⁻¹ * ‖x‖ := by
  rw [← Real.norm_of_nonneg (inv_scale_nonneg n), ← norm_smul]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro k
  by_cases hk : k < n
  · rw [h k hk, norm_zero]
    exact norm_nonneg _
  · rw [diagonal_apply]
    exact coordinate_mul_bound (scale k)⁻¹ (scale n)⁻¹ (x k) (inv_scale_nonneg k)
      (inv_anti₀ (scale_pos n) (scale_le (Nat.le_of_not_gt hk)))

def diagonalCut (n : ℕ) : H →L[ℝ] H :=
  (embed n).comp ((project n).comp diagonal)

lemma diagonalCut_compact (n : ℕ) : IsCompactOperator (diagonalCut n) := by
  exact (isCompactOperator_of_locallyCompactSpace_rng (embed n)).comp_clm
    ((project n).comp diagonal)

lemma diagonalCut_error (n : ℕ) : ‖diagonalCut n - diagonal‖ ≤ (scale n)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_scale_nonneg n)
  intro x
  rw [← Real.norm_of_nonneg (inv_scale_nonneg n), ← norm_smul]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro k
  change ‖embed n (project n (diagonal x)) k - diagonal x k‖ ≤ _
  rw [embed_apply]
  by_cases hk : k < n
  · rw [dif_pos hk, project_apply, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [dif_neg hk, zero_sub, norm_neg, diagonal_apply]
    exact coordinate_mul_bound (scale k)⁻¹ (scale n)⁻¹ (x k) (inv_scale_nonneg k)
      (inv_anti₀ (scale_pos n) (scale_le (Nat.le_of_not_gt hk)))

lemma diagonal_compact : IsCompactOperator diagonal := by
  apply isCompactOperator_of_tendsto (F := diagonalCut) (l := atTop)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine (diagonalCut_error n).trans (inv_anti₀ (by exact_mod_cast hn) ?_)
    unfold scale
    exact_mod_cast Nat.self_le_factorial n
  · exact Eventually.of_forall diagonalCut_compact

def compress (n : ℕ) (A : H →L[ℝ] H) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (project n).comp (A.comp (embed n))

/-- The ratio of successive diagonal entries bounds leakage from the finite block. -/
lemma compress_det_ne_zero (m : ℕ) (g : RelativeGroup diagonal)
    (hsmall : ‖g.val.2‖ < (m : ℝ) + 1) : (compress (m + 1) g.val.1).det ≠ 0 := by
  intro hz
  have hn := (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
  apply hn
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let y : H := embed (m + 1) (fun i => scale i.val * x i)
  let z : H := embed (m + 1) x
  have hy : diagonal y = z := by
    apply lp.ext
    funext k
    simp only [y, z, diagonal_apply, embed_apply]
    split_ifs with hk
    · rw [← mul_assoc, inv_mul_cancel₀ (scale_pos k).ne', one_mul]
    · simp
  have hny : ‖y‖ ≤ scale m * ‖z‖ := by
    rw [← Real.norm_of_nonneg (scale_pos m).le, ← norm_smul]
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro k
    change ‖y k‖ ≤ ‖scale m * z k‖
    simp only [y, z, embed_apply]
    split_ifs with hk
    · exact coordinate_mul_bound _ _ _ (scale_pos k).le (scale_le (by omega))
    · simp
  have hcomm : g.val.1 z = diagonal (g.val.2 y) := by
    rw [← hy]
    exact congrArg (fun f : H →L[ℝ] H => f y) g.property.2.2.2
  have htail : ∀ k < m + 1, diagonal (g.val.2 y) k = 0 := by
    intro k hk
    rw [← hcomm]
    exact congrFun hx ⟨k, hk⟩
  have hnorm : ‖g.val.1 z‖ = ‖z‖ := by
    simpa [dist_eq_norm] using g.property.1.dist_eq z 0
  have hh : ‖z‖ ≤ (scale (m + 1))⁻¹ * (‖g.val.2‖ * (scale m * ‖z‖)) := calc
    ‖z‖ = ‖diagonal (g.val.2 y)‖ := by rw [← hcomm, hnorm]
    _ ≤ (scale (m + 1))⁻¹ * ‖g.val.2 y‖ := tail_bound _ _ htail
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((g.val.2.le_opNorm y).trans ?_) (inv_scale_nonneg _)
      exact mul_le_mul_of_nonneg_left hny (norm_nonneg _)
  have hz0 : z = 0 := by
    by_contra hne
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
    have hh' : ‖z‖ * scale (m + 1) ≤ ‖g.val.2‖ * (scale m * ‖z‖) := by
      rw [inv_mul_eq_div] at hh
      exact (le_div_iff₀ (scale_pos _)).mp hh
    rw [scale_succ] at hh'
    have hlt := mul_lt_mul_of_pos_right hsmall (mul_pos (scale_pos m) hpos)
    nlinarith only [hh', hlt]
  simpa [z, project_embed] using congrArg (project (m + 1)) hz0

def positive : RelativeGroup diagonal :=
  ⟨(ContinuousLinearMap.id ℝ H, ContinuousLinearMap.id ℝ H),
    isometry_id, Function.surjective_id, Function.bijective_id, by simp⟩

def negative : RelativeGroup diagonal := by
  let D := -(ContinuousLinearMap.id ℝ H)
  have hI : Function.Involutive D := fun x => by simp [D]
  refine ⟨(D, D), isometry_neg, hI.surjective, hI.bijective, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change -diagonal x = diagonal (-x)
  rw [map_neg]

lemma relative_not_pathConnected : ¬ PathConnectedSpace (RelativeGroup diagonal) := by
  intro hp
  let p : Path negative positive := (hp.joined negative positive).somePath
  let B : I → ℝ := fun t => ‖(p t).val.2‖
  have hB : Continuous B :=
    (continuous_snd.comp (continuous_subtype_val.comp p.continuous)).norm
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hB.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt M
  -- An odd block has determinant of opposite signs at the endpoints.
  let n := 2 * k + 1
  let f : I → ℝ := fun t => (compress n (p t).val.1).det
  have hf : Continuous f :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.clm_comp
        ((continuous_fst.comp (continuous_subtype_val.comp p.continuous)).clm_comp
          continuous_const))
  have hne (t : I) : f t ≠ 0 := by
    apply compress_det_ne_zero (2 * k)
    have hb := hM (mem_image_of_mem B (mem_univ t))
    change B t ≤ M at hb
    change B t < ((2 * k : ℕ) : ℝ) + 1
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hf1 : f 1 = 1 := by
    dsimp only [f]
    rw [p.target]
    have he : compress n positive.val.1 = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
      ext x i
      exact congrFun (project_embed n x) i
    rw [he]
    exact LinearMap.det_id
  have hf0 : f 0 = -1 := by
    dsimp only [f]
    rw [p.source]
    have he : compress n negative.val.1 = -(ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
      ext x i
      change project n (-embed n x) i = -x i
      rw [map_neg, project_embed]
      rfl
    rw [he]
    change LinearMap.det (-(LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) = -1
    rw [← neg_one_smul ℝ (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)), LinearMap.det_smul,
      LinearMap.det_id, mul_one, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    simp [n, pow_succ, pow_mul]
  have hleft : (-1 : ℝ) ∈ range f := ⟨0, hf0⟩
  have hright : (1 : ℝ) ∈ range f := ⟨1, hf1⟩
  obtain ⟨t, ht⟩ := (isPreconnected_range hf).Icc_subset hleft hright
    (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  exact hne t ht

end
end OMA.P_mo_307722

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307722.main) := by
  intro h
  open OMA.P_mo_307722 in
  exact relative_not_pathConnected (@h H H _ _ _ _ _ _ separable infinite_dim diagonal
    diagonal_injective diagonal_dense diagonal_compact)
