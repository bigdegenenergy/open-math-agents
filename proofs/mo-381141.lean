import OMAStatements.S_mo_381141

open OMA.S_mo_381141
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace OMA.P_mo_381141

universe u v w

theorem compat : CompatibleExpectation.{u,v,w} := by
  classical
  intro V _ _ _ _ _ _ I B _ _ _ j hj ν _ hi
  let z : ∀ i, B i := fun i => ∫ x, j i x ∂ν
  have hc : IsClosed (range fun (x : V) i => j i x) :=
    hj.isUniformInducing.isComplete_range.isClosed
  have hz : z ∈ closure (range fun (x : V) i => j i x) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    rw [nhds_pi, Filter.mem_pi, exists_finite_iff_finset] at hU
    obtain ⟨s, t, ht, hsub⟩ := hU
    let k : V →ₗ[ℝ] (∀ i : s, B i) :=
      { toFun := fun x i => j i x
        map_add' := fun x y => funext fun i => (j i).map_add x y
        map_smul' := fun r x => funext fun i => (j i).map_smul r x }
    have hk : Integrable k ν := Integrable.of_eval fun i => hi i
    have hmem : (∫ x, k x ∂ν) ∈ closure (range k) :=
      (k.range.convex.closure).integral_mem isClosed_closure
        (ae_of_all _ fun x => subset_closure (mem_range_self x)) hk
    have heq : (∫ x, k x ∂ν) = fun i : s => z i := by
      funext i
      exact eval_integral (fun i : s => hi i) i
    rw [heq] at hmem
    have hN : {y : ∀ i : s, B i | ∀ (i : s), y i ∈ t i} ∈ 𝓝 (fun i : s => z i) := by
      rw [nhds_pi]
      apply Filter.mem_pi.mpr
      refine ⟨univ, finite_univ, fun i => t i, fun i => ht i, ?_⟩
      intro y hy i
      exact hy i (mem_univ i)
    obtain ⟨_, hy, x, rfl⟩ := mem_closure_iff_nhds.mp hmem _ hN
    refine ⟨fun i => j i x, hsub ?_, mem_range_self x⟩
    intro i his
    exact hy ⟨i, his⟩
  rw [hc.closure_eq] at hz
  obtain ⟨b, hb⟩ := hz
  exact ⟨b, fun i => congrFun hb i, fun a ha => hj.injective (funext fun i => (ha i).trans (congrFun hb i).symm)⟩

noncomputable def weight (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n+1)

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weight_le (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem weight_sum : HasSum weight 1 := by
  convert (hasSum_geometric_two' 1) using 1
  funext n
  unfold weight
  rw [pow_succ, inv_pow]
  ring

theorem summable_norm (x : SequenceSpace) : Summable (fun n => ‖x n‖) := by
  simpa using (memℓp_gen_iff (p := 1) (by simp)).mp (lp.memℓp x)

theorem norm_sum (x : SequenceSpace) : ‖x‖ = ∑' n, ‖x n‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) x

noncomputable def diagLin : SequenceSpace →ₗ[ℝ] SequenceSpace where
  toFun x := ⟨fun n => weight n * x n, by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one]
    apply (summable_norm x).of_nonneg_of_le (fun _ => norm_nonneg _) 
    intro n
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (weight_pos n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le n)⟩
  map_add' x y := by ext n; change weight n * (x n + y n) = _; change _ = weight n * x n + weight n * y n; ring
  map_smul' r x := by ext n; change weight n * (r * x n) = r * (weight n * x n); ring

noncomputable def diag : SequenceSpace →L[ℝ] SequenceSpace :=
  diagLin.mkContinuous 1 (fun x => by
    rw [one_mul, norm_sum, norm_sum x]
    apply (summable_norm (diagLin x)).tsum_le_tsum _ (summable_norm x)
    intro n
    change ‖weight n * x n‖ ≤ ‖x n‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (weight_pos n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le n))

theorem diag_apply (x : SequenceSpace) (n : ℕ) : diag x n = weight n * x n := rfl

noncomputable def atom (n : ℕ) : SequenceSpace := lp.single 1 n (weight n)⁻¹

theorem diag_single (n : ℕ) (a : ℝ) :
    diag (lp.single 1 n (a / weight n)) = lp.single 1 n a := by
  ext i
  rw [diag_apply]
  by_cases h : i = n
  · subst i
    simp [lp.single_apply_self, div_eq_mul_inv, mul_left_comm, (weight_pos n).ne']
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero]

theorem diag_atom (n : ℕ) : diag (atom n) = lp.single 1 n 1 := by
  simpa [atom, one_div] using diag_single n 1

noncomputable def prob : Measure SequenceSpace :=
  Measure.sum fun n => ENNReal.ofReal (weight n) • Measure.dirac (atom n)

theorem prob_isProb : IsProbabilityMeasure prob := by
  constructor
  simp only [prob, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (weight_pos n).le) weight_sum.summable, weight_sum.tsum_eq, ENNReal.ofReal_one]

theorem diag_integrable : Integrable diag prob := by
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  simpa [ENNReal.toReal_ofReal (weight_pos _).le, diag_atom, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)] using weight_sum.summable

theorem atom_apply (n i : ℕ) : atom n i = if n = i then (weight n)⁻¹ else 0 := by
  by_cases hn : n = i
  · subst n
    rw [if_pos rfl, atom, lp.single_apply_self]
  · rw [if_neg hn, atom, lp.single_apply_ne _ _ _ (Ne.symm hn)]

theorem coord_weight (i n : ℕ) : (ENNReal.ofReal (weight n)).toReal * ‖atom n i‖ =
    if n = i then 1 else 0 := by
  rw [ENNReal.toReal_ofReal (weight_pos n).le, atom_apply]
  split_ifs
  · rw [norm_inv, Real.norm_eq_abs, abs_of_pos (weight_pos n), mul_inv_cancel₀ (weight_pos n).ne']
  · simp

theorem coord_summable (i : ℕ) : Summable (fun n => (ENNReal.ofReal (weight n)).toReal * ‖atom n i‖) := by
  apply summable_of_ne_finset_zero (s := {i})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  rw [coord_weight, if_neg hn]

theorem coord_int (i : ℕ) : Integrable (fun x : SequenceSpace => x i) prob :=
  integrable_sum_dirac (x := atom) (c := fun n => ENNReal.ofReal (weight n))
    (f := fun x : SequenceSpace => x i) (fun _ => ENNReal.ofReal_ne_top) (coord_summable i)

theorem coord_sum (i : ℕ) : (∫ x : SequenceSpace, x i ∂prob) = 1 := by
  have h := integral_sum_dirac_eq_tsum
    (x := atom) (c := fun n => ENNReal.ofReal (weight n))
    (f := fun x : SequenceSpace => x i) (fun _ => ENNReal.ofReal_ne_top) (coord_summable i)
  change (∫ x : SequenceSpace, x i ∂prob) = _ at h
  rw [h, tsum_eq_single i]
  · rw [atom_apply, if_pos rfl, ENNReal.toReal_ofReal (weight_pos i).le, smul_eq_mul, mul_inv_cancel₀ (weight_pos i).ne']
  · intro n hn
    rw [atom_apply, if_neg hn, smul_zero]

theorem no_ones (x : SequenceSpace) (h : ∀ n, x n = 1) : False := by
  have hs := summable_norm x
  simp_rw [h, norm_one] at hs
  have hh : (1 : ℝ) = 0 := by simpa only [summable_const_iff] using hs
  exact one_ne_zero hh

theorem obstruction : SingleNormObstruction := by
  letI := prob_isProb
  have hd : Function.Injective diag := by
    intro x y h
    ext n
    exact mul_left_cancel₀ (weight_pos n).ne' (by simpa only [diag_apply] using congrArg (fun z : SequenceSpace => z n) h)
  have hr : DenseRange diag := by
    intro x
    apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (p := 1) (by norm_num) x)
    apply Eventually.of_forall
    intro s
    apply subset_closure
    refine ⟨∑ n ∈ s, lp.single 1 n (x n / weight n), ?_⟩
    simp only [map_sum, diag_single]
  have hE : ¬ ∃ b : SequenceSpace, ∀ e : SequenceSpace →L[ℝ] ℝ,
        Integrable e prob → e b = ∫ x, e x ∂prob := by
    rintro ⟨b, hb⟩
    apply no_ones b
    intro i
    exact (hb (lp.evalCLM ℝ _ 1 i) (coord_int i)).trans (coord_sum i)
  refine ⟨diag, prob, hd, hr, prob_isProb, diag_integrable, ?_, ?_, hE⟩
  · intro h
    apply hE
    exact ⟨∫ x : SequenceSpace, x ∂prob, fun e _ => (e.integral_comp_comm h).symm⟩
  · rintro ⟨b, hb⟩
    apply no_ones b
    intro i
    have h := congrArg (fun x : SequenceSpace => x i) hb
    change weight i * b i = (lp.evalCLM ℝ _ 1 i) (∫ x, diag x ∂prob) at h
    rw [← ContinuousLinearMap.integral_comp_comm _ diag_integrable] at h
    change weight i * b i = ∫ x, weight i * x i ∂prob at h
    rw [integral_const_mul, (coord_sum i), mul_one] at h
    exact mul_left_cancel₀ (weight_pos i).ne' (h.trans (mul_one _).symm)

end OMA.P_mo_381141

theorem OMA.solution : type_of% @OMA.S_mo_381141.main := by
  exact ⟨OMA.P_mo_381141.compat, OMA.P_mo_381141.obstruction⟩
