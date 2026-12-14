import OMAStatements.S_mo_283383
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

open OMA.S_mo_283383

theorem OMA.solution : type_of% @OMA.S_mo_283383.main := by
  classical
  intro H _ _ _ R M hR hM
  have hpos (z : ℂ) (hz : 1 / M ≤ ‖z‖) : 0 < ‖z‖ :=
    (one_div_pos.mpr hM).trans_le hz
  constructor
  · intro μ hμ
    have hne : μ ≠ 0 := norm_pos_iff.mp (hpos μ hμ)
    let S := Module.End.eigenspace (R : Module.End ℂ H) μ
    have hclosed : IsClosed (S : Set H) := by
      have hset : (S : Set H) = {x | R x = μ • x} := by
        ext x
        exact Module.End.mem_eigenspace_iff
      rw [hset]
      exact isClosed_eq R.continuous (continuous_id.const_smul μ)
    have hpres (x : H) (hx : x ∈ S) : R x ∈ S := by
      rw [show R x = μ • x from Module.End.mem_eigenspace_iff.mp hx]
      exact S.smul_mem μ hx
    have hcompact := hR.restrict (f := R.toLinearMap) hpres hclosed
    apply FiniteDimensional.of_isCompactOperator_id
    have hid : μ⁻¹ • (⇑(R.toLinearMap.restrict hpres) : S → S) = id := by
      funext x
      apply Subtype.ext
      change μ⁻¹ • R (x : H) = (x : H)
      rw [show R (x : H) = μ • (x : H) from Module.End.mem_eigenspace_iff.mp x.property,
        smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [← hid]
    exact hcompact.smul μ⁻¹
  · intro ι e μ he hR_e hμ
    obtain ⟨K, hK, hsub⟩ := hR.image_closedBall_subset_compact (f := R.toLinearMap) M
    have heK (i : ι) : e i ∈ K := by
      refine hsub ⟨(μ i)⁻¹ • e i, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, he.norm_eq_one, mul_one, norm_inv]
        exact (inv_le_comm₀ hM (hpos (μ i) (hμ i))).mp (by simpa only [one_div] using hμ i)
      · change R ((μ i)⁻¹ • e i) = e i
        rw [map_smul, hR_e, smul_smul, inv_mul_cancel₀ (norm_pos_iff.mp (hpos (μ i) (hμ i))),
          one_smul]
    obtain ⟨t, ht, hcover⟩ :=
      Metric.totallyBounded_iff.mp hK.totallyBounded (1 / 2) (by norm_num)
    have hcenter (i : ι) : ∃ c : t, dist (e i) c < 1 / 2 := by
      have h := hcover (heK i)
      simp only [Set.mem_iUnion, Metric.mem_ball] at h
      obtain ⟨c, hc, hd⟩ := h
      exact ⟨⟨c, hc⟩, hd⟩
    choose c hc using hcenter
    letI : Finite t := ht
    refine Finite.of_injective c ?_
    intro i j hij
    by_contra hne
    have hlt : dist (e i) (e j) < 1 := by
      have hj := hc j
      rw [← hij] at hj
      have htri := dist_triangle (e i) (c i : H) (e j)
      rw [dist_comm (c i : H) (e j)] at htri
      linarith [hc i]
    have hsq : dist (e i) (e j) ^ 2 = 2 := by
      rw [dist_eq_norm, @norm_sub_sq ℂ, he.norm_eq_one, he.norm_eq_one, he.inner_eq_zero hne]
      norm_num
    have hsmall := (sq_lt_sq₀ dist_nonneg (zero_le_one' ℝ)).2 hlt
    rw [hsq] at hsmall
    norm_num at hsmall
