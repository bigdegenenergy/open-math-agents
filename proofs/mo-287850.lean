import OMAStatements.S_mo_287850

open OMA.S_mo_287850

namespace OMA.P_mo_287850

open Filter Topology

lemma defect_apply {R : Type*} [NormedCommRing R] (a : R) (x : ℕ → R) (n : ℕ) :
    defect a x n = if n = 0 then a * x 0 else x n := by
  simp only [defect, rankOne, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp; ring
  · simp [Pi.single_apply, h]

lemma defect_inj {R : Type*} [NormedCommRing R] (a : R)
    (ha : ∀ x y : R, a * x = a * y → x = y) : Function.Injective (defect a) := by
  intro x y hxy
  funext n
  have := congrFun hxy n
  rw [defect_apply, defect_apply] at this
  by_cases h : n = 0
  · subst h; simp only [if_true] at this; exact ha _ _ this
  · simpa [h] using this

lemma defect_single {R : Type*} [NormedCommRing R] (a f : R) :
    defect a (Pi.single 0 f) = Pi.single 0 (a * f) := by
  funext n
  rw [defect_apply]
  by_cases h : n = 0
  · subst h; simp
  · simp [h, Pi.single_apply]

lemma of_mem_range {R : Type*} [NormedCommRing R] (a y : R)
    (hy : Pi.single 0 y ∈ Set.range (defect a)) : ∃ x, a * x = y := by
  obtain ⟨x, hx⟩ := hy
  refine ⟨x 0, ?_⟩
  have := congrFun hx 0
  rw [defect_apply] at this
  simpa using this

end OMA.P_mo_287850

open OMA.P_mo_287850 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_287850.main := by
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hnp : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ hp1
  have hp0 : (p : ℚ_[p]) ≠ 0 := by
    intro h; rw [h, norm_zero] at hnp
    have := Padic.norm_p (p := p); rw [h, norm_zero] at this
    exact absurd this.symm (inv_ne_zero (by positivity))
  refine ⟨?_, ?_⟩
  · let b : C(OnePoint ℕ, ℚ_[p]) := OnePoint.continuousMapMkNat (fun n => (p : ℚ_[p]) ^ n) 0
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnp)
    have hb : ∀ n : ℕ, b n = (p : ℚ_[p]) ^ n := fun n => rfl
    have hbi : b OnePoint.infty = 0 := rfl
    refine ⟨b * b, ?_, ?_⟩
    · apply defect_inj
      intro x y hxy
      have hd := (OnePoint.denseRange_coe (X := ℕ)).equalizer x.continuous y.continuous (by
        funext n
        have := congrArg (fun f : C(OnePoint ℕ, ℚ_[p]) => f n) hxy
        simp only [ContinuousMap.mul_apply, hb] at this
        exact mul_left_cancel₀ (by simp [hp0]) this)
      ext z
      exact congrFun hd z
    · intro hcl
      let g : ℕ → C(OnePoint ℕ, ℚ_[p]) := fun k => OnePoint.continuousMapMkNat
        (fun n => if n < k then ((p : ℚ_[p]) ^ n)⁻¹ else 0) 0
        (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => by
          simp [not_lt.2 hn]⟩))
      have hg : ∀ k n : ℕ, g k n = if n < k then ((p : ℚ_[p]) ^ n)⁻¹ else 0 := fun _ _ => rfl
      have hgi : ∀ k, g k OnePoint.infty = 0 := fun _ => rfl
      have hlim : Tendsto (fun k => b * b * g k) atTop (𝓝 b) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnp)
        refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
        induction z using OnePoint.rec with
        | infty => simp [ContinuousMap.sub_apply, hbi, hgi]
        | coe n =>
          simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, hb, hg]
          split_ifs with h
          · rw [mul_inv_cancel_right₀ (pow_ne_zero _ hp0), sub_self, norm_zero]; positivity
          · rw [mul_zero, zero_sub, norm_neg, norm_pow]
            exact pow_le_pow_of_le_one (norm_nonneg _) hnp.le (not_lt.1 h)
      have hmem : Pi.single 0 b ∈ Set.range (defect (b * b)) :=
        hcl.mem_of_tendsto (((continuous_single 0).tendsto _).comp hlim)
          (Eventually.of_forall fun k => ⟨Pi.single 0 (g k), defect_single _ _⟩)
      obtain ⟨x, hx⟩ := of_mem_range _ _ hmem
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ hp1
      have hxn := congrArg (fun f : C(OnePoint ℕ, ℚ_[p]) => f n) hx
      simp only [ContinuousMap.mul_apply, hb] at hxn
      have hx' : x n = ((p : ℚ_[p]) ^ n)⁻¹ := by
        have h2 : (p : ℚ_[p]) ^ n * ((p : ℚ_[p]) ^ n * x n) = (p : ℚ_[p]) ^ n * 1 := by
          rw [← mul_assoc, hxn, mul_one]
        have := mul_left_cancel₀ (pow_ne_zero n hp0) h2
        exact eq_inv_of_mul_eq_one_right this
      have h3 := ContinuousMap.norm_coe_le_norm x n
      rw [hx', norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at h3
      linarith
  · refine ⟨(p : ℤ_[p]), ?_, ?_⟩
    · apply defect_inj
      intro x y h
      have : (p : ℤ_[p]) ≠ 0 := by
        intro h0; have := PadicInt.norm_p (p := p); rw [h0, norm_zero] at this
        exact absurd this.symm (inv_ne_zero (by positivity))
      exact mul_left_cancel₀ this h
    · intro hs
      obtain ⟨x, hx⟩ := of_mem_range _ _ (hs (Pi.single 0 1))
      have hu : IsUnit (p : ℤ_[p]) := IsUnit.of_mul_eq_one _ hx
      rw [PadicInt.isUnit_iff, PadicInt.norm_p] at hu
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
