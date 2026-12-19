import OMAStatements.S_mo_511345

open OMA.S_mo_511345
open Filter Topology Set
open scoped ContDiff

namespace OMA.P_mo_511345

lemma u_mem_pow (k : ℕ) : u ∈ m ^ k := by
  let a : A := ⟨id, by
    change ContDiff ℝ ∞ id
    exact contDiff_id⟩
  let b : A :=
    ⟨fun x => ((Polynomial.X : Polynomial ℝ) ^ k).eval x⁻¹ * expNegInvGlue x,
      by
        change ContDiff ℝ ∞ (fun x =>
          ((Polynomial.X : Polynomial ℝ) ^ k).eval x⁻¹ * expNegInvGlue x)
        exact expNegInvGlue.contDiff_polynomial_eval_inv_mul _⟩
  have ha : a ∈ m := rfl
  have heq : b * a ^ k = u := by
    apply Subtype.ext
    funext x
    simp only [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply]
    change (((Polynomial.X : Polynomial ℝ) ^ k).eval x⁻¹ * expNegInvGlue x) * x ^ k =
      expNegInvGlue x
    rw [Polynomial.eval_X_pow]
    by_cases hx : x = 0
    · subst x
      simp
    · rw [mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hx), one_mul]
  rw [← heq]
  exact (m ^ k).mul_mem_left b (Ideal.pow_mem_pow ha k)

lemma linear_curve (v : ℝ) :
    ContDiffAt ℝ ∞ (fun t : ℝ => v * t) 0 ∧
    (fun t : ℝ => v * t) 0 = 0 ∧ HasDerivAt (fun t : ℝ => v * t) v 0 := by
  refine ⟨(contDiff_const.mul contDiff_id).contDiffAt, mul_zero _, ?_⟩
  simpa only [mul_one] using (hasDerivAt_id' (x := (0 : ℝ))).const_mul v

end OMA.P_mo_511345

open OMA.P_mo_511345

theorem OMA.solution : type_of% @OMA.S_mo_511345.main := by
  have hleft : velocities u.val = Iic 0 := by
    ext v
    constructor
    · rintro ⟨γ, _, hγ, hd, hz⟩
      have hs := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
      apply le_of_tendsto hs
      filter_upwards [hz, self_mem_nhdsWithin] with t ht (hp : 0 < t)
      rw [slope_def_field, hγ, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (expNegInvGlue.zero_iff_nonpos.mp ht) hp.le
    · intro hv
      obtain ⟨hc, h0, hd⟩ := linear_curve v
      refine ⟨fun t => v * t, hc, h0, hd, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hv ht.le)
  have hright : velocities (fun _ => 0) = univ := by
    ext v
    constructor
    · exact fun _ => mem_univ _
    · intro _
      obtain ⟨hc, h0, hd⟩ := linear_curve v
      exact ⟨fun t => v * t, hc, h0, hd, Eventually.of_forall fun _ => rfl⟩
  refine ⟨?_, expNegInvGlue.zero, ?_, hleft, hright, ?_⟩
  · intro h
    change ∀ᶠ x in 𝓝 (0 : ℝ), expNegInvGlue x = 0 at h
    have hz : ∀ᶠ x in 𝓝[>] (0 : ℝ), expNegInvGlue x = 0 :=
      h.filter_mono nhdsWithin_le_nhds
    have hfalse : ∀ᶠ x in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [hz, self_mem_nhdsWithin] with x hx (hp : 0 < x)
      exact (expNegInvGlue.pos_of_pos hp).ne' hx
    exact hfalse.exists.elim fun _ hf => hf
  · intro k
    have hu : Ideal.span ({u} : Set A) ≤ m ^ k := by
      rw [Ideal.span_le, singleton_subset_iff]
      exact u_mem_pow k
    exact le_antisymm (sup_le (sup_le le_sup_left (hu.trans le_sup_right)) le_sup_right)
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  · rw [hleft, hright]
    intro h
    have hbad : (1 : ℝ) ∈ Iic (0 : ℝ) := h.symm ▸ mem_univ _
    exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (mem_Iic.mp hbad)
