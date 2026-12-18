import OMAReductions.R_mo_501037_R1

/- Credit: @bigdegenenergy. -/

open scoped ENNReal

namespace OMA.HyperplaneShift

noncomputable section

private abbrev Seq := lp (fun _ : ℕ => ℝ) 2

private abbrev K : Submodule ℝ Seq :=
  LinearMap.ker (lp.evalₗ (𝕜 := ℝ) (fun _ : ℕ => ℝ) 2 0)

private def prepend (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => f n

private theorem exponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private theorem prepend_mem (x : Seq) : Memℓp (prepend x) 2 := by
  apply (memℓp_gen_iff exponent_pos).2
  apply (summable_nat_add_iff 1).1
  exact (memℓp_gen_iff exponent_pos).1 (lp.memℓp x)

private def shift (x : Seq) : K :=
  ⟨⟨prepend x, prepend_mem x⟩, by rfl⟩

private noncomputable def shiftIso : Seq →ₗᵢ[ℝ] K where
  toFun := shift
  map_add' x y := by
    apply Subtype.ext
    apply lp.ext
    funext n
    change prepend (x + y : Seq) n = ((shift x : Seq) + (shift y : Seq)) n
    rw [lp.coeFn_add, lp.coeFn_add]
    change prepend ((x : ℕ → ℝ) + (y : ℕ → ℝ)) n = (prepend x + prepend y) n
    cases n <;> simp [prepend, Pi.add_apply]
  map_smul' c x := by
    apply Subtype.ext
    apply lp.ext
    funext n
    change prepend (c • x : Seq) n = (c • (shift x : Seq)) n
    rw [lp.coeFn_smul, lp.coeFn_smul]
    change prepend (c • (x : ℕ → ℝ)) n = (c • prepend x) n
    cases n <;> simp [prepend, Pi.smul_apply]
  norm_map' x := by
    change ‖(shift x : Seq)‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow exponent_pos (shift x : Seq), lp.norm_eq_tsum_rpow exponent_pos x]
    congr 1
    change (∑' n : ℕ, ‖prepend x n‖ ^ (2 : ℝ≥0∞).toReal) = _
    have hs := (memℓp_gen_iff exponent_pos).1 (prepend_mem x)
    rw [hs.tsum_eq_zero_add]
    change ‖(0 : ℝ)‖ ^ (2 : ℝ≥0∞).toReal +
      (∑' n : ℕ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal) = _
    rw [norm_zero, Real.zero_rpow (ne_of_gt exponent_pos), zero_add]

private theorem shiftIso_surjective : Function.Surjective shiftIso := by
  intro y
  have hm : Memℓp (fun n : ℕ => (y : Seq) (n + 1)) 2 :=
    (memℓp_gen_iff exponent_pos).2 <|
      (summable_nat_add_iff 1).2 ((memℓp_gen_iff exponent_pos).1 (lp.memℓp (y : Seq)))
  refine ⟨⟨_, hm⟩, ?_⟩
  apply Subtype.ext
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change 0 = (y : Seq) 0
    have hy : (y : Seq) 0 = 0 := y.property
    exact hy.symm
  | succ n => rfl

end

end OMA.HyperplaneShift

open OMA.HyperplaneShift in
theorem OMA.solution : OMA.R_mo_501037_R1.H1 := by
  intro p hp M H he
  obtain ⟨e, he⟩ := he
  have hk : H.map e.toLinearEquiv.toLinearMap = K := by
    ext y
    rw [Submodule.mem_map, LinearMap.mem_ker, lp.evalₗ_apply]
    change (∃ x, x ∈ H ∧ e x = y) ↔ y 0 = 0
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he x).1 hx
    · intro hy
      refine ⟨e.symm y, (he _).2 ?_, e.apply_symm_apply y⟩
      rw [e.apply_symm_apply]
      exact hy
  let s := (LinearIsometryEquiv.ofSurjective shiftIso shiftIso_surjective).toContinuousLinearEquiv
  exact ⟨e.trans (s.trans (e.ofSubmodules H K hk).symm)⟩
