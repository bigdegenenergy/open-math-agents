import OMAStatements.S_mo_94903

open OMA.S_mo_94903

theorem OMA.solution : type_of% @OMA.S_mo_94903.main := by
  constructor
  · intro E ι _ _ _ _ p hp hd f
    constructor
    · intro hf
      let q := (normSeminorm ℝ ℝ).comp f
      have hq : Continuous q := continuous_norm.comp hf
      obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hp q hq
      obtain ⟨i, hi⟩ := hd.finset_le s
      have hs : s.sup p ≤ p i := Finset.sup_le_iff.mpr hi
      refine ⟨i, C, C.coe_nonneg, fun x => ?_⟩
      have hx := hC x
      change ‖f x‖ ≤ (C : ℝ) * (s.sup p) x at hx
      rw [← Real.norm_eq_abs]
      exact hx.trans (mul_le_mul_of_nonneg_left (hs x) C.coe_nonneg)
    · rintro ⟨i, C, hC, hf⟩
      refine hp.continuous_real_rng f ⟨{i}, ⟨C, hC⟩, fun x => ?_⟩
      rw [Finset.sup_singleton]
      exact (le_abs_self (f x)).trans (hf x)
  · intro I E F _ _ _ ι f
    constructor
    · intro hf i
      letI : TopologicalSpace E := lcInductiveTopology ι
      have hi : @Continuous (F i) E _ (lcInductiveTopology ι) (ι i) :=
        continuous_sInf_rng.mpr (fun _ ht => ht.2.2.2 i)
      exact hf.comp hi
    · intro hf
      let t := TopologicalSpace.induced (f : E → ℝ) inferInstance
      refine continuous_sInf_dom (t := t) ?_ continuous_induced_dom
      exact ⟨LocallyConvexSpace.induced f, topologicalAddGroup_induced f,
        continuousSMul_induced f, fun i => continuous_induced_rng.mpr (hf i)⟩
