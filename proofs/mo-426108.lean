import OMAStatements.S_mo_426108

open OMA.S_mo_426108
open Filter Topology Asymptotics

namespace OMA.P_mo_426108

theorem derivative_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {f : E → V} {L : E →L[ℝ] V} {x : E} :
    HasVectorFrechetDerivativeAt f L x ↔ HasFDerivAt f L x := by
  let d : E → E := fun y => y - x
  let r : E → V := fun y => f y - f x - L (d y)
  have hn : (fun y => ‖d y‖) =O[ℝ; 𝓝 x] d :=
    (isBigO_norm_left.mpr (isBigO_refl d _)).isBigOTVS
  have hd : d =O[ℝ; 𝓝 x] (fun y => ‖d y‖) :=
    (isBigO_norm_right.mpr (isBigO_refl d _)).isBigOTVS
  have hz : ∀ᶠ y in 𝓝 x, ‖d y‖ = 0 → r y = 0 := by
    apply Filter.Eventually.of_forall
    intro y hy
    have h : y = x := sub_eq_zero.mp (norm_eq_zero.mp hy)
    subst y
    simp [d, r]
  have hs : (𝓝 x : Filter E) = pure x ⊔ 𝓝[≠] x := by
    have hu : insert x ({x}ᶜ : Set E) = Set.univ := by
      ext y
      simp [or_not]
    simpa only [hu, nhdsWithin_univ] using nhdsWithin_insert x ({x}ᶜ : Set E)
  change Tendsto (fun y => ‖d y‖⁻¹ • r y) (𝓝[≠] x) (𝓝 0) ↔ HasFDerivAt f L x
  rw [hasFDerivAt_iff_isLittleOTVS]
  change _ ↔ r =o[ℝ; 𝓝 x] d
  constructor
  · intro h
    have hp : Tendsto (fun y => ‖d y‖⁻¹ • r y) (pure x) (𝓝 0) := by
      simpa [d, r] using tendsto_pure_nhds (fun y => ‖d y‖⁻¹ • r y) x
    have hall : Tendsto (fun y => ‖d y‖⁻¹ • r y) (𝓝 x) (𝓝 0) := by
      rw [hs]
      exact hp.sup h
    exact ((isLittleOTVS_iff_tendsto_inv_smul hz).mpr hall).trans_isBigOTVS hn
  · intro h
    exact (h.trans_isBigOTVS hd).tendsto_inv_smul.mono_left nhdsWithin_le_nhds

end OMA.P_mo_426108

open OMA.P_mo_426108

theorem OMA.solution : type_of% @OMA.S_mo_426108.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n V _ _ _ _ _ _ f x L L' h h'
    exact (derivative_iff.mp h).unique (derivative_iff.mp h')
  · intro n V _ _ _ _ _ φ x h a
    refine ⟨(fderiv ℝ φ x).smulRight a, ?_⟩
    have hs := derivative_iff.mpr h.hasFDerivAt
    unfold HasVectorFrechetDerivativeAt at hs ⊢
    simpa only [ContinuousLinearMap.smulRight_apply, ← sub_smul, smul_smul,
      smul_eq_mul, zero_smul] using hs.smul_const a
  · intro n V _ _ _ _ _ _ Ω T v
    exact ⟨Distribution.lineDerivCLM v T, fun _ => Distribution.lineDerivCLM_apply⟩
