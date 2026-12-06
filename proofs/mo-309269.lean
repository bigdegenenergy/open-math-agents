import OMAStatements.S_mo_309269

open OMA.S_mo_309269

namespace OMA.P_mo_309269

open Bundle VectorField Filter Set
open scoped Manifold ContDiff Topology

section ManifoldHelpers

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

lemma exists_smooth_field_eq (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    ∃ V : FieldOn E M, Smooth V ∧ V p = v := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hp_mem : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hnb : e.baseSet ∈ 𝓝 p := e.open_baseSet.mem_nhds hp_mem
  obtain ⟨ρ, hρ_sub, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E)) hnb).mem_iff.mp
    Filter.univ_mem
  let w : E := (e ⟨p, v⟩).2
  let s : FieldOn E M := fun x ↦ e.symm x w
  have hs : CMDiff[e.baseSet] ∞ (T% s) := by
    rw [e.contMDiffOn_section_baseSet_iff]
    exact (contMDiffOn_const (c := w)).congr fun x hx ↦ by simp only [s, e.apply_mk_symm hx w]
  refine ⟨fun x ↦ ρ x • s x, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport ρ.contMDiff.contMDiffOn e.open_baseSet hρ_sub hs
  · simp only [ρ.eq_one, one_smul, s, w]
    exact e.symm_apply_apply_mk hp_mem v

lemma exists_smooth_fun_zero_mfderiv_one (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (hv : v ≠ 0) :
    ∃ f : M → ℝ, CMDiff ∞ f ∧ f p = 0 ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p v = 1 := by
  let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p v
  have hw : w ≠ 0 := by
    intro h0
    have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E))
      (mem_extChartAt_source p)
    have hv0 : v = 0 := by
      let L := mfderiv[range 𝓘(ℝ, E)] (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p)
      have h1 : L ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p) v) = v :=
        congrArg (fun T ↦ T v) hcomp
      have h0' : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p) v = 0 := h0
      rw [h0', map_zero] at h1
      exact h1.symm
    exact hv hv0
  obtain ⟨φ, -, hφw⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hw)
  let ψ : E →L[ℝ] ℝ := (‖w‖⁻¹ : ℝ) • φ
  have hψw : ψ w = 1 := by
    simp [ψ, hφw, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let g : M → ℝ := fun x ↦ ψ (extChartAt 𝓘(ℝ, E) p x - extChartAt 𝓘(ℝ, E) p p)
  obtain ⟨ρ, -, -⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) p).mem_iff.mp
    Filter.univ_mem
  let f : M → ℝ := fun x ↦ ρ x • g x
  have hg_smooth : CMDiff[(chartAt E p).source] ∞ g := by
    have hsub : CMDiff[(chartAt E p).source] ∞
        (fun x ↦ extChartAt 𝓘(ℝ, E) p x - extChartAt 𝓘(ℝ, E) p p) :=
      (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := p)).sub contMDiffOn_const
    exact ψ.contDiff.contMDiff.comp_contMDiffOn hsub
  have hf_smooth : CMDiff ∞ f := ρ.contMDiff_smul hg_smooth
  have hfg : f =ᶠ[𝓝 p] g := by
    filter_upwards [ρ.eventuallyEq_one] with x hx
    simp [f, hx]
  have hfp : f p = 0 := by
    rw [hfg.eq_of_nhds]
    simp [g]
  have hmfderiv_g : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g p
      (ψ.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p)) := by
    have h1 : HasFDerivAt (fun y : E ↦ ψ (y - extChartAt 𝓘(ℝ, E) p p)) ψ
        (extChartAt 𝓘(ℝ, E) p p) :=
      (ψ.hasFDerivAt.sub_const (ψ (extChartAt 𝓘(ℝ, E) p p))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ map_sub ψ y (extChartAt 𝓘(ℝ, E) p p))
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p) :=
      (mdifferentiableAt_extChartAt (mem_chart_source E p)).hasMFDerivAt
    exact h1.hasMFDerivAt.comp p h2
  refine ⟨f, hf_smooth, hfp, ?_⟩
  rw [hfg.mfderiv_eq, hmfderiv_g.mfderiv]
  exact hψw

lemma eventually_ne_zero_of_smooth {V : FieldOn E M} (hV : Smooth V) {p : M} (hp : V p ≠ 0) :
    ∀ᶠ q in 𝓝 p, V q ≠ 0 := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hp_mem : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  have hcont : ContinuousAt (fun q ↦ (e ⟨q, V q⟩).2) p :=
    ((e.contMDiffAt_section_iff hp_mem).mp (hV p)).continuousAt
  have hne : (e ⟨p, V p⟩).2 ≠ 0 := by
    intro h0
    apply hp
    have h1 := e.symm_apply_apply_mk hp_mem (V p)
    have h2 := e.symm_apply_apply_mk hp_mem (0 : TangentSpace 𝓘(ℝ, E) p)
    have h3 : (e ⟨p, (0 : TangentSpace 𝓘(ℝ, E) p)⟩).2 = 0 :=
      congrArg Prod.snd (e.zeroSection ℝ hp_mem)
    rw [h3] at h2
    rw [h0, h2] at h1
    exact h1.symm
  filter_upwards [e.open_baseSet.mem_nhds hp_mem, hcont.eventually_ne hne] with q hq hqne hVq0
  apply hqne
  rw [hVq0]
  exact congrArg Prod.snd (e.zeroSection ℝ hq)

lemma part1 (P : Projection E M)
    (hP_idem : ∀ p v, P p (P p v) = P p v)
    (hP_smooth : ∀ X, Smooth X → Smooth (fun p ↦ P p (X p))) :
    ((∀ X U, Smooth X → Smooth U → Horizontal P X → Vertical P U →
      mlieBracket 𝓘(ℝ, E) X U = 0) ↔
      ∀ p : M, P p = 0 ∨ P p = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p)) ∧
    ((∀ X Y, Smooth X → Smooth Y → Horizontal P X → Horizontal P Y →
      Horizontal P (mlieBracket 𝓘(ℝ, E) X (oNeill P X Y))) ↔
     (∀ X Y, Smooth X → Smooth Y → Horizontal P X → Horizontal P Y →
      Horizontal P (mlieBracket 𝓘(ℝ, E) X Y))) := by
  constructor
  · constructor
    · intro h p
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hP0, hPid⟩
      have hv_V_ex : ∃ u, P p u ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hP0 (ContinuousLinearMap.ext hall)
      obtain ⟨u0, hu0⟩ := hv_V_ex
      let vV : TangentSpace 𝓘(ℝ, E) p := P p u0
      have hvV : vV ≠ 0 := hu0
      have hv_H_ex : ∃ w, P p w ≠ w := by
        by_contra hall
        push Not at hall
        exact hPid (ContinuousLinearMap.ext hall)
      obtain ⟨w0, hw0⟩ := hv_H_ex
      let vH : TangentSpace 𝓘(ℝ, E) p := w0 - P p w0
      have hvH : vH ≠ 0 := sub_ne_zero.mpr hw0.symm
      obtain ⟨X0, hX0, hX0p⟩ := exists_smooth_field_eq p vH
      obtain ⟨U0, hU0, hU0p⟩ := exists_smooth_field_eq p vV
      let X : FieldOn E M := fun q ↦ X0 q - P q (X0 q)
      let U : FieldOn E M := fun q ↦ P q (U0 q)
      have hX_smooth : Smooth X := hX0.sub_section (hP_smooth X0 hX0)
      have hU_smooth : Smooth U := hP_smooth U0 hU0
      have hX_hor : Horizontal P X := fun q ↦ by
        simp [X, map_sub, hP_idem]
      have hU_ver : Vertical P U := fun q ↦ hP_idem q (U0 q)
      have hXp : X p = vH := by
        simp [X, hX0p, vH, map_sub, hP_idem]
      have hUp : U p = vV := by
        simp [U, hU0p, vV, hP_idem]
      obtain ⟨f, hf_smooth, hfp, hmfderiv_f⟩ := exists_smooth_fun_zero_mfderiv_one p vH hvH
      have hfU_smooth : Smooth (f • U) := hf_smooth.smul_section hU_smooth
      have hfU_ver : Vertical P (f • U) := fun q ↦ by
        simp [map_smul, hU_ver q]
      have hbr0 : mlieBracket 𝓘(ℝ, E) X (f • U) p = 0 :=
        congrFun (h X (f • U) hX_smooth hfU_smooth hX_hor hfU_ver) p
      have hbr : mlieBracket 𝓘(ℝ, E) X (f • U) p = vV := by
        rw [mlieBracket_smul_right (hf_smooth.mdifferentiable (by simp) p)
          (hU_smooth.mdifferentiable (by simp) p)]
        rw [hXp, hUp, hfp, zero_smul, add_zero]
        have hmf : (d% f p vH : ℝ) = 1 := hmfderiv_f
        rw [hmf, one_smul]
      exact hvV (hbr.symm.trans hbr0)
    · intro hP X U hX hU hX_hor hU_ver
      ext p
      rcases hP p with h0 | hid
      · by_cases hsub : P p = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p)
        · have : ∀ v : TangentSpace 𝓘(ℝ, E) p, v = 0 := fun v ↦ by
            have := congrArg (fun L ↦ L v) (h0.symm.trans hsub)
            simpa using this.symm
          exact this _
        · have hv_ex : ∃ v : TangentSpace 𝓘(ℝ, E) p, v ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hsub
            ext v
            simp [h0, hall v]
          obtain ⟨v, hv⟩ := hv_ex
          obtain ⟨V, hV, hVp⟩ := exists_smooth_field_eq p v
          let Z : FieldOn E M := fun q ↦ V q - P q (V q)
          have hZ_smooth : Smooth Z := hV.sub_section (hP_smooth V hV)
          have hZp : Z p ≠ 0 := by
            simp [Z, hVp, h0, hv]
          have hU_ev : U =ᶠ[𝓝 p] (0 : FieldOn E M) := by
            filter_upwards [eventually_ne_zero_of_smooth hZ_smooth hZp] with q hZq
            rcases hP q with hq0 | hqid
            · have := hU_ver q
              rw [hq0, zero_apply] at this
              exact this.symm
            · exfalso
              apply hZq
              simp [Z, hqid]
          rw [(EventuallyEq.rfl (f := X)).mlieBracket_vectorField_eq hU_ev]
          simp
      · by_cases hsub : P p = 0
        · have : ∀ v : TangentSpace 𝓘(ℝ, E) p, v = 0 := fun v ↦ by
            have := congrArg (fun L ↦ L v) (hsub.symm.trans hid)
            simpa using this.symm
          exact this _
        · have hv_ex : ∃ v : TangentSpace 𝓘(ℝ, E) p, v ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hsub
            ext v
            simp [hall v]
          obtain ⟨v, hv⟩ := hv_ex
          obtain ⟨V, hV, hVp⟩ := exists_smooth_field_eq p v
          let W : FieldOn E M := fun q ↦ P q (V q)
          have hW_smooth : Smooth W := hP_smooth V hV
          have hWp : W p ≠ 0 := by
            simp [W, hVp, hid, hv]
          have hX_ev : X =ᶠ[𝓝 p] (0 : FieldOn E M) := by
            filter_upwards [eventually_ne_zero_of_smooth hW_smooth hWp] with q hWq
            rcases hP q with hq0 | hqid
            · exfalso
              apply hWq
              simp [W, hq0]
            · have := hX_hor q
              rw [hqid, ContinuousLinearMap.id_apply] at this
              exact this
          rw [hX_ev.mlieBracket_vectorField_eq (EventuallyEq.rfl (f := U))]
          simp
  · constructor
    · intro h X Y hX hY hX_hor hY_hor p
      by_contra hne
      have hXY_ne : X p ≠ 0 ∨ Y p ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h0 : mlieBracket 𝓘(ℝ, E) X Y p = 0 :=
          mlieBracketWithin_eq_zero_of_eq_zero hboth.1 hboth.2
        rw [h0, map_zero] at hne
        exact hne rfl
      have hcore : ∀ (A B : FieldOn E M), Smooth A → Smooth B →
          Horizontal P A → Horizontal P B → A p ≠ 0 →
          P p (mlieBracket 𝓘(ℝ, E) A B p) ≠ 0 → False := by
        intro A B hA hB hA_hor hB_hor hAp hPAB
        let W : FieldOn E M := oNeill P A B
        have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M :=
          IsManifold.of_le (n := ∞) (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
        have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
        have hAB_smooth : Smooth (mlieBracket 𝓘(ℝ, E) A B) :=
          ContDiff.mlieBracket_vectorField hA hB (by simp)
        have hW_smooth : Smooth W :=
          (hP_smooth _ hAB_smooth).const_smul_section
        have hWp : W p ≠ 0 := by
          simp only [W, oNeill, smul_ne_zero_iff]
          exact ⟨by norm_num, hPAB⟩
        have hPWp : P p (W p) = W p := by
          simp only [W, oNeill, map_smul, hP_idem]
        obtain ⟨f, hf_smooth, hfp, hmfderiv_f⟩ := exists_smooth_fun_zero_mfderiv_one p (A p) hAp
        have hfB_smooth : Smooth (f • B) := hf_smooth.smul_section hB
        have hfB_hor : Horizontal P (f • B) := fun q ↦ by
          simp [map_smul, hB_hor q]
        have hoNeill_eq : oNeill P A (f • B) = f • W := by
          ext q
          simp only [oNeill, W]
          rw [mlieBracket_smul_right (hf_smooth.mdifferentiable (by simp) q)
            (hB.mdifferentiable (by simp) q)]
          rw [map_add, map_smul, map_smul, hB_hor q, smul_zero, zero_add]
          rw [smul_comm]
          rfl
        have h0 := h A (f • B) hA hfB_smooth hA_hor hfB_hor p
        rw [hoNeill_eq] at h0
        rw [mlieBracket_smul_right (hf_smooth.mdifferentiable (by simp) p)
          (hW_smooth.mdifferentiable (by simp) p)] at h0
        rw [hfp, zero_smul, add_zero] at h0
        have hmf : (d% f p (A p) : ℝ) = 1 := hmfderiv_f
        rw [hmf, one_smul, hPWp] at h0
        exact hWp h0
      rcases hXY_ne with hXp | hYp
      · exact hcore X Y hX hY hX_hor hY_hor hXp hne
      · refine hcore Y X hY hX hY_hor hX_hor hYp ?_
        rw [mlieBracket_swap_apply, map_neg, neg_ne_zero]
        exact hne
    · intro h X Y hX hY hX_hor hY_hor p
      have ho0 : oNeill P X Y = 0 := by
        ext q
        simp [oNeill, h X Y hX hY hX_hor hY_hor q]
      rw [ho0, mlieBracket_zero_right]
      simp

end ManifoldHelpers

lemma part2 {E M G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F G]
    (P : Projection E M) (act : G → M → M)
    (hinj : ∀ p, Function.Injective (fun v ↦ fundamental (E := E) (F := F) act v p))
    (hrange : ∀ p, Set.range (fun v ↦ fundamental (E := E) (F := F) act v p) = {u | P p u = u})
    (W : FieldOn E M) (hW : Vertical P W) :
    (∀ p, ∃! v, fundamental (E := E) (F := F) act v p = W p) ∧
    ((∃ v, fundamental (E := E) (F := F) act v = W) ↔
      ∀ p q, ∃ v, fundamental (E := E) (F := F) act v p = W p ∧
        fundamental (E := E) (F := F) act v q = W q) := by
  have hex : ∀ p, ∃! v, fundamental (E := E) (F := F) act v p = W p := by
    intro p
    have hmem : W p ∈ Set.range (fun v ↦ fundamental (E := E) (F := F) act v p) := by
      rw [hrange p]
      exact hW p
    obtain ⟨v, hv⟩ := hmem
    exact ⟨v, hv, fun v' hv' ↦ hinj p (hv'.trans hv.symm)⟩
  refine ⟨hex, ⟨fun ⟨v, hv⟩ p q ↦ ⟨v, congrFun hv p, congrFun hv q⟩, fun hpair ↦ ?_⟩⟩
  by_cases hM : Nonempty M
  · obtain ⟨p0⟩ := hM
    obtain ⟨v0, hv0, huniq⟩ := hex p0
    refine ⟨v0, funext fun q ↦ ?_⟩
    obtain ⟨v, hvp, hvq⟩ := hpair p0 q
    rw [← huniq v hvp]
    exact hvq
  · refine ⟨0, funext fun p ↦ (hM ⟨p⟩).elim⟩

lemma part3 :
    (∀ p, verticalProjection p (liftX p) = 0 ∧ verticalProjection p (liftY p) = 0) ∧
    (∀ p u v, metric p u (0, v) = 0 ↔ verticalProjection p u = 0 ∨ v = 0) ∧
    (∀ p u v, verticalProjection p u = 0 → verticalProjection p v = 0 →
      metric p u v = u.1.1 * v.1.1 + u.1.2 * v.1.2) ∧
    (∀ p u, u ≠ 0 → 0 < metric p u u) ∧
    (∀ p, (2 : ℝ)⁻¹ • verticalProjection p (lieBracket ℝ liftX liftY p) =
      fderiv ℝ (fun a : ℝ ↦ translation a p) 0 p.1.1) ∧
    ¬ ∃ v : ℝ, ∀ p, (2 : ℝ)⁻¹ • verticalProjection p (lieBracket ℝ liftX liftY p) =
      fderiv ℝ (fun a : ℝ ↦ translation a p) 0 v := by
  have h1 : ∀ p, verticalProjection p (liftX p) = 0 ∧ verticalProjection p (liftY p) = 0 := by
    intro p
    simp [verticalProjection, liftX, liftY]
  have h2 : ∀ p u v, metric p u (0, v) = 0 ↔ verticalProjection p u = 0 ∨ v = 0 := by
    intro p u v
    simp [metric, verticalProjection, Prod.ext_iff]
  have h3 : ∀ p u v, verticalProjection p u = 0 → verticalProjection p v = 0 →
      metric p u v = u.1.1 * v.1.1 + u.1.2 * v.1.2 := by
    intro p u v hu hv
    simp [metric, hu, hv]
  have h4 : ∀ p u, u ≠ 0 → 0 < metric p u u := by
    intro p u hu
    rcases u with ⟨⟨x, y⟩, t⟩
    simp only [metric, verticalProjection]
    have hnn : 0 ≤ x * x + y * y + (t - p.1.1 ^ 2 * y) * (t - p.1.1 ^ 2 * y) := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (t - p.1.1 ^ 2 * y)]
    refine lt_of_le_of_ne hnn ?_
    intro heq
    have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    have ht : t = 0 := by rw [hx, hy] at heq; nlinarith
    exact hu (by simp [hx, hy, ht])
  have hderiv_trans : ∀ (p : ProductBundle) (a : ℝ),
      fderiv ℝ (fun b : ℝ ↦ translation b p) 0 a = ((0, 0), a) := by
    intro p a
    have hhd : HasFDerivAt (fun b : ℝ ↦ translation b p)
        ((0 : ℝ →L[ℝ] Plane).prod (ContinuousLinearMap.id ℝ ℝ)) 0 := by
      have hfst : HasFDerivAt (fun _ : ℝ ↦ p.1) (0 : ℝ →L[ℝ] Plane) 0 := hasFDerivAt_const p.1 0
      have hsnd : HasFDerivAt (fun b : ℝ ↦ p.2 + b) (ContinuousLinearMap.id ℝ ℝ) 0 := by
        simpa using (hasFDerivAt_id (0 : ℝ)).const_add p.2
      exact hfst.prodMk hsnd
    rw [hhd.fderiv]
    rfl
  have hbracket : ∀ p : ProductBundle,
      (2 : ℝ)⁻¹ • verticalProjection p (lieBracket ℝ liftX liftY p) = ((0, 0), p.1.1) := by
    intro p
    have hX : fderiv ℝ liftX p = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (((1, 0), 0) : ProductBundle) p).fderiv
    have hY_has : HasFDerivAt liftY
        ((0 : ProductBundle →L[ℝ] Plane).prod
          ((2 * p.1.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ Plane ℝ)))) p := by
      have hfst : HasFDerivAt (fun _ : ProductBundle ↦ ((0, 1) : Plane))
          (0 : ProductBundle →L[ℝ] Plane) p := hasFDerivAt_const _ p
      have hcoord : HasFDerivAt (fun q : ProductBundle ↦ q.1.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)) p :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p
          (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt
      have hsq : HasFDerivAt (fun q : ProductBundle ↦ q.1.1 ^ 2)
          ((2 * p.1.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ Plane ℝ))) p := by
        simpa [pow_one, mul_comm] using hcoord.pow 2
      exact hfst.prodMk hsq
    rw [lieBracket_eq]
    dsimp only
    rw [hX, hY_has.fderiv]
    simp only [zero_apply, sub_zero, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', liftX, verticalProjection, Prod.smul_mk, smul_zero,
      smul_eq_mul, mul_one]
    ext <;> simp
  have h5 : ∀ p, (2 : ℝ)⁻¹ • verticalProjection p (lieBracket ℝ liftX liftY p) =
      fderiv ℝ (fun a : ℝ ↦ translation a p) 0 p.1.1 := by
    intro p
    rw [hbracket p, hderiv_trans p p.1.1]
  have h6 : ¬ ∃ v : ℝ, ∀ p, (2 : ℝ)⁻¹ • verticalProjection p (lieBracket ℝ liftX liftY p) =
      fderiv ℝ (fun a : ℝ ↦ translation a p) 0 v := by
    rintro ⟨v, hv⟩
    have h0 := hv (((v + 1, 0), 0) : ProductBundle)
    rw [hbracket, hderiv_trans] at h0
    have := congrArg Prod.snd h0
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end OMA.P_mo_309269

theorem OMA.solution : type_of% @OMA.S_mo_309269.main := by
  refine ⟨?_, ?_, OMA.P_mo_309269.part3⟩
  · intro E M _ _ _ _ _ _ _ P hP_idem hP_smooth
    exact OMA.P_mo_309269.part1 P hP_idem hP_smooth
  · intro E M G F _ _ _ _ _ _ _ _ _ P act hinj hrange W hW
    exact OMA.P_mo_309269.part2 P act hinj hrange W hW
