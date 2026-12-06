import OMAStatements.S_mo_299195

open OMA.S_mo_299195
open scoped OMA.S_mo_299195

namespace OMA.P_mo_299195

open Function Set Topology

lemma tz_eq {x y : TraceZero} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

lemma tr_rat (q : ℚ) : trace (algebraMap ℚ Qbar q) = q := by
  exact Algebra.normalizedTrace_algebraMap_apply_eq_self ℚ Qbar q

lemma tr_gal (g : GaloisGroup) (x : Qbar) : trace (g x) = trace x := by
  exact Algebra.normalizedTrace_map ℚ Qbar g.toAlgHom x

lemma coord_inv (q : ℚ) (z : TraceZero) :
    coordinates (algebraMap ℚ Qbar q + z.val) = (q,z) := by
  have h : trace (algebraMap ℚ Qbar q + z.val) = q := by
    rw [map_add, tr_rat, z.trace_val, add_zero]
  apply Prod.ext
  · exact h
  · apply tz_eq
    change algebraMap ℚ Qbar q + z.val - algebraMap ℚ Qbar
      (trace (algebraMap ℚ Qbar q + z.val)) = z.val
    rw [h]
    abel

lemma coord_surj : Surjective coordinates := by
  rintro ⟨q,z⟩
  exact ⟨_, coord_inv q z⟩

lemma coord_inj : Injective coordinates := by
  intro x y h
  have h1 : trace x = trace y := congrArg Prod.fst h
  have h2 : x - algebraMap ℚ Qbar (trace x) = y - algebraMap ℚ Qbar (trace y) :=
    congrArg (fun p : ℚ × TraceZero => p.2.val) h
  rw [h1] at h2
  exact sub_left_injective h2

lemma coord_act (g : GaloisGroup) (x : Qbar) :
    coordinates (g x) = (trace x, actOnTraceZero (g, tracePart x)) := by
  apply Prod.ext
  · exact tr_gal g x
  · apply tz_eq
    change g x - algebraMap ℚ Qbar (trace (g x)) =
      g (x - algebraMap ℚ Qbar (trace x))
    rw [tr_gal, map_sub, AlgEquiv.commutes]

lemma cont_tz : Continuous actOnTraceZero := by
  rw [continuous_prod_of_discrete_right]
  intro z
  rw [continuous_discrete_rng]
  intro w
  let U := (fun g : GaloisGroup => actOnTraceZero (g,z)) ⁻¹' {w}
  change IsOpen U
  by_cases h : U.Nonempty
  · obtain ⟨g,hg⟩ := h
    have hg' : g z.val = w.val := congrArg TraceZero.val hg
    have he : U = (fun k : GaloisGroup => g⁻¹ * k) ⁻¹'
        (MulAction.stabilizer GaloisGroup z.val : Set GaloisGroup) := by
      ext k
      change actOnTraceZero (k,z) = w ↔ (g⁻¹ * k) • z.val = z.val
      rw [AlgEquiv.smul_def, AlgEquiv.mul_apply]
      change actOnTraceZero (k,z) = w ↔ g.symm (k z.val) = z.val
      rw [g.symm_apply_eq] 
      constructor
      · intro hk
        exact (congrArg TraceZero.val hk).trans hg'.symm
      · intro hk
        exact tz_eq (hk.trans hg')
    rw [he]
    exact (stabilizer_isOpen_of_isIntegral z.val).preimage (by fun_prop)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isOpen_empty

end OMA.P_mo_299195

open OMA.P_mo_299195
open Function Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_299195.main := by
  let f : ℚ × TraceZero → ℝ × TraceZero := Prod.map (fun q : ℚ => (q : ℝ)) id
  have hf : IsUniformEmbedding f :=
    Rat.isUniformEmbedding_coe_real.prod (show IsUniformEmbedding (id : TraceZero → TraceZero) from
      ⟨IsUniformInducing.id, injective_id⟩)
  have hm : IsUniformEmbedding completionMap :=
    isUniformEmbedding_comap (hf.injective.comp coord_inj)
  have hc : IsUniformEmbedding coordinates := hf.of_comp_iff.mp hm
  have ht : T2Space Qbar := hm.isEmbedding.t2Space
  have hn : ¬ DiscreteTopology Qbar := by
    intro hd
    let z := tracePart (0 : Qbar)
    let j : ℚ → Qbar := fun q => algebraMap ℚ Qbar q + z.val
    have hjcomp : coordinates ∘ j = (fun q : ℚ => (q,z)) :=
      funext (fun q => coord_inv q z)
    have hj : IsEmbedding j := hc.isEmbedding.of_comp_iff.mp (by
      rw [hjcomp]
      exact isEmbedding_prodMkLeft z)
    have : DiscreteTopology ℚ := hj.discreteTopology
    exact not_isOpen_singleton (0 : ℚ) (isOpen_discrete _)
  have ha : Continuous (fun p : GaloisGroup × Qbar => p.1 p.2) := by
    apply hc.isEmbedding.continuous_iff.mpr
    have h1 : Continuous (fun p : GaloisGroup × Qbar => trace p.2) :=
      (continuous_fst.comp hc.isEmbedding.continuous).comp continuous_snd
    have h2 : Continuous (fun p : GaloisGroup × Qbar => tracePart p.2) :=
      (continuous_snd.comp hc.isEmbedding.continuous).comp continuous_snd
    have h3 := cont_tz.comp (continuous_fst.prodMk h2)
    have hh : coordinates ∘ (fun p : GaloisGroup × Qbar => p.1 p.2) =
        (fun p : GaloisGroup × Qbar => (trace p.2, actOnTraceZero (p.1, tracePart p.2))) :=
      funext (fun p => coord_act p.1 p.2)
    rw [hh]
    exact h1.prodMk h3
  have hb : Continuous actOnCompletion := by
    exact (continuous_fst.comp continuous_snd).prodMk
      (cont_tz.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have he : ∀ (g : GaloisGroup) (x : Qbar),
      completionMap (g x) = actOnCompletion (g, completionMap x) := by
    intro g x
    exact congrArg f (coord_act g x)
  refine ⟨ht, hn, hc, coord_surj, ha, hb, he, ?_⟩
  have hd : DenseRange f := Rat.denseRange_cast.prodMap denseRange_id
  have hd' : DenseRange completionMap := by
    change Dense (range (f ∘ coordinates))
    rw [coord_surj.range_comp]
    exact hd
  let pkg : AbstractCompletion Qbar :=
    ⟨ℝ × TraceZero, completionMap, inferInstance, inferInstance, inferInstance,
      hm.isUniformInducing, hd'⟩
  exact ⟨UniformSpace.Completion.cPkg.compareEquiv pkg,
    UniformSpace.Completion.cPkg.compare_coe pkg⟩
