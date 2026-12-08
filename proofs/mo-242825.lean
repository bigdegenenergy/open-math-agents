import OMAStatements.S_mo_242825

open OMA.S_mo_242825
open scoped Manifold ContDiff
open Set Filter Topology Manifold

namespace OMA.P_mo_242825

abbrev E := Fin 2 → ℝ

noncomputable def form : ContinuousAlternatingMap ℝ E ℝ (Fin 2) where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun x : Fin 2 → E => Matrix.det (Matrix.of x))
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    fun_prop

lemma form_apply (u v : E) : form ![u,v] = u 0 * v 1 - u 1 * v 0 := by
  change Matrix.det (Matrix.of ![u,v]) = _
  simp [Matrix.det_fin_two, Matrix.of_apply]

noncomputable def r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma r_ne (n : ℕ) : r n ≠ 0 := by
  unfold r
  positivity

lemma r_embed : IsEmbedding r := by
  let f : ℕ → {x : ℝ // x ≠ 0} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hf : IsEmbedding f := by
    apply IsEmbedding.of_comp (continuous_of_discreteTopology) continuous_subtype_val
    exact (Homeomorph.addRight (1 : ℝ)).isEmbedding.comp Nat.isClosedEmbedding_coe_real.isEmbedding
  exact IsEmbedding.subtypeVal.comp ((Homeomorph.inv₀ ℝ).isEmbedding.comp hf)

noncomputable def e (q : ℝ × ℕ) : E := ![(1-q.1)*(q.2 : ℝ), r q.2]

lemma embed (t : ℝ) : IsEmbedding (fun n : ℕ => e (t,n)) := by
  apply IsEmbedding.of_comp continuous_of_discreteTopology (continuous_apply (1 : Fin 2))
  exact r_embed

lemma closed0 : IsClosed (range (fun n : ℕ => e (0,n))) := by
  have h : range (fun n : ℕ => e (0,n)) =
      {z : E | z 0 ∈ range (fun n : ℕ => (n : ℝ))} ∩
      {z : E | (z 0 + 1) * z 1 = 1} := by
    ext z
    constructor
    · rintro ⟨n,rfl⟩
      simp [e, r, mul_inv_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)]
    · rintro ⟨⟨n,hn⟩,h⟩
      refine ⟨n, ?_⟩
      have hz : z 0 = (n : ℝ) := hn.symm
      have h1 : z 1 = r n := by
        unfold r
        change (z 0 + 1) * z 1 = 1 at h
        rw [hz] at h
        apply (mul_eq_one_iff_eq_inv₀ (show (n : ℝ) + 1 ≠ 0 by positivity)).mp
        simpa [mul_comm] using h
      funext i
      fin_cases i <;> simp [e, hz, h1]
  rw [h]
  exact (Nat.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply 0)).inter
    (isClosed_eq (by fun_prop) continuous_const)

lemma notclosed1 : ¬ IsClosed (range (fun n : ℕ => e (1,n))) := by
  intro h
  have ht : Tendsto (fun n : ℕ => e (1,n)) atTop (𝓝 (0 : E)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa [e] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simpa [e, r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨n,hn⟩ := h.mem_of_tendsto ht (.of_forall fun n => mem_range_self n)
  exact r_ne n (by simpa [e] using congrFun hn (1 : Fin 2))

universe u v w x

abbrev V := ULift.{u} E
abbrev B := ULift.{v} E
abbrev D := ULift.{x} ℕ
abbrev Z := PUnit.{w+1}

noncomputable def L : V.{u} ≃L[ℝ] E where
  toLinearEquiv := ULift.moduleEquiv
  continuous_toFun := Homeomorph.ulift.continuous
  continuous_invFun := Homeomorph.ulift.symm.continuous

instance : FiniteDimensional ℝ V.{u} :=
  FiniteDimensional.of_injective L.toLinearMap L.injective

noncomputable def ch : B.{v} ≃ₜ V.{u} :=
  Homeomorph.ulift.trans Homeomorph.ulift.symm

noncomputable instance : ChartedSpace V.{u} B.{v} :=
  ch.toOpenPartialHomeomorph.singletonChartedSpace (by simp)

instance : IsManifold (𝓘(ℝ, V.{u})) ∞ B.{v} :=
  ch.toOpenPartialHomeomorph.isManifold_singleton (by simp)

instance : DiscreteTopology D.{x} := Homeomorph.ulift.isEmbedding.discreteTopology

noncomputable instance : ChartedSpace Z.{w} D.{x} := ChartedSpace.ofDiscreteTopology

instance : IsManifold (𝓘(ℝ, Z.{w})) ∞ D.{x} := IsManifold.of_discreteTopology _

noncomputable def Ω : TwoForm V.{u} B.{v} :=
  fun _ => form.compContinuousLinearMap L.toContinuousLinearMap

lemma nd (p : B.{v}) (a : V.{u}) (h : ∀ z : V.{u}, Ω.{u,v} p ![a,z] = 0) : a = 0 := by
  have h0 := h (L.{u}.symm ![0,1])
  have h1 := h (L.{u}.symm ![1,0])
  change form ![L.{u} a,L.{u} (L.{u}.symm ![0,1])] = 0 at h0
  change form ![L.{u} a,L.{u} (L.{u}.symm ![1,0])] = 0 at h1
  rw [L.{u}.apply_symm_apply, form_apply] at h0 h1
  simp at h0 h1
  apply L.{u}.injective
  ext i
  fin_cases i <;> simp_all

lemma deriv_ch (p : B.{v}) (z : V.{u}) :
    mfderiv (𝓘(ℝ, V.{u})) (𝓘(ℝ, V.{u})) (fun z : V.{u} => (chartAt V.{u} p).symm z) z =
      ContinuousLinearMap.id ℝ V.{u} := by
  let q : B.{v} := ch.symm z
  have hq := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, V.{u})) (x := q)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hq
  change (mfderiv (𝓘(ℝ, V.{u})) (𝓘(ℝ, V.{u})) (fun z => ch.symm z) (ch q) :
    V.{u} →L[ℝ] V.{u}) = ContinuousLinearMap.id ℝ V.{u} at hq
  change (mfderiv (𝓘(ℝ, V.{u})) (𝓘(ℝ, V.{u})) (fun z => ch.symm z) z :
    V.{u} →L[ℝ] V.{u}) = ContinuousLinearMap.id ℝ V.{u}
  rw [show ch q = z from ch.apply_symm_apply z] at hq
  exact hq

lemma pb_eq (p : B.{v}) : pullbackTwoForm (E := V.{u}) (F := V.{u}) Ω.{u,v}
    (fun z : V.{u} => (chartAt V.{u} p).symm z) =
      fun _ => form.compContinuousLinearMap L.toContinuousLinearMap := by
  funext z
  unfold pullbackTwoForm Ω
  rw [deriv_ch]
  ext a
  rfl

lemma symp : IsSymplecticForm Ω.{u,v} := by
  refine ⟨nd, fun p => ?_⟩
  dsimp only
  let g : TwoForm V.{u} V.{u} := pullbackTwoForm Ω.{u,v} (fun z : V.{u} => (chartAt V.{u} p).symm z)
  change ContDiffOn ℝ ∞ g univ ∧ ∀ z ∈ univ, extDerivWithin g univ z = 0
  have he : g = fun _ => form.compContinuousLinearMap L.toContinuousLinearMap := pb_eq p
  rw [he]
  refine ⟨contDiff_const.contDiffOn, fun z hz => ?_⟩
  simp only [extDerivWithin_univ, extDeriv, fderiv_const_apply]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V.{u} ℝ).map_zero

noncomputable def f (q : ℝ × D.{x}) : B.{v} := ⟨e (q.1,q.2.down)⟩

lemma smoothV : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Z.{w}))) (𝓘(ℝ, E)) ∞
    (fun q : ℝ × D.{x} => e (q.1,q.2.down)) := by
  have hn : ContMDiff (𝓘(ℝ, Z.{w})) (𝓘(ℝ, ℝ)) ∞ (fun n : D.{x} => (n.down : ℝ)) :=
    contMDiff_of_discreteTopology
  have hr : ContMDiff (𝓘(ℝ, Z.{w})) (𝓘(ℝ, ℝ)) ∞ (fun n : D.{x} => r n.down) :=
    contMDiff_of_discreteTopology
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · change ContMDiff _ _ _ (fun q : ℝ × D.{x} => (1-q.1)*(q.2.down : ℝ))
    exact (contMDiff_const.sub contMDiff_fst).mul (hn.comp contMDiff_snd)
  · exact hr.comp contMDiff_snd

lemma smooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Z.{w}))) (𝓘(ℝ, V.{u})) ∞ f.{v,x} := by
  have hs : ContMDiff (𝓘(ℝ, V.{u})) (𝓘(ℝ, V.{u})) ∞ (ch.symm : V.{u} → B.{v}) := by
    have hh := contMDiffOn_chart_symm (I := 𝓘(ℝ, V.{u})) (n := ∞) (x := (0 : B.{v}))
    exact contMDiffOn_univ.mp hh
  exact hs.comp (L.symm.toContinuousLinearMap.contDiff.contMDiff.comp smoothV)

lemma immersion (t : ℝ) : IsImmersion (𝓘(ℝ, Z.{w})) (𝓘(ℝ, V.{u})) ∞
    (fun n : D.{x} => f.{v,x} (t,n)) := by
  apply IsImmersionOfComplement.isImmersion (F := V.{u})
  intro a
  let b : V.{u} := ch (f.{v,x} (t,a))
  let c := (ch.trans (Homeomorph.addRight (-b))).toOpenPartialHomeomorph
  have hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, V.{u})) ∞ B.{v} := by
    apply mem_maximalAtlas_iff.mpr
    intro c' hc'
    have he : c' = ch.toOpenPartialHomeomorph := hc'
    subst c'
    constructor <;> constructor <;> apply ContDiff.contDiffOn
    all_goals first
      | change ContDiff ℝ ∞ (fun y : V.{u} => y + -b); fun_prop
      | change ContDiff ℝ ∞ (fun y : V.{u} => y - -b); fun_prop
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    continuous_of_discreteTopology.continuousAt (ContinuousLinearEquiv.uniqueProd ℝ V.{u} Z.{w})
    (chartAt Z.{w} a) c (mem_chart_source Z.{w} a) (by simp [c])
    (IsManifold.chart_mem_maximalAtlas a) hc
  intro y hy
  have hy' : (chartAt Z.{w} a).symm y = a := rfl
  have hzero : y = 0 := Subsingleton.elim _ _
  subst y
  change ch (f.{v,x} (t,(chartAt Z.{w} a).symm 0)) + -b = 0
  rw [hy']
  exact add_neg_cancel b

lemma zero_symp (om : TwoForm Z.{w} D.{x}) : IsSymplecticForm om := by
  constructor
  · intros
    exact Subsingleton.elim _ _
  · intro p
    have ha (a : ContinuousAlternatingMap ℝ Z.{w} ℝ (Fin 2)) : a = 0 := by
      ext z
      exact a.map_eq_zero_of_eq z (i := 0) (j := 1) (Subsingleton.elim _ _) (by decide)
    haveI : Subsingleton (ContinuousAlternatingMap ℝ Z.{w} ℝ (Fin 2)) :=
      ⟨fun a b => (ha a).trans (ha b).symm⟩
    refine ⟨contDiff_of_subsingleton.contDiffOn, fun z hz => ?_⟩
    ext a
    exact ContinuousAlternatingMap.map_eq_zero_of_eq _ a (i := 0) (j := 1) (Subsingleton.elim _ _) (by decide)

lemma range_f (t : ℝ) : range (fun n : D.{x} => f.{v,x} (t,n)) =
    (Homeomorph.ulift.symm : E → B.{v}) '' range (fun n : ℕ => e (t,n)) := by
  ext y
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨e (t,n.down), ⟨n.down,rfl⟩, rfl⟩
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨⟨n⟩,rfl⟩

end OMA.P_mo_242825

open OMA.P_mo_242825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242825.main) := by
  intro h
  letI : SecondCountableTopology B := (Homeomorph.ulift : B ≃ₜ E).secondCountableTopology
  letI : SecondCountableTopology D := (Homeomorph.ulift : D ≃ₜ ℕ).secondCountableTopology
  obtain ⟨Φ, _, hΦ⟩ := h (E := V) (M := B) (F := Z) (N := D)
    Ω symp _ _ f smooth.contMDiffOn
    (fun t ht => ⟨⟨immersion t, Homeomorph.ulift.symm.isEmbedding.comp ((embed t).comp Homeomorph.ulift.isEmbedding)⟩, zero_symp _⟩) rfl rfl
  have hc : IsClosed (range (fun n : D => f (0,n))) := by
    rw [range_f]
    exact Homeomorph.ulift.symm.isClosedMap _ closed0
  have h1 : IsClosed (range (fun n : D => f (1,n))) := hΦ ▸ (Φ 1).toHomeomorph.isClosedMap _ hc
  rw [range_f] at h1
  apply notclosed1
  simpa using Homeomorph.ulift.isClosedMap _ h1
