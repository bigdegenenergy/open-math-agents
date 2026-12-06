import OMAStatements.S_mo_444430

open OMA.S_mo_444430
open MeasureTheory Set Topology Matrix
open scoped ENNReal

namespace OMA.P_mo_444430

universe u v

theorem compactT (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] : StrongPropertyT.{u,v} G := by
  classical
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let m : Measure G := Measure.haarMeasure K
  have hm : m univ = 1 := Measure.haarMeasure_self (K₀ := K)
  letI : IsFiniteMeasure m := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  letI : Measure.IsMulLeftInvariant m := by dsimp [m]; infer_instance
  intro l
  refine ⟨1, by norm_num, ?_⟩
  intro c hc
  refine ⟨fun _ => (⟨m, by rw [hm]; exact ENNReal.one_lt_top, ⟨univ, isCompact_univ, by simp⟩⟩,
    ⟨0, by simp, ⟨univ, isCompact_univ, by simp⟩⟩), ?_⟩
  intro E _ _ _ π hπ hb
  have hi (x : E) : Integrable (fun g => π g x) m := by
    simpa using (hπ x).continuousOn.integrableOn_compact (μ := m) isCompact_univ
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image l.continuous_toFun.continuousOn
  let F : E →ₗ[ℂ] E :=
    { toFun := fun x => ∫ g, π g x ∂m
      map_add' := fun x y => by
        simp only [map_add]
        exact integral_add (hi x) (hi y)
      map_smul' := fun a x => by simp [integral_smul] }
  have hF (x : E) : ‖F x‖ ≤ Real.exp (c + B) * ‖x‖ := by
    change ‖∫ g, π g x ∂m‖ ≤ _
    have H : ∀ᵐ g ∂m, ‖π g x‖ ≤ Real.exp (c + B) * ‖x‖ := by
      filter_upwards with g
      calc
        ‖π g x‖ ≤ ‖π g‖ * ‖x‖ := (π g).le_opNorm x
        _ ≤ Real.exp (c + B) * ‖x‖ := by
          gcongr
          exact (hb g).trans (Real.exp_le_exp.mpr (by
            have := hB (mem_image_of_mem l.toFun (mem_univ g))
            linarith))
    simpa [measureReal_def, hm] using norm_integral_le_of_norm_le_const H
  let P := F.mkContinuous (Real.exp (c+B)) hF
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x g
    change π g (∫ t, π t x ∂m) = ∫ t, π t x ∂m
    rw [← (π g).integral_comp_comm (hi x)]
    simpa only [map_mul, ContinuousLinearMap.mul_apply] using
      (integral_mul_left_eq_self (μ := m) (fun t => π t x) g)
  · intro x hx
    change (∫ t, π t x ∂m) = x
    simp [hx, measureReal_def, hm]
  · intro n x
    change ‖(∫ g, π g x ∂m) - (∫ g, π g x ∂(0 : Measure G)) - (∫ g, π g x ∂m)‖ ≤ _
    simp
    positivity

theorem soCompact (n : ℕ) : CompactSpace (specialOrthogonalGroup (Fin n) ℝ) := by
  classical
  apply isCompact_iff_compactSpace.mp
  let S := (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  change IsCompact S
  have hs : IsClosed S := by
    have he : S = {A | A * Aᵀ = 1} ∩ {A | A.det = 1} := by
      ext A
      exact mem_specialOrthogonalGroup_iff.trans (and_congr_left' (mem_orthogonalGroup_iff (Fin n) ℝ))
    rw [he]
    exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  let J : Set (Matrix (Fin n) (Fin n) ℝ) := univ.pi fun _ => univ.pi fun _ => Icc (-1) 1
  have hj : IsCompact J := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  apply hj.of_isClosed_subset hs
  intro A hA
  have ha := (mem_orthogonalGroup_iff (Fin n) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hA).1
  intro i _
  intro j _
  have hh := congr_fun (congr_fun ha i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hh
  have hle : A i j * A i j ≤ ∑ k, A i k * A i k :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
  rw [hh] at hle
  exact ⟨by nlinarith, by nlinarith⟩

theorem soT (n : ℕ) : StrongPropertyT.{0,v} (specialOrthogonalGroup (Fin n) ℝ) := by
  let G := specialOrthogonalGroup (Fin n) ℝ
  letI : CompactSpace G := soCompact n
  letI : IsTopologicalGroup G := {
    continuous_mul := continuous_induced_rng.mpr
      ((continuous_subtype_val.comp continuous_fst).matrix_mul
        (continuous_subtype_val.comp continuous_snd))
    continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.matrix_transpose }
  exact compactT G

noncomputable def push {G H : Type*} [TopologicalSpace G] [TopologicalSpace H] [T2Space H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (f : G → H) (hf : Continuous f) (m : CompactMeasure G) : CompactMeasure H where
  measure := m.measure.map f
  finite := by rw [Measure.map_apply hf.measurable MeasurableSet.univ, preimage_univ]; exact m.finite
  carried := by
    obtain ⟨K, hk, hz⟩ := m.carried
    refine ⟨f '' K, hk.image hf, ?_⟩
    rw [Measure.map_apply hf.measurable (hk.image hf).isClosed.measurableSet.compl]
    exact measure_mono_null (fun x hx hxk => hx (mem_image_of_mem f hxk)) hz

theorem pushedIntegral {G H E : Type*} [TopologicalSpace G] [TopologicalSpace H] [T2Space H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : G → H) (hf : Continuous f) (m : CompactMeasure G) (a : H → E) (ha : Continuous a) :
    (∫ y, a y ∂(push f hf m).measure) = ∫ x, a (f x) ∂m.measure := by
  apply integral_map hf.measurable.aemeasurable
  obtain ⟨K, hk, hz⟩ := (push f hf m).carried
  have h := ha.continuousOn.aestronglyMeasurable_of_isCompact (μ := (push f hf m).measure)
    hk hk.isClosed.measurableSet
  have hkAE : ∀ᵐ x ∂(push f hf m).measure, x ∈ K := ae_iff.mpr hz
  rw [Measure.restrict_eq_self_of_ae_mem hkAE] at h
  exact h

theorem quotientT (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    (h : StrongPropertyT.{u,v} G) : StrongPropertyT.{u,v} (G ⧸ N) := by
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace (G ⧸ N) := borel (G ⧸ N)
  letI : BorelSpace (G ⧸ N) := ⟨rfl⟩
  letI : IsClosed (N : Set G) := hN
  let q := QuotientGroup.mk' N
  have hq : Continuous q := QuotientGroup.continuous_mk
  intro l
  let L : Length G := ⟨l.toFun ∘ q, l.continuous_toFun.comp hq, fun g => l.nonneg _,
    by simp [l.map_one], fun g => by simp [l.map_inv], fun g k => by simpa using l.map_mul_le (q g) (q k)⟩
  obtain ⟨s, hs, H⟩ := h L
  refine ⟨s, hs, ?_⟩
  intro c hc
  obtain ⟨m, hm⟩ := H c hc
  refine ⟨fun n => (push q hq (m n).1, push q hq (m n).2), ?_⟩
  intro E _ _ _ π hp hb
  obtain ⟨P, hP, hfix, herr⟩ := hm E (π.comp q) (fun x => (hp x).comp hq) (fun g => hb (q g))
  refine ⟨P, ?_, fun x hx => hfix x (fun g => hx (q g)), ?_⟩
  · intro x g
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective (s := N) g
    exact hP x k
  · intro n x
    simpa only [integrateAction, MonoidHom.comp_apply, pushedIntegral q hq _ _ (hp x)] using herr n x

end OMA.P_mo_444430

open OMA.P_mo_444430

theorem OMA.solution : type_of% @OMA.S_mo_444430.main := by
  refine ⟨fun n _ => soT n, fun G _ _ _ _ _ => compactT G, ?_⟩
  intro G _ _ _ _ _ N _ hN h
  exact quotientT G N hN h
