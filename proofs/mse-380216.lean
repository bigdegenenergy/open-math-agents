import OMAStatements.S_mse_380216

open OMA.S_mse_380216
open Set Filter ContinuousMap
open scoped unitInterval Topology

namespace OMA.P_mse_380216

variable {G B P E : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace B] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- A homotopy of the identity on the E-coordinate over P, compatible with
the diagonal action. -/
structure Deformation (G P E : Type) [Group G] [MulAction G P] [MulAction G E]
    [TopologicalSpace P] [TopologicalSpace E] where
  run : C(I × P × E, E)
  atZero : ∀ p y, run (0, p, y) = y
  equivariant : ∀ t (g : G) p y, run (t, g • p, g • y) = g • run (t, p, y)

def Deformation.Collapses (d : Deformation G P E) (p : P) : Prop :=
  ∀ y z : E, d.run (1, p, y) = d.run (1, p, z)

def Deformation.identity : Deformation G P E where
  run := ⟨fun x => x.2.2, by fun_prop⟩
  atZero := by intros; rfl
  equivariant := by intros; rfl

def Deformation.compose (d e : Deformation G P E) : Deformation G P E where
  run := ⟨fun x => d.run (x.1, x.2.1, e.run x), by fun_prop⟩
  atZero := by intro p y; change d.run (0, p, e.run (0, p, y)) = y; simp only [d.atZero, e.atZero]
  equivariant := by
    intro t g p y
    change d.run (t, g • p, e.run (t, g • p, g • y)) =
      g • d.run (t, p, e.run (t, p, y))
    rw [e.equivariant, d.equivariant]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G E] in
lemma Deformation.collapses_compose (d e : Deformation G P E) {p : P}
    (h : d.Collapses p ∨ e.Collapses p) : (d.compose e).Collapses p := by
  intro y z
  change d.run (1, p, e.run (1, p, y)) = d.run (1, p, e.run (1, p, z))
  rcases h with h | h
  · exact h _ _
  · rw [h y z]

/-- A contraction in a local chart, with its time multiplied by a cutoff on
the base. The cutoff lets the chart formula extend by the identity. -/
lemma localDeformation {π : P → B} (hπ : IsPrincipal (G := G) π)
    (e : Bundle.Trivialization G π)
    (he : ∀ (g : G) (p : P), p ∈ e.source → (e (g • p)).2 = g * (e p).2)
    (ρ : C(B, ℝ)) (hρ : ∀ b, ρ b ∈ unitInterval) (hρs : tsupport ρ ⊆ e.baseSet)
    {y₀ : E} (H : (ContinuousMap.id E).Homotopy (ContinuousMap.const E y₀)) :
    ∃ d : Deformation G P E, ∀ p, ρ (π p) = 1 → d.Collapses p := by
  classical
  let τ : I × P × E → I := fun x =>
    ⟨(x.1 : ℝ) * ρ (π x.2.1), unitInterval.mul_mem x.1.2 (hρ _)⟩
  have hτ : Continuous τ := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (ρ.continuous.comp (hπ.continuous_proj.comp (continuous_fst.comp continuous_snd)))
  let a : I × P × E → G := fun x => (e x.2.1).2
  let F : I × P × E → E := fun x => a x • H (τ x, (a x)⁻¹ • x.2.2)
  let U : Set (I × P × E) := (fun x => x.2.1) ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage (continuous_fst.comp continuous_snd)
  have ha : ContinuousOn a U :=
    (e.toOpenPartialHomeomorph.continuousOn.comp
      (continuous_fst.comp continuous_snd).continuousOn (fun _ hx => hx)).snd
  have hF : ContinuousOn F U := by
    exact ha.smul (H.continuous.comp_continuousOn
      (hτ.continuousOn.prodMk (ha.inv.smul (continuous_snd.comp continuous_snd).continuousOn)))
  have hFzero (x : I × P × E) (hx : τ x = 0) : F x = x.2.2 := by
    dsimp [F]
    rw [hx, H.apply_zero]
    change a x • ((a x)⁻¹ • x.2.2) = x.2.2
    simp
  let D : I × P × E → E := fun x => if x ∈ U then F x else x.2.2
  have hD : Continuous D := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · apply ((hF x hx).continuousAt (hU.mem_nhds hx)).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hx] with z hz
      simp [D, hz]
    · have hx' : π x.2.1 ∉ tsupport ρ := fun hz => hx (e.mem_source.mpr (hρs hz))
      have hproj : Continuous (fun z : I × P × E => π z.2.1) :=
        hπ.continuous_proj.comp (continuous_fst.comp continuous_snd)
      apply ((continuous_snd.comp continuous_snd).continuousAt (x := x)).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (f := (ρ : B → ℝ))).isOpen_compl.preimage hproj
        |>.mem_nhds hx'] with z hz
      have hz' : ρ (π z.2.1) = 0 :=
        by
          by_contra h
          exact hz (subset_tsupport _ h)
      have ht : τ z = 0 := by
        apply Subtype.ext
        change (z.1 : ℝ) * ρ (π z.2.1) = 0
        rw [hz', mul_zero]
      simp [D, hFzero z ht]
  refine ⟨⟨⟨D, hD⟩, ?_, ?_⟩, ?_⟩
  · intro p y
    have ht : τ (0, p, y) = 0 := by
      apply Subtype.ext
      change 0 * ρ (π p) = 0
      exact zero_mul _
    change D (0, p, y) = y
    simp [D, hFzero _ ht]
  · intro t g p y
    have hm : g • p ∈ e.source ↔ p ∈ e.source := by
      simp only [e.mem_source, hπ.invariant]
    change D (t, g • p, g • y) = g • D (t, p, y)
    by_cases hp : p ∈ e.source
    · have hleft : (t, g • p, g • y) ∈ U := hm.mpr hp
      have hright : (t, p, y) ∈ U := hp
      have ht : τ (t, g • p, g • y) = τ (t, p, y) := by
        apply Subtype.ext
        change (t : ℝ) * ρ (π (g • p)) = (t : ℝ) * ρ (π p)
        rw [hπ.invariant]
      simp only [D, hleft, hright, if_true, F, ht, a, he g p hp]
      simp [mul_smul]
    · have hleft : (t, g • p, g • y) ∉ U := fun h => hp (hm.mp h)
      have hright : (t, p, y) ∉ U := hp
      simp [D, hleft, hright]
  · intro p hp y z
    have hmem : p ∈ e.source := e.mem_source.mpr (hρs (subset_tsupport ρ (by simp [hp])))
    have htime (w : E) : τ (1, p, w) = 1 := by
      apply Subtype.ext
      change 1 * ρ (π p) = 1
      rw [hp, mul_one]
    have hUmem (w : E) : (1, p, w) ∈ U := hmem
    change D (1, p, y) = D (1, p, z)
    simp [D, F, a, hUmem, htime, H.apply_one]

/-- Each base point has a neighborhood whose entire inverse image is
collapsed in the E-coordinate by one deformation. -/
lemma exists_localCollapse [CompactSpace B] [T2Space B] {π : P → B}
    (hπ : IsPrincipal (G := G) π)
    {y₀ : E} (H : (ContinuousMap.id E).Homotopy (ContinuousMap.const E y₀)) (b : B) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
      ∃ d : Deformation G P E, ∀ p, π p ∈ V → d.Collapses p := by
  obtain ⟨e, hb, he⟩ := hπ.charts b
  obtain ⟨K, hK, hbK, hKV⟩ := exists_compact_subset e.open_baseSet hb
  obtain ⟨ρ, hρK, _, hρs, hρ⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK e.open_baseSet hKV
  obtain ⟨d, hd⟩ := localDeformation hπ e he ρ hρ hρs H
  exact ⟨interior K, isOpen_interior, hbK, d,
    fun p hp => hd p (hρK (interior_subset hp))⟩

lemma exists_globalCollapse [CompactSpace B] [T2Space B] {π : P → B}
    (hπ : IsPrincipal (G := G) π)
    {y₀ : E} (H : (ContinuousMap.id E).Homotopy (ContinuousMap.const E y₀)) :
    ∃ d : Deformation G P E, ∀ p, d.Collapses p := by
  classical
  choose V hVo hbV d hd using fun b => exists_localCollapse hπ H b
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun b _ => mem_iUnion.mpr ⟨b, hbV b⟩)
  have hfinite (t : Finset B) : ∃ D : Deformation G P E,
      ∀ p, (∃ b ∈ t, π p ∈ V b) → D.Collapses p := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨Deformation.identity, by simp⟩
    | insert b t _ ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨(d b).compose D, fun p ⟨c, hc, hpc⟩ => ?_⟩
      apply Deformation.collapses_compose
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact Or.inl (hd _ _ hpc)
      · exact Or.inr (hD p ⟨c, hc, hpc⟩)
  obtain ⟨D, hD⟩ := hfinite s
  refine ⟨D, fun p => hD p ?_⟩
  obtain ⟨b, hb, hp⟩ := mem_iUnion₂.mp (hs (mem_univ (π p)))
  exact ⟨b, hb, hp⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G E] in
lemma contractibleMaps [LocallyCompactSpace P]
    (y₀ : E) (D : Deformation G P E) (hD : ∀ p, D.Collapses p) :
    ContractibleSpace (EquivariantMaps G P E) := by
  let F : EquivariantMaps G P E := ⟨⟨fun p => D.run (1, p, y₀), by fun_prop⟩, by
    intro g p
    change D.run (1, g • p, y₀) = g • D.run (1, p, y₀)
    rw [hD (g • p) y₀ (g • y₀), D.equivariant]⟩
  let K : I × EquivariantMaps G P E → EquivariantMaps G P E := fun x =>
    ⟨⟨fun p => D.run (x.1, p, x.2.val p), by fun_prop⟩, by
      intro g p
      change D.run (x.1, g • p, x.2.val (g • p)) = g • D.run (x.1, p, x.2.val p)
      rw [x.2.property, D.equivariant]⟩
  have hK : Continuous K := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : (I × EquivariantMaps G P E) × P =>
      D.run (x.1.1, x.2, x.1.2.val x.2))
    have hev : Continuous (fun x : (I × EquivariantMaps G P E) × P => x.1.2.val x.2) :=
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    exact D.run.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk hev))
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨F, ⟨⟨⟨K, hK⟩, ?_, ?_⟩⟩⟩
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    exact fun p => D.atZero p (f.val p)
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    exact fun p => hD p (f.val p) y₀

end OMA.P_mse_380216

theorem OMA.solution : type_of% @OMA.S_mse_380216.main := by
  intro G B P E hG tG htG tB hB hB₂ tP hP aP tE aE hE hc π hπ
  obtain ⟨y₀, ⟨H⟩⟩ := id_nullhomotopic E
  obtain ⟨D, hD⟩ := OMA.P_mse_380216.exists_globalCollapse hπ H
  exact OMA.P_mse_380216.contractibleMaps y₀ D hD
