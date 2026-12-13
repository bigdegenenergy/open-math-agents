import OMAStatements.S_mo_302617

-- Reduction by @bigdegenenergy.
namespace OMA.R_mo_302617_R1

open OMA.S_mo_302617
open scoped ContDiff Manifold

universe u

/-- Choose the logarithm branches before choosing any metric.  A finite good
cover subordinate to coordinate charts suffices: on contractible overlaps
one lifts the nonvanishing determinant, and its triple defect is integral. -/
def H1 : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M],
    ∃ (r : ℕ) (U : CoordinateCover n M r), Nonempty (ExponentialCocycle U)

/-- Regularity of the scalar potential (the determinant is polynomial in
smooth entries and is real and strictly positive on the chart). -/
def H2 : Prop :=
  ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (h : KahlerMetric n M) (x : M),
    ContDiffOn ℝ ∞ (fun z => Real.log (h.matrix x z).det.re)
      (chartAt (Coordinates n) x).target

/-- Taking determinants in the change-of-frame formula multiplies the
Hermitian determinant by the squared modulus of the tangent transition.
Taking logs therefore subtracts 4π times the imaginary part of the lift. -/
def H3 : Prop :=
  ∀ {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (h : KahlerMetric n M) (U : CoordinateCover n M r) (c : ExponentialCocycle U)
    (i j : Fin r) (p : M), p ∈ U.domain i → p ∈ U.domain j →
    Real.log (h.matrix (U.center j) (coordinate U j p)).det.re =
      Real.log (h.matrix (U.center i) (coordinate U i p)).det.re -
        4 * Real.pi * (c.lift i j (coordinate U j p)).im

/-- Local calculus, independent of the metric: differentiate an additive
transition identity along Jv. The chart derivative commutes with J and the
Cauchy–Riemann equations turn d(Im lift)(Jv) into d(Re lift)(v). -/
def H4 : Prop :=
  ∀ {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (U : CoordinateCover n M r) (c : ExponentialCocycle U) (i j : Fin r)
    (f g : Coordinates n → ℝ),
    ContDiffOn ℝ ∞ f (chartAt (Coordinates n) (U.center i)).target →
    ContDiffOn ℝ ∞ g (chartAt (Coordinates n) (U.center j)).target →
    (∀ p ∈ U.domain i, p ∈ U.domain j → g (coordinate U j p) =
      f (coordinate U i p) - 4 * Real.pi * (c.lift i j (coordinate U j p)).im) →
    ∀ p ∈ U.domain i, p ∈ U.domain j → ∀ v : Coordinates n,
      fderiv ℝ g (coordinate U j p) (complexStructure n v) -
        fderiv ℝ f (coordinate U i p) (complexStructure n
          (fderiv ℂ (change (U.center j) (U.center i)) (coordinate U j p) v)) =
      (4 * Real.pi) * fderiv ℝ (fun z => -(c.lift i j z).re) (coordinate U j p) v

lemma exterior_scale {n : ℕ} (d : ℝ) (A : Coordinates n → Coordinates n →L[ℝ] ℝ)
    (z v w : Coordinates n) :
    exteriorOne (fun q => d • A q) z v w = d * exteriorOne A z v w := by
  change (fderiv ℝ (d • fun q => A q w) z) v - (fderiv ℝ (d • fun q => A q v) z) w = _
  rw [fderiv_const_smul_field, fderiv_const_smul_field]
  simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, exteriorOne]
  ring

lemma assemble (cover : H1) (regular : H2) (transform : H3)
    (differentiate : H4) {n : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓘(ℂ, Coordinates n)) ω M] (h : KahlerMetric n M) :
    ∃ (r : ℕ) (U : CoordinateCover n M r) (c : ExponentialCocycle U), RepresentsRicciClass h U c := by
  obtain ⟨r, U, ⟨c⟩⟩ := cover (n := n) M
  let P (i : Fin r) := fun z => Real.log (h.matrix (U.center i) z).det.re
  let A (i : Fin r) := fun z => (fderiv ℝ (P i) z).comp (complexStructure n)
  refine ⟨r, U, c, (fun i z => (4 * Real.pi)⁻¹ • A i z),
    (fun i j z => -(c.lift i j z).re), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply ContDiffOn.const_smul
    apply ContDiffOn.mono (s := (chartAt (Coordinates n) (U.center i)).target)
    · apply ContDiffOn.clm_comp _ contDiffOn_const
      exact ((regular h (U.center i)).fderiv_of_isOpen
        (chartAt (Coordinates n) (U.center i)).open_target (by simp))
    · rintro _ ⟨p, hp, rfl⟩
      exact (chartAt (Coordinates n) (U.center i)).map_source (U.subordinate i hp)
  · intro i j
    have hs : ContDiffOn ℝ ∞ (c.lift i j) (inChart U j (U.domain i ∩ U.domain j)) :=
      ((c.holomorphic i j).restrict_scalars ℝ).of_le (by simp)
    exact (hs.continuousLinearMap_comp Complex.reCLM).neg
  · intro i p _ v w
    rw [exterior_scale]
    change (4 * Real.pi)⁻¹ * exteriorOne (A i) _ v w =
      exteriorOne (A i) _ v w / 2 / (2 * Real.pi)
    ring
  · intro i j p hi hj v
    have hd := differentiate U c i j (P i) (P j) (regular h _) (regular h _)
      (transform h U c i j) p hi hj v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, A, ContinuousLinearMap.comp_apply]
    rw [← mul_sub, hd, ← mul_assoc, inv_mul_cancel₀ (by positivity : 4 * Real.pi ≠ 0), one_mul]
  · intro i j k p
    have he := congrArg Complex.re (c.coboundary_lift i j k p)
    simp only [Complex.add_re, Complex.sub_re, Complex.intCast_re] at he
    linarith only [he]

-- The hypotheses use ordinary small manifolds. This is enough in every
-- universe: finitely many Euclidean charts already surject onto the space.
lemma small_carrier {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] : Small.{0} M := by
  classical
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun p : M => (chartAt (Coordinates n) p).source)
    (fun p => (chartAt (Coordinates n) p).open_source.mem_nhds (mem_chart_source _ _))
  let idx := Fintype.equivFin ↥t
  apply small_of_surjective (f := fun q : Fin (Fintype.card ↥t) × Coordinates n =>
    (chartAt (Coordinates n) ((idx.symm q.1).val)).symm q.2)
  intro p
  have hp : p ∈ ⋃ x ∈ t, (chartAt (Coordinates n) x).source := by rw [ht]; trivial
  obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp hp
  exact ⟨(idx ⟨x,hx⟩, chartAt (Coordinates n) x p), by simp [hpx]⟩

lemma assemble_via_homeomorph (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
    (h : KahlerMetric n M) {S : Type} [TopologicalSpace S] (e : S ≃ₜ M) :
    ∃ (r : ℕ) (V : CoordinateCover n M r) (c : ExponentialCocycle V), RepresentsRicciClass h V c := by
  let chart (s : S) := e.transOpenPartialHomeomorph (chartAt (Coordinates n) (e s))
  letI : ChartedSpace (Coordinates n) S :=
    { atlas := Set.range chart
      chartAt := chart
      mem_chart_source := fun s => mem_chart_source (Coordinates n) (e s)
      chart_mem_atlas := fun s => ⟨s, rfl⟩ }
  have transition (x y : S) : (chart x).symm.trans (chart y) =
      (chartAt (Coordinates n) (e x)).symm.trans (chartAt (Coordinates n) (e y)) := by
    apply OpenPartialHomeomorph.ext
    · intro z
      change chartAt (Coordinates n) (e y) (e (e.symm ((chartAt (Coordinates n) (e x)).symm z))) = _
      rw [e.apply_symm_apply]
      rfl
    · intro z
      change chartAt (Coordinates n) (e x) (e (e.symm ((chartAt (Coordinates n) (e y)).symm z))) = _
      rw [e.apply_symm_apply]
      rfl
    · simp only [OpenPartialHomeomorph.trans_source]
      apply Set.ext
      intro z
      change (z ∈ (chartAt (Coordinates n) (e x)).target ∧
        e (e.symm ((chartAt (Coordinates n) (e x)).symm z)) ∈ (chartAt (Coordinates n) (e y)).source) ↔ _
      rw [e.apply_symm_apply]
      rfl
  letI : IsManifold (𝓘(ℂ, Coordinates n)) ω S :=
    { compatible := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        rw [transition]
        exact HasGroupoid.compatible (chart_mem_atlas _ _) (chart_mem_atlas _ _) }
  have ch (x y : S) : change (n := n) x y = change (e x) (e y) := by
    exact congrArg (fun k : OpenPartialHomeomorph (Coordinates n) (Coordinates n) => k.toFun) (transition x y)
  let hs : KahlerMetric n S :=
    { matrix := fun x => h.matrix (e x)
      smooth := fun x => h.smooth (e x)
      positive := fun x => h.positive (e x)
      hermitian := fun x => h.hermitian (e x)
      closed := fun x => h.closed (e x)
      compatible := by
        intro x y p hx hy v w
        rw [ch]
        exact h.compatible (e x) (e y) (e p) hx hy v w }
  letI : CompactSpace S := e.symm.compactSpace
  letI : T2Space S := e.isEmbedding.t2Space
  obtain ⟨r, U, c, a, b, ha, hb, hd, hab, hbc⟩ := assemble h1 h2 h3 h4 hs
  let V : CoordinateCover n M r :=
    { center := fun i => e (U.center i)
      domain := fun i => e.symm ⁻¹' U.domain i
      isOpen := fun i => (U.isOpen i).preimage e.symm.continuous
      covers := fun p => U.covers (e.symm p)
      subordinate := by
        intro i p hp
        have hh := U.subordinate i hp
        change e (e.symm p) ∈ (chartAt (Coordinates n) (e (U.center i))).source at hh
        simpa using hh }
  have coord (i : Fin r) (p : M) : coordinate V i p = coordinate U i (e.symm p) := by
    change chartAt (Coordinates n) (e (U.center i)) p = chartAt (Coordinates n) (e (U.center i)) (e (e.symm p))
    rw [e.apply_symm_apply]
  have images (i : Fin r) (s : Set S) : inChart V i (e.symm ⁻¹' s) = inChart U i s := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e.symm p, hp, (coord i p).symm⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨e q, by simpa using hq, rfl⟩
  let pull (i j k : Fin r) : C(↥(V.domain i ∩ V.domain j ∩ V.domain k),
      ↥(U.domain i ∩ U.domain j ∩ U.domain k)) :=
    ⟨fun p => ⟨e.symm p.val,p.property⟩, (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let d : ExponentialCocycle V :=
    { lift := c.lift
      holomorphic := fun i j => by
        rw [show inChart V j (V.domain i ∩ V.domain j) = _ from images j (U.domain i ∩ U.domain j)]
        exact c.holomorphic i j
      exp_lift := by
        intro i j p hi hj
        rw [coord]
        have hjac : jacobian (n := n) (V.center j) (V.center i) = jacobian (U.center j) (U.center i) := by
          unfold jacobian
          rw [ch]
        simpa only [tangentDetTransition, hjac] using c.exp_lift i j (e.symm p) hi hj
      integral := fun i j k => (c.integral i j k).comap (pull i j k)
      coboundary_lift := by
        intro i j k p
        simp only [coord]
        exact c.coboundary_lift i j k (pull i j k p) }
  refine ⟨r, V, d, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show inChart V i (V.domain i) = _ from images i (U.domain i)]
    exact ha i
  · intro i j
    rw [show inChart V j (V.domain i ∩ V.domain j) = _ from images j (U.domain i ∩ U.domain j)]
    exact hb i j
  · intro i p hp v w
    rw [coord]
    exact hd i (e.symm p) hp v w
  · intro i j p hi hj v
    simp only [coord]
    rw [show change (n := n) (V.center j) (V.center i) = _ from (ch (U.center j) (U.center i)).symm]
    exact hab i j (e.symm p) hi hj v
  · intro i j k p
    simp only [coord]
    exact hbc i j k (pull i j k p)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_302617.main := by
  intro h1 h2 h3 h4 n M _ _ _ _ _ h
  letI : Small.{0} M := small_carrier (n := n)
  let e := (equivShrink M).symm
  letI : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced e inferInstance
  exact assemble_via_homeomorph h1 h2 h3 h4 h
    (e.toHomeomorphOfIsInducing (Topology.IsEmbedding.induced e.injective).isInducing)

end OMA.R_mo_302617_R1
