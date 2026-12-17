import OMAStatements.S_mo_301748

open OMA.S_mo_301748
open Set

namespace OMA.P_mo_301748

noncomputable section

def normBorn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : VectorBornology E where
  bounded := NormBounded
  singleton x := ⟨‖x‖, by simp⟩
  mono := by
    rintro s t h ⟨R, hR⟩
    exact ⟨R, fun x hx => hR x (h hx)⟩
  union := by
    rintro s t ⟨R, hR⟩ ⟨S, hS⟩
    exact ⟨max R S, fun x hx => hx.elim
      (fun h => (hR x h).trans (le_max_left _ _))
      (fun h => (hS x h).trans (le_max_right _ _))⟩
  smul := by
    rintro a s ⟨R, hR⟩
    refine ⟨‖a‖ * R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg a)
  disk := by
    rintro s ⟨R, hR⟩
    refine ⟨Metric.closedBall 0 R, ?_, ⟨R, ?_⟩, convex_closedBall _ _,
      balanced_closedBall_zero⟩
    · intro x hx
      simpa [Metric.mem_closedBall, dist_zero_right] using hR x hx
    · intro x hx
      simpa [Metric.mem_closedBall, dist_zero_right] using hx

theorem normDisk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : NormBounded s) : DiskPresentation (normBorn E) E s := by
  refine ⟨LinearMap.id, Function.injective_id, ?_, s, hs, ?_⟩
  · intro t ht
    change NormBounded (LinearMap.id '' t)
    simpa using ht
  · simp

theorem normSeparated (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Separated (normBorn E) :=
  fun _ hs => ⟨E, inferInstance, inferInstance, normDisk hs⟩

theorem normComplete (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    Complete (normBorn E) :=
  fun _ hs => ⟨E, inferInstance, inferInstance, inferInstance, normDisk hs⟩

theorem zeroBoundedBilinear {A V H : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
    (B : VectorBornology A) (C : VectorBornology V) (D : VectorBornology H) :
    BoundedBilinear B C D 0 := by
  intro s t _ _
  apply D.mono _ (D.singleton 0)
  rintro _ ⟨x, _, y, _, rfl⟩
  simp

/-- A nonzero tensor on a one-dimensional scalar factor forces its bounded sets
to be norm bounded. -/
theorem scalarBound {A V H : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
    {B : VectorBornology A} {C : VectorBornology V} {D : VectorBornology H}
    {i : A →ₗ[ℝ] V →ₗ[ℝ] H} (hi : BoundedBilinear B C D i) (hD : Complete D)
    {a : A} (ev : A →ₗ[ℝ] ℝ) (ha : ∀ x, x = ev x • a)
    {v : V} (hv : i a v ≠ 0) {s : Set A} (hs : B.bounded s) :
    NormBounded (ev '' s) := by
  let T := Set.image2 (fun x y => i x y) (s ∪ {a}) {v}
  obtain ⟨E, _, _, _, j, hj, _, t, ⟨R, hR⟩, hT⟩ :=
    hD T (hi _ _ (B.union hs (B.singleton a)) (C.singleton v))
  have hw : i a v ∈ T := ⟨a, Or.inr rfl, v, rfl, rfl⟩
  obtain ⟨u, _, hu⟩ := hT hw
  have hu0 : u ≠ 0 := by
    intro he
    exact hv (by simpa [he] using hu.symm)
  refine ⟨R / ‖u‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hza⟩ := hT (show i x v ∈ T from ⟨x, Or.inl hx, v, rfl, rfl⟩)
  have hza' : z = ev x • u := by
    apply hj
    rw [hza, map_smul, hu]
    conv_lhs => rw [ha x]
    simp
  have hbound := hR z hz
  rw [hza', norm_smul] at hbound
  exact (le_div_iff₀ (norm_pos_iff.mpr hu0)).mpr hbound

abbrev Ambient := ↥(lp (fun _ : ℕ => ℝ) 1)

def coordinate (n : ℕ) : Ambient := lp.single 1 n 1

def FinitelySupported : Submodule ℝ Ambient := Submodule.span ℝ (range coordinate)

abbrev Vectors := ↥FinitelySupported

def unitVector (n : ℕ) : Vectors :=
  ⟨coordinate n, Submodule.subset_span (mem_range_self n)⟩

theorem independentUnits : LinearIndependent ℝ unitVector := by
  let ev : Vectors →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun v n => v.val n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp ev
  change LinearIndependent ℝ (fun n : ℕ => Pi.single n (1 : ℝ))
  exact Pi.linearIndependent_single_one ℕ ℝ

/-- Baire applied to the preimages of the finite coordinate spans. -/
theorem banachDiskFinite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (j : E →ₗ[ℝ] Vectors) (hj : Function.Injective j) :
    FiniteDimensional ℝ E := by
  let K (n : ℕ) : Submodule ℝ Ambient :=
    Submodule.span ℝ (coordinate '' (↑(Finset.range n) : Set ℕ))
  have hmono : Monotone K := fun _ _ h =>
    Submodule.span_mono (image_mono (Finset.coe_subset.mpr (Finset.range_subset_range.mpr h)))
  have hcover : (⨆ n, K n) = FinitelySupported := by
    change (⨆ n : ℕ, Submodule.span ℝ (coordinate '' (↑(Finset.range n) : Set ℕ))) =
      Submodule.span ℝ (range coordinate)
    rw [Submodule.iSup_span]
    congr 1
    ext x
    constructor
    · rintro hx
      obtain ⟨n, k, _, rfl⟩ := mem_iUnion.mp hx
      exact mem_range_self k
    · rintro ⟨k, rfl⟩
      exact mem_iUnion.mpr ⟨k + 1, k, by simp, rfl⟩
  let q : E →ₗ[ℝ] Ambient := FinitelySupported.subtype.comp j
  have hq : Function.Injective q := Subtype.val_injective.comp hj
  let P (n : ℕ) : Submodule ℝ E := (K n).comap q
  have hFinite (n : ℕ) : FiniteDimensional ℝ (P n) := by
    letI : FiniteDimensional ℝ (K n) :=
      FiniteDimensional.span_of_finite ℝ ((Finset.range n).finite_toSet.image coordinate)
    exact FiniteDimensional.of_injective
      ((q.comp (P n).subtype).codRestrict (K n) fun x => x.property)
      (fun _ _ h => Subtype.ext (hq (congrArg (fun z : K n => (z : Ambient)) h)))
  have hUnion : (⋃ n : ℕ, (P n : Set E)) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : q x ∈ (⨆ n, K n) := hcover.symm ▸ (j x).property
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed K hmono.directed_le).mp hx
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => by letI := hFinite n; exact (P n).closed_of_finiteDimensional) hUnion
  have htop := (P n).eq_top_of_nonempty_interior' hn
  letI := hFinite n
  exact FiniteDimensional.of_injective
    ((LinearMap.id : E →ₗ[ℝ] E).codRestrict (P n) fun x => htop.symm ▸ Submodule.mem_top)
    (fun _ _ h => congrArg Subtype.val h)

def point : Set (Fin 0 → ℝ) := univ

def pointValue : point := ⟨0, trivial⟩

theorem point_unique (x : point) : x = pointValue := by
  apply Subtype.ext
  funext i
  exact Fin.elim0 i

def scalarEval : ScalarSmooth point →ₗ[ℝ] ℝ where
  toFun f := f.val pointValue
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def scalarOne : ScalarSmooth point :=
  ⟨fun _ => 1, (contDiffOn_const (c := (1 : ℝ))).congr
    (fun x hx => by simp [zeroExtend, hx])⟩

theorem scalar_expand (x : ScalarSmooth point) : x = scalarEval x • scalarOne := by
  apply Subtype.ext
  funext y
  rw [point_unique y]
  change x.val pointValue = x.val pointValue * 1
  exact (mul_one _).symm

theorem vectorConstantMem (v : Vectors) :
    (fun _ : point => v) ∈ VectorSmooth point (normBorn Vectors) := by
  apply Submodule.subset_span
  intro x
  refine ⟨univ, isOpen_univ, mem_univ _, Vectors, inferInstance, inferInstance,
    LinearMap.id, fun _ => v, ?_, contDiffOn_const, ?_⟩
  · intro s hs
    change NormBounded (LinearMap.id '' s)
    simpa using hs
  · intro y _
    rfl

theorem pointEvalInjective :
    Function.Injective (fun f : VectorSmooth point (normBorn Vectors) => f.val pointValue) := by
  intro f g h
  apply Subtype.ext
  funext x
  rw [point_unique x]
  exact h

abbrev PointVectors := ↥(VectorSmooth point (normBorn Vectors))

theorem vectorCounterexample
    (A : VectorBornology (ScalarSmooth point))
    (D : VectorBornology (VectorSmooth point (normBorn Vectors))) :
    ¬ IsCompletedTensor A (normBorn Vectors) D := by
  intro h
  obtain ⟨hD, i, hi, hu⟩ := h
  have hPair : ∃ v, i scalarOne v ≠ 0 := by
    by_contra! hzero
    have hall (a : ScalarSmooth point) (v : Vectors) : i a v = 0 := by
      rw [scalar_expand a]
      simp [hzero]
    let b₀ : ScalarSmooth point →ₗ[ℝ] Vectors →ₗ[ℝ] PointVectors := 0
    obtain ⟨g, hg, huniq⟩ := hu _ D hD b₀ (zeroBoundedBilinear A (normBorn Vectors) D)
    let idMap : PointVectors →ₗ[ℝ] PointVectors := LinearMap.id
    have hId : BoundedLinear D D idMap ∧ ∀ a v, idMap (i a v) = b₀ a v := by
      constructor
      · intro s hs
        simpa [idMap] using hs
      · intro a v
        simpa [idMap, b₀] using hall a v
    have hZero : BoundedLinear D D 0 ∧
        ∀ a v, (0 : PointVectors →ₗ[ℝ] PointVectors) (i a v) = b₀ a v := by
      constructor
      · intro s _
        apply D.mono _ (D.singleton 0)
        rintro _ ⟨x, _, rfl⟩
        simp
      · simp [b₀]
    have he : idMap = (0 : PointVectors →ₗ[ℝ] PointVectors) :=
      (huniq _ hId).trans (huniq _ hZero).symm
    let v := unitVector 0
    let f := (⟨fun _ => v, vectorConstantMem v⟩ : VectorSmooth point (normBorn Vectors))
    have hz : v = 0 := congrArg (fun k => (k f).val pointValue) he
    exact independentUnits.ne_zero (i := 0) hz
  obtain ⟨v, hv⟩ := hPair
  let b : ScalarSmooth point →ₗ[ℝ] Vectors →ₗ[ℝ] Ambient :=
    (LinearMap.lsmul ℝ Ambient).compl₁₂ scalarEval FinitelySupported.subtype
  have hb : BoundedBilinear A (normBorn Vectors) (normBorn Ambient) b := by
    intro s t hs ht
    obtain ⟨R, hR⟩ := scalarBound hi hD scalarEval scalar_expand hv hs
    obtain ⟨S, hS⟩ := ht
    refine ⟨max R 0 * max S 0, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change ‖scalarEval x • (y : Ambient)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul ((hR _ ⟨x, hx, rfl⟩).trans (le_max_left _ _))
      ((hS y hy).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hu Ambient (normBorn Ambient) (normComplete Ambient) b hb
  let p := i scalarOne
  have hp : Function.Injective p := by
    intro x y hxy
    apply Subtype.ext
    have hx := hg scalarOne x
    have hy := hg scalarOne y
    change g (p x) = (1 : ℝ) • (x : Ambient) at hx
    change g (p y) = (1 : ℝ) • (y : Ambient) at hy
    rw [hxy, one_smul] at hx
    rw [one_smul] at hy
    exact hx.symm.trans hy
  -- The unit ball of Vectors must land in a single Banach disk.
  let S : Set Vectors := {x | ‖x‖ ≤ 1}
  have hS : (normBorn Vectors).bounded S := ⟨1, fun _ hx => hx⟩
  have hImage : D.bounded (p '' S) := by
    apply D.mono _ (hi _ _ (A.singleton scalarOne) hS)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨scalarOne, rfl, x, hx, rfl⟩
  obtain ⟨E, _, _, _, j, hj, _, t, _, hjt⟩ := hD _ hImage
  have hRange (x : Vectors) : p x ∈ LinearMap.range j := by
    by_cases h0 : x = 0
    · simp [h0]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
    have hx : ‖x‖⁻¹ • x ∈ S := by
      change ‖‖x‖⁻¹ • x‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    obtain ⟨z, _, hz⟩ := hjt ⟨_, hx, rfl⟩
    refine ⟨‖x‖ • z, ?_⟩
    rw [map_smul, hz, ← map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  let ev : VectorSmooth point (normBorn Vectors) →ₗ[ℝ] Vectors :=
    { toFun := fun f => f.val pointValue
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI : FiniteDimensional ℝ E := banachDiskFinite (ev.comp j) (pointEvalInjective.comp hj)
  let lift := (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp
    (p.codRestrict (LinearMap.range j) hRange)
  have hlift : Function.Injective lift :=
    (LinearEquiv.ofInjective j hj).symm.injective.comp (fun _ _ h => hp (congrArg Subtype.val h))
  letI : FiniteDimensional ℝ Vectors := FiniteDimensional.of_injective lift hlift
  exact Module.Finite.not_linearIndependent_of_infinite unitVector independentUnits

end
end OMA.P_mo_301748

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301748.main) := by
  intro h
  open OMA.P_mo_301748 in
  obtain ⟨A, D, ht⟩ := h 0 point isOpen_univ Vectors (normBorn Vectors) (normSeparated Vectors)
  open OMA.P_mo_301748 in
  exact vectorCounterexample A D ht
