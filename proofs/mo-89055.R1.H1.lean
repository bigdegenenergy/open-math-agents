import OMAReductions.R_mo_89055_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_89055
open scoped BigOperators

namespace OMA.ZeroDimTriangulations

private theorem discrete_of_zero_charts {X : Type} [TopologicalSpace X]
    (h : IsLocallyEuclidean 0 X) : DiscreteTopology X := by
  haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by
    apply WithLp.ofLp_injective
    funext i
    exact Fin.elim0 i⟩
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨U, hU, hx, ⟨e⟩⟩ := h x
  have hUx : U = {x} := by
    ext y
    constructor
    · intro hy
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val
        (e.injective (Subsingleton.elim (e ⟨y, hy⟩) (e ⟨x, hx⟩))))
    · rintro (rfl : y = x)
      exact hx
  exact hUx ▸ hU

private def vertexCoords {v : ℕ} (i : Fin v) : Fin v → ℝ :=
  fun j => if j = i then 1 else 0

private theorem vertexCoords_injective {v : ℕ} :
    Function.Injective (@vertexCoords v) := by
  intro i j hij
  by_contra hne
  have h := congrFun hij i
  simp [vertexCoords, hne] at h

-- All points of a face, with arbitrary nonnegative barycentric coordinates.
private def facePoints {v : ℕ} (s : Finset (Fin v)) : Set (Fin v → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, i ∉ s → x i = 0}

private theorem vertexCoords_mem {v : ℕ} {s : Finset (Fin v)} {i : Fin v} (hi : i ∈ s) :
    vertexCoords i ∈ facePoints s := by
  refine ⟨fun j => ?_, by simp [vertexCoords], fun j hj => ?_⟩
  · by_cases h : j = i <;> simp [vertexCoords, h]
  · have h : j ≠ i := fun he => hj (he.symm ▸ hi)
    simp [vertexCoords, h]

private theorem convex_facePoints {v : ℕ} (s : Finset (Fin v)) : Convex ℝ (facePoints s) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hx₁, hxs⟩ := hx
  obtain ⟨hy₀, hy₁, hys⟩ := hy
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · change 0 ≤ a * x i + b * y i
    exact add_nonneg (mul_nonneg ha (hx₀ i)) (mul_nonneg hb (hy₀ i))
  · change (∑ i, (a * x i + b * y i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx₁, hy₁,
      mul_one, mul_one, hab]
  · change a * x i + b * y i = 0
    simp [hxs i hi, hys i hi]

private theorem face_vertices_eq {v : ℕ} {K : Faces v} [DiscreteTopology (Realization K)]
    {s : Finset (Fin v)} (hs : s ∈ K) {i j : Fin v} (hi : i ∈ s) (hj : j ∈ s) : i = j := by
  have hpre : PreconnectedSpace (facePoints s) :=
    Subtype.preconnectedSpace (convex_facePoints s).isPreconnected
  let f : facePoints s → Realization K :=
    fun x => ⟨x.val, x.property.1, x.property.2.1, s, hs, x.property.2.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hr := (isPreconnected_range hf).subsingleton
  have he := hr (Set.mem_range_self (⟨vertexCoords i, vertexCoords_mem hi⟩ : facePoints s))
    (Set.mem_range_self (⟨vertexCoords j, vertexCoords_mem hj⟩ : facePoints s))
  exact vertexCoords_injective (congrArg Subtype.val he)

private theorem faces_of_discrete {v : ℕ} {K : Faces v} (hK : IsSimplicialComplex K)
    [DiscreteTopology (Realization K)] (s : Finset (Fin v)) :
    s ∈ K ↔ s = ∅ ∨ ∃ i, s = {i} := by
  constructor
  · intro hs
    by_cases hn : s.Nonempty
    · obtain ⟨i, hi⟩ := hn
      refine Or.inr ⟨i, Finset.ext fun j => ?_⟩
      rw [Finset.mem_singleton]
      exact ⟨fun hj => face_vertices_eq hs hj hi, fun h => h.symm ▸ hi⟩
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn)
  · rintro (rfl | ⟨i, rfl⟩)
    · exact hK.1
    · exact hK.2.2 i

private theorem card_zero_faces {v : ℕ} {K : Faces v} (hK : IsSimplicialComplex K) :
    topSimplexCount K 0 = v := by
  let f : Fin v → {s : Finset (Fin v) // s ∈ K ∧ s.card = 1} :=
    fun i => ⟨{i}, hK.2.2 i, Finset.card_singleton i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact Finset.singleton_injective (congrArg Subtype.val hij)
    · intro s
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property.2
      exact ⟨i, Subtype.ext hi.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp)

private theorem card_discrete_realization {v : ℕ} {K : Faces v} (hK : IsSimplicialComplex K)
    [DiscreteTopology (Realization K)] : Nat.card (Realization K) = v := by
  let f : Fin v → Realization K := fun i =>
    let h := vertexCoords_mem (Finset.mem_singleton_self i)
    ⟨vertexCoords i, h.1, h.2.1, {i}, hK.2.2 i, h.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact vertexCoords_injective (congrArg Subtype.val hij)
    · intro x
      obtain ⟨_, hsum, s, hs, hz⟩ := x.property
      obtain rfl | ⟨i, rfl⟩ := (faces_of_discrete hK s).mp hs
      · have hall : ∀ j, x.val j = 0 := fun j => hz j (by simp)
        simp [hall] at hsum
      · have hzero (j : Fin v) (hj : j ≠ i) : x.val j = 0 := hz j (by simpa using hj)
        have hsum' : (∑ j, x.val j) = x.val i :=
          Finset.sum_eq_single i (fun j _ hji => hzero j hji) (by simp)
        refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
        by_cases hji : j = i
        · subst j
          simp [f, vertexCoords, ← hsum', hsum]
        · simp [f, vertexCoords, hji, hzero j hji]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp)

private abbrev Classes {v₀ : ℕ} (K₀ : Faces v₀) (N v : ℕ) :=
  Quot (fun K L : Triangulations K₀ 0 N v => IsCombinatoriallyIsomorphic K.val L.val)

private theorem vertices_of_triangulation {v₀ N v : ℕ} {K₀ : Faces v₀}
    (hK₀ : IsSimplicialComplex K₀) [DiscreteTopology (Realization K₀)]
    (K : Triangulations K₀ 0 N v) : v = N ∧ v = v₀ := by
  obtain ⟨e⟩ := K.property.2.2
  have hdisc := e.discreteTopology_iff.mpr (inferInstance : DiscreteTopology (Realization K₀))
  refine ⟨(card_zero_faces K.property.1).symm.trans K.property.2.1, ?_⟩
  calc
    v = Nat.card (Realization K.val) := (card_discrete_realization K.property.1).symm
    _ = Nat.card (Realization K₀) := Nat.card_congr e.toEquiv
    _ = v₀ := card_discrete_realization hK₀

private theorem classes_empty {v₀ N v : ℕ} {K₀ : Faces v₀} (hK₀ : IsSimplicialComplex K₀)
    [DiscreteTopology (Realization K₀)] (h : ¬ (v = N ∧ v = v₀)) :
    Nat.card (Classes K₀ N v) = 0 := by
  have hempty : IsEmpty (Classes K₀ N v) := ⟨fun q => by
    induction q using Quot.ind with
    | mk K => exact h (vertices_of_triangulation hK₀ K)⟩
  exact Nat.card_of_isEmpty

private theorem classes_one {v₀ : ℕ} {K₀ : Faces v₀} (hK₀ : IsSimplicialComplex K₀)
    [DiscreteTopology (Realization K₀)] : Nat.card (Classes K₀ v₀ v₀) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro q r
    induction q using Quot.ind with
    | mk K =>
      induction r using Quot.ind with
      | mk L =>
        obtain ⟨eK⟩ := K.property.2.2
        obtain ⟨eL⟩ := L.property.2.2
        have hdiscK := eK.discreteTopology_iff.mpr (inferInstance : DiscreteTopology (Realization K₀))
        have hdiscL := eL.discreteTopology_iff.mpr (inferInstance : DiscreteTopology (Realization K₀))
        apply Quot.sound
        refine ⟨Equiv.refl _, fun s => ?_⟩
        simpa using (faces_of_discrete K.property.1 s).trans (faces_of_discrete L.property.1 s).symm
  · exact ⟨Quot.mk _ ⟨K₀, hK₀, card_zero_faces hK₀, ⟨Homeomorph.refl _⟩⟩⟩

end OMA.ZeroDimTriangulations

open OMA.ZeroDimTriangulations

theorem OMA.solution : OMA.R_mo_89055_R1.H1 := by
  intro v₀ K₀ hK₀ hloc N
  have hdisc := discrete_of_zero_charts hloc
  simp only [count, Nat.zero_add, Nat.one_mul]
  change (∑ v ∈ Finset.range (N + 1), Nat.card (Classes K₀ N v)) = _
  by_cases hN : N = v₀
  · subst N
    rw [if_pos rfl, Finset.sum_eq_single_of_mem v₀ (by simp)]
    · exact classes_one hK₀
    · intro v _ hv
      exact classes_empty hK₀ (fun h => hv h.1)
  · rw [if_neg hN]
    exact Finset.sum_eq_zero (fun v _ => classes_empty hK₀ (fun h => hN (h.1.symm.trans h.2)))
