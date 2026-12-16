import OMAStatements.S_mo_365773

namespace OMA.P_mo_365773

open OMA.S_mo_365773
open Set Filter
open scoped Topology BigOperators

private noncomputable def weight {n : ℕ} (b : Fin n → K) (d : Fin n →₀ ℕ) : K :=
  d.prod (fun i m => b i ^ m)

private theorem weight_add {n : ℕ} (b : Fin n → K) (d e : Fin n →₀ ℕ) :
    weight b (d + e) = weight b d * weight b e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ m k => pow_add _ m k)

private theorem eval_summable {n : ℕ} {b : Fin n → K} (hb : ∀ i, ‖b i‖ ≤ 1)
    (f : Tate n) :
    Summable (fun d => MvPowerSeries.coeff d f.1 * weight b d) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hf : Tendsto (fun d => ‖MvPowerSeries.coeff d f.1‖) cofinite (𝓝 0) := by
    have h : MvPowerSeries.IsRestricted (fun _ : Fin n => (1 : ℝ)) f.1 := f.2
    simpa [MvPowerSeries.IsRestricted, Finsupp.prod] using h
  refine tendsto_const_nhds.squeeze hf (fun _ => norm_nonneg _) (fun d => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simp only [weight, Finsupp.prod, norm_prod, norm_pow]
  exact Finset.prod_le_one (fun _ _ => pow_nonneg (norm_nonneg _) _)
    (fun i _ => pow_le_one₀ (norm_nonneg _) (hb i))

private noncomputable def evalValue {n : ℕ} (b : Fin n → K) (f : Tate n) : K :=
  ∑' d, MvPowerSeries.coeff d f.1 * weight b d

set_option maxHeartbeats 1000000 in
private theorem eval_mul {n : ℕ} {b : Fin n → K} (hb : ∀ i, ‖b i‖ ≤ 1)
    (f g : Tate n) : evalValue b (f * g) = evalValue b f * evalValue b g := by
  letI : NonarchimedeanRing K :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  have hf := eval_summable hb f
  have hg := eval_summable hb g
  calc
    evalValue b (f * g) =
        ∑' d : Fin n →₀ ℕ, ∑ m ∈ Finset.HasAntidiagonal.antidiagonal d,
          (MvPowerSeries.coeff m.1 f.1 * weight b m.1) *
            (MvPowerSeries.coeff m.2 g.1 * weight b m.2) := by
      unfold evalValue
      apply tsum_congr
      intro d
      rw [Subalgebra.coe_mul, MvPowerSeries.coeff_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      have hd := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
      rw [← hd, weight_add]
      ring
    _ = evalValue b f * evalValue b g :=
      (hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg (hf.mul_of_nonarchimedean hg)).symm

private noncomputable def evalTate {n : ℕ} (b : Fin n → K) (hb : ∀ i, ‖b i‖ ≤ 1) :
    Tate n →ₐ[K] K where
  toFun := evalValue b
  map_zero' := by simp [evalValue]
  map_one' := by
    rw [evalValue, tsum_eq_single (0 : Fin n →₀ ℕ)]
    · simp [weight, MvPowerSeries.coeff_one]
    · intro d hd
      simp [MvPowerSeries.coeff_one, hd]
  map_add' f g := by
    simp only [evalValue, Subalgebra.coe_add, map_add, add_mul]
    exact (eval_summable hb f).tsum_add (eval_summable hb g)
  map_mul' := eval_mul hb
  commutes' a := by
    change (∑' d : Fin n →₀ ℕ, MvPowerSeries.coeff d (MvPowerSeries.C a) * weight b d) = a
    rw [tsum_eq_single (0 : Fin n →₀ ℕ)]
    · simp [weight, MvPowerSeries.coeff_C]
    · intro d hd
      simp [MvPowerSeries.coeff_C, hd]

private noncomputable def variableSeries (i : Point) : Tate 3 :=
  ⟨MvPowerSeries.X i, by
    rw [MvPowerSeries.X_def]
    exact MvPowerSeries.isRestricted_monomial _ _ _⟩

private theorem eval_variable (b : Point → K) (hb : ∀ i, ‖b i‖ ≤ 1) (i : Point) :
    evalTate b hb (variableSeries i) = b i := by
  change (∑' d, MvPowerSeries.coeff d (MvPowerSeries.X i) * weight b d) = b i
  rw [MvPowerSeries.X_def, tsum_eq_single (Finsupp.single i 1)]
  · simp [weight, Finsupp.prod_single_index]
  · intro d hd
    simp [MvPowerSeries.coeff_monomial, hd]

private noncomputable def coordinate {ι : Type*} [DecidableEq ι] (i : ι) (j : ι) : K :=
  if j = i then 1 else 0

private theorem coord_norm (i j : Point) : ‖coordinate i j‖ ≤ 1 := by
  by_cases h : j = i <;> simp [coordinate, h]

private theorem affinoid_algebra (U : Open) : AffinoidAlgebra U := by
  classical
  let q : Tate 3 →ₐ[K] Sections U :=
    AlgHom.pi fun x : U => evalTate (coordinate x.1) (coord_norm x.1)
  refine ⟨3, q, fun g => ⟨∑ i ∈ Finset.univ.filter (fun i => i ∈ U),
    (algebraMap K (Tate 3) (if h : i ∈ U then g ⟨i, h⟩ else 0)) * variableSeries i, ?_⟩⟩
  funext x
  simp only [map_sum, Finset.sum_apply, map_mul, AlgHom.commutes, Pi.mul_apply]
  change (∑ i ∈ Finset.univ.filter (fun i => i ∈ U),
    (if h : i ∈ U then g ⟨i, h⟩ else 0) *
      evalTate (coordinate x.1) (coord_norm x.1) (variableSeries i)) = g x
  simp only [eval_variable]
  rw [Finset.sum_eq_single x.1]
  · simp [coordinate, x.2]
  · intro i _ hi
    simp [coordinate, hi]
  · simp [x.2]

private theorem eval_maximal (U : Open) (x : U) : (EvalIdeal U x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨fun _ => a, rfl⟩)

private theorem mem_evalIdeal {U : Open} {x : U} {f : Sections U} :
    f ∈ EvalIdeal U x ↔ f x = 0 := RingHom.mem_ker

private theorem rational_model (U : Open) : RationalModel U := by
  classical
  let e : Point → K := fun x => if x ∈ U then 1 else 0
  let q : (Point → K) →ₐ[K] Sections U :=
    AlgHom.pi fun x : U => Pi.evalAlgHom K (fun _ : Point => K) x.1
  refine ⟨e, ?_, ?_, q, fun _ _ => rfl, ?_, ?_⟩
  · funext x
    by_cases hx : x ∈ U <;> simp [e, hx, Pi.mul_apply]
  · ext x
    change x ∈ U ↔ ‖(1 - e) x‖ ≤ ‖e x‖
    by_cases hx : x ∈ U <;> simp [e, hx, Pi.sub_apply]
  · intro g
    refine ⟨fun x => if h : x ∈ U then g ⟨x, h⟩ else 0, ?_⟩
    funext x
    change (if h : x.1 ∈ U then g ⟨x.1, h⟩ else 0) = g x
    simp [x.2]
  · ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change (fun x : U => f x.1) = 0 ↔ (1 - e) ∣ f
    rw [funext_iff]
    constructor
    · intro h
      refine ⟨f, ?_⟩
      funext x
      by_cases hx : x ∈ U
      · simpa [Pi.mul_apply, Pi.sub_apply, e, hx] using (h ⟨x, hx⟩)
      · simp [Pi.mul_apply, Pi.sub_apply, e, hx]
    · rintro ⟨g, rfl⟩ x
      simp [Pi.mul_apply, Pi.sub_apply, e, x.2]

private theorem split_model : HasSplitAffinoidModel := by
  classical
  intro U
  refine ⟨affinoid_algebra U, rational_model U, ?_, ?_⟩
  · intro x y h
    by_contra hxy
    have hmem : coordinate x ∈ EvalIdeal U y :=
      mem_evalIdeal.mpr (by simp [coordinate, Ne.symm hxy])
    rw [← h] at hmem
    simpa [coordinate] using mem_evalIdeal.mp hmem
  · intro I
    constructor
    · intro hI
      have hex : ∃ x : U, coordinate x ∉ I := by
        by_contra! h
        letI : Fintype U := Fintype.ofFinite U
        have hsum : (∑ x : U, coordinate x) = (1 : Sections U) := by
          funext y
          simp [Finset.sum_apply, coordinate]
        exact hI.ne_top (I.eq_top_iff_one.mpr (hsum ▸ I.sum_mem (fun x _ => h x)))
      obtain ⟨x, hx⟩ := hex
      refine ⟨x, (eval_maximal U x).eq_of_le hI.ne_top ?_⟩
      intro f hf
      have hzero : f * coordinate x = 0 := by
        funext y
        by_cases h : y = x
        · subst y
          simp [Pi.mul_apply, mem_evalIdeal.mp hf]
        · simp [Pi.mul_apply, coordinate, h]
      exact (hI.isPrime.mem_or_mem_of_mul_eq_zero hzero).resolve_right hx
    · rintro ⟨x, rfl⟩
      exact eval_maximal U x

private theorem cover_mem {U : Open} {C : Family} (h : IsCover U C) {x : Point} :
    x ∈ U ↔ ∃ V ∈ C, x ∈ V := by
  rw [← h]
  exact mem_sUnion

private theorem cover_subset {U : Open} {C : Family} (h : IsCover U C) {V : Open}
    (hV : V ∈ C) : V ⊆ U :=
  fun _ hx => (cover_mem h).2 ⟨V, hV, hx⟩

private theorem restricted_iff {U : Open} {C : Family} :
    Restricted U C ↔ IsCover U C ∧ (C = {U} ∨ ∀ V ∈ C, V.Subsingleton) := by
  constructor
  · rintro ⟨hc, ht | hr⟩
    · exact ⟨hc, Or.inl ht⟩
    · refine ⟨hc, Or.inr fun V hV => ?_⟩
      obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, hs⟩ := hr V hV
      exact subsingleton_of_subset_singleton (hs.trans inter_subset_left)
  · rintro ⟨hc, ht | hs⟩
    · exact ⟨hc, Or.inl ht⟩
    · refine ⟨hc, Or.inr fun V hV => ?_⟩
      have hVU := cover_subset hc hV
      by_cases h : V.Nonempty
      · obtain ⟨x, hx⟩ := h
        refine ⟨{x} ∩ U, ⟨{x}, ⟨x, rfl⟩, rfl⟩, fun y hy => ⟨?_, hVU hy⟩⟩
        exact mem_singleton_iff.mpr (hs V hV hy hx)
      · refine ⟨{0} ∩ U, ⟨{0}, ⟨0, rfl⟩, rfl⟩, ?_⟩
        exact fun y hy => (h ⟨y, hy⟩).elim

private theorem restricted_topology : IsGTopology Restricted where
  covers _ _ h := h.1
  trivial U := ⟨by simp [IsCover], Or.inl rfl⟩
  pullback := by
    intro U V C hVU hC
    obtain ⟨hc, ht | hs⟩ := restricted_iff.mp hC
    · subst C
      have h : U ∩ V = V := inter_eq_right.mpr hVU
      simpa [On, h] using (show Restricted V {V} from ⟨by simp [IsCover], Or.inl rfl⟩)
    · refine restricted_iff.mpr ⟨?_, Or.inr ?_⟩
      · ext x
        constructor
        · rintro ⟨_, ⟨W, hWC, rfl⟩, hx⟩
          exact hx.2
        · intro hx
          obtain ⟨W, hWC, hxW⟩ := (cover_mem hc).1 (hVU hx)
          exact ⟨W ∩ V, ⟨W, hWC, rfl⟩, hxW, hx⟩
      · rintro _ ⟨W, hWC, rfl⟩
        exact (hs W hWC).anti inter_subset_left
  transitive := by
    intro U C D hC hD
    obtain ⟨hc, ht | hs⟩ := restricted_iff.mp hC
    · let V : C := ⟨U, ht.symm ▸ mem_singleton U⟩
      have hEq : (⋃ W : C, D W) = D V := by
        ext W
        rw [mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          have he : i = V := by
            apply Subtype.ext
            have hm : i.1 ∈ ({U} : Family) :=
              Eq.mp (congrArg (fun A : Family => i.1 ∈ A) ht) i.2
            exact mem_singleton_iff.mp hm
          exact he ▸ hi
        · exact fun h => ⟨V, h⟩
      rw [hEq]
      exact hD V
    · refine restricted_iff.mpr ⟨?_, Or.inr ?_⟩
      · ext x
        constructor
        · rintro ⟨W, hW, hx⟩
          obtain ⟨V, hWV⟩ := mem_iUnion.mp hW
          exact cover_subset hc V.2 (cover_subset (hD V).1 hWV hx)
        · intro hx
          obtain ⟨V, hVC, hxV⟩ := (cover_mem hc).mp hx
          obtain ⟨W, hW, hxW⟩ := (cover_mem (hD ⟨V, hVC⟩).1).mp hxV
          exact ⟨W, mem_iUnion.mpr ⟨⟨V, hVC⟩, hW⟩, hxW⟩
      · intro W hW
        obtain ⟨V, hWV⟩ := mem_iUnion.mp hW
        exact (hs V.1 V.2).anti (cover_subset (hD V).1 hWV)

private theorem restricted_sheaf : IsSheaf Restricted := by
  classical
  intro U C hC f hf
  have hsel (x : U) : ∃ V : C, x.1 ∈ V.1 := by
    obtain ⟨V, hV, hx⟩ := (cover_mem hC.1).mp x.2
    exact ⟨⟨V, hV⟩, hx⟩
  choose V hV using hsel
  let g : Sections U := fun x => f (V x) ⟨x.1, hV x⟩
  have hg (W : C) (x : Point) (hxW : x ∈ W.1) (hxU : x ∈ U) :
      g ⟨x, hxU⟩ = f W ⟨x, hxW⟩ :=
    hf (V ⟨x, hxU⟩) W x (hV ⟨x, hxU⟩) hxW
  refine ⟨g, hg, fun k hk => ?_⟩
  funext x
  exact hk (V x) x.1 (hV x) x.2

private theorem atlas_admissible : Restricted univ SingletonAtlas := by
  refine restricted_iff.mpr ⟨?_, Or.inr ?_⟩
  · ext x
    simp only [mem_univ, iff_true]
    exact ⟨{x}, ⟨x, rfl⟩, mem_singleton x⟩
  · rintro _ ⟨x, rfl⟩
    exact subsingleton_singleton

private theorem strong_atlas : HasStrongAffinoidAtlas Restricted := by
  refine ⟨atlas_admissible, fun x => ⟨affinoid_algebra {x}, ?_⟩⟩
  intro U hU C
  exact ⟨fun h => h.1, fun hc =>
    restricted_iff.mpr ⟨hc, Or.inr fun V hV =>
      subsingleton_of_subset_singleton ((cover_subset hc hV).trans hU)⟩⟩

private theorem fails_G2 : ¬ G2 Restricted := by
  intro hG2
  let L : Open := {0, 1}
  let R : Open := {1, 2}
  let C : Family := {L, R}
  have hc : IsCover univ C := by
    ext x
    simp only [mem_univ, iff_true]
    fin_cases x
    · exact ⟨L, by simp [C], by simp [L]⟩
    · exact ⟨L, by simp [C], by simp [L]⟩
    · exact ⟨R, by simp [C], by simp [R]⟩
  have hr : Refines SingletonAtlas C := by
    rintro _ ⟨x, rfl⟩
    fin_cases x
    · exact ⟨L, by simp [C], by simp [L]⟩
    · exact ⟨L, by simp [C], by simp [L]⟩
    · exact ⟨R, by simp [C], by simp [R]⟩
  have ht := restricted_iff.mp ((hG2 univ C hc).mpr ⟨_, atlas_admissible, hr⟩)
  have hLC : L ∈ C := by simp [C]
  rcases ht.2 with ht | hs
  · rw [ht, mem_singleton_iff] at hLC
    have hmem : (2 : Point) ∈ L := hLC.symm ▸ mem_univ _
    simpa [L] using hmem
  · have he : (0 : Point) = 1 := hs L hLC (by simp [L]) (by simp [L])
    exact (by decide : (0 : Point) ≠ 1) he

end OMA.P_mo_365773

theorem OMA.solution : type_of% @OMA.S_mo_365773.main :=
  ⟨OMA.P_mo_365773.split_model, OMA.P_mo_365773.restricted_topology,
   OMA.P_mo_365773.restricted_sheaf, OMA.P_mo_365773.strong_atlas, OMA.P_mo_365773.fails_G2⟩
