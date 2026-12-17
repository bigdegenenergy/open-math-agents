import OMAStatements.S_mo_316622

open OMA.S_mo_316622
open Set Filter unitInterval
open scoped Polynomial

namespace OMA.P_mo_316622

noncomputable section

private def lineHomeomorph : ComplexPoint ℂ[X] ≃ₜ ℂ where
  toFun p := p Polynomial.X
  invFun z := Polynomial.aeval z
  left_inv p := Polynomial.algHom_ext (by simp)
  right_inv z := Polynomial.aeval_X z
  continuous_toFun := (continuous_apply Polynomial.X).comp
    (show Continuous (fun (p : ComplexPoint ℂ[X]) (f : ℂ[X]) => p f) from
      continuous_induced_dom)
  continuous_invFun := continuous_induced_rng.2
    (continuous_pi_iff.mpr fun f : ℂ[X] => f.continuous_aeval)

private def lineSet (U : Set (PrimeSpectrum ℂ[X])) : Set ℂ :=
  {z | schemePoint (Polynomial.aeval z) ∈ U}

private theorem isOpen_lineSet {U : Set (PrimeSpectrum ℂ[X])} (hU : IsOpen U) :
    IsOpen (lineSet U) := by
  obtain ⟨fs, hfs⟩ := (PrimeSpectrum.isOpen_iff U).mp hU
  have hm (z : ℂ) : schemePoint (Polynomial.aeval z) ∈ Uᶜ ↔
      ∀ f : fs, Polynomial.aeval z f.1 = 0 := by
    rw [hfs, PrimeSpectrum.mem_zeroLocus]
    simp [Set.subset_def, schemePoint, Subtype.forall, RingHom.mem_ker]
  have hset : lineSet U = (⋂ f : fs, {z : ℂ | Polynomial.aeval z f.1 = 0})ᶜ := by
    ext z
    simp only [lineSet, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter]
    rw [← hm]
    simp
  rw [hset]
  exact (isClosed_iInter fun f : fs => isClosed_eq f.1.continuous_aeval continuous_const).isOpen_compl

private def lineOpenHomeomorph (U : Set (PrimeSpectrum ℂ[X])) :
    OpenPoint U ≃ₜ lineSet U :=
  lineHomeomorph.subtype fun p => by
    change schemePoint p ∈ U ↔ schemePoint (Polynomial.aeval (p Polynomial.X)) ∈ U
    have hp : (Polynomial.aeval (p Polynomial.X) : ℂ[X] →ₐ[ℂ] ℂ) = p :=
      Polynomial.algHom_ext (by simp)
    rw [hp]

/-- Close loops in an open subset of the plane have a straight-line homotopy. -/
private theorem countable_fundamentalGroup {T : Type*} [TopologicalSpace T]
    {s : Set ℂ} (e : T ≃ₜ s) (hs : IsOpen s) (x : T) :
    Countable (FundamentalGroup T x) := by
  let coord : T → ℂ := fun y => (e y).1
  have hc : Continuous coord := continuous_subtype_val.comp e.continuous
  let asMap : Path x x → C(I, ℂ) := fun p => ⟨coord ∘ p, hc.comp p.continuous⟩
  letI : TopologicalSpace (Path x x) := TopologicalSpace.induced asMap inferInstance
  letI : SecondCountableTopology (Path x x) :=
    TopologicalSpace.secondCountableTopology_induced _ _ asMap
  have ha : Continuous asMap := continuous_induced_dom
  let cl : Path x x → FundamentalGroup T x := Path.Homotopic.Quotient.mk
  have hcl : Function.Surjective cl := Path.Homotopic.Quotient.mk_surjective
  refine Pairwise.countable_of_isOpen_disjoint (s := fun g => cl ⁻¹' {g}) ?_ ?_ ?_
  · intro g g' hgg'
    exact Set.disjoint_left.mpr fun _ hp hq =>
      hgg' ((Set.mem_singleton_iff.mp hp).symm.trans (Set.mem_singleton_iff.mp hq))
  · intro g
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    obtain ⟨r, hr, hsub⟩ := (isCompact_range (asMap p).continuous).exists_thickening_subset_open
      hs (by rintro _ ⟨t, rfl⟩; exact (e (p t)).2)
    have hball : asMap ⁻¹' Metric.ball (asMap p) r ∈ nhds p :=
      (Metric.isOpen_ball.preimage ha).mem_nhds (Metric.mem_ball_self hr)
    refine Filter.mem_of_superset hball fun q hq => ?_
    have hd (t : I) : dist (coord (q t)) (coord (p t)) < r :=
      (ContinuousMap.dist_apply_le_dist t).trans_lt (Metric.mem_ball.mp hq)
    let f : I × I → ℂ := fun t =>
      AffineMap.lineMap (coord (p t.2)) (coord (q t.2)) (t.1 : ℝ)
    have hf : Continuous f := by
      dsimp only [f, AffineMap.lineMap_apply_module']
      fun_prop
    have hfs (t : I × I) : f t ∈ s := by
      apply hsub
      refine Metric.mem_thickening_iff.mpr ⟨coord (p t.2), ⟨t.2, rfl⟩, ?_⟩
      change dist (AffineMap.lineMap (coord (p t.2)) (coord (q t.2)) (t.1 : ℝ))
        (coord (p t.2)) < r
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg _)]
      exact (mul_le_of_le_one_left dist_nonneg (unitInterval.le_one _)).trans_lt
        (by rw [dist_comm]; exact hd _)
    have H : p.Homotopy q :=
      { toFun := fun t => e.symm ⟨f t, hfs t⟩
        continuous_toFun := e.symm.continuous.comp (hf.subtype_mk hfs)
        map_zero_left := fun t => by
          apply e.injective
          apply Subtype.ext
          simp [f, coord]
        map_one_left := fun t => by
          apply e.injective
          apply Subtype.ext
          simp [f, coord]
        prop' := by
          intro t v hv
          have hv' : v = 0 ∨ v = 1 := by simpa using hv
          rcases hv' with rfl | rfl <;>
            apply e.injective <;> apply Subtype.ext <;> simp [f, coord] }
    have heq : cl p = cl q := Path.Homotopic.Quotient.eq.mpr ⟨H⟩
    exact heq.symm.trans hp
  · intro g
    obtain ⟨p, hp⟩ := hcl g
    exact ⟨p, hp⟩

private theorem intDegree_pow {y : RatFunc ℂ} (hy : y ≠ 0) (n : ℕ) :
    RatFunc.intDegree (y ^ n) = (n : ℤ) * RatFunc.intDegree y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hy) hy, ih,
        Nat.cast_succ, add_mul, one_mul]

/-- A countable compact Hausdorff group has an open singleton, and hence is finite. -/
private theorem finite_of_countable_compact_group (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Countable G] : Finite G := by
  obtain ⟨g, hg⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun g : G => ({g} : Set G)) (fun _ => isClosed_singleton) (by ext; simp)
  obtain ⟨y, hy⟩ := hg
  have hyg := Set.mem_singleton_iff.mp (interior_subset hy : y ∈ ({g} : Set G))
  have hgi : g ∈ interior ({g} : Set G) := hyg ▸ hy
  have hgo : IsOpen ({g} : Set G) := by
    rw [← Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hgi)]
    exact isOpen_interior
  letI : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one
    (by simpa using (Homeomorph.mulLeft g⁻¹).isOpenMap _ hgo)
  exact finite_of_compact_of_discrete

/-- The norm of a root of the coordinate function rules out a finite algebraic closure. -/
private theorem not_countable_galois_line :
    ¬ Countable (Field.absoluteGaloisGroup (FractionRing ℂ[X])) := by
  let K := FractionRing ℂ[X]
  let L := AlgebraicClosure K
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : IsGalois K L := ⟨⟩
  change ¬ Countable (L ≃ₐ[K] L)
  intro h
  letI : T2Space (L ≃ₐ[K] L) := krullTopology_t2
  letI : Finite (L ≃ₐ[K] L) := finite_of_countable_compact_group _
  letI : FiniteDimensional K L := IsGalois.finiteDimensional_of_finite K L
  let d := Module.finrank K L
  have hd : 0 < d := Module.finrank_pos
  let t : K := algebraMap ℂ[X] K Polynomial.X
  let equiv : K ≃ₐ[ℂ[X]] RatFunc ℂ := FractionRing.algEquiv ℂ[X] (RatFunc ℂ)
  have ht : equiv t = RatFunc.X := (equiv.commutes Polynomial.X).trans RatFunc.algebraMap_X
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L t) (Nat.succ_pos d)
  have hn : (Algebra.norm K z) ^ (d + 1) = t ^ d := by
    simpa only [map_pow, Algebra.norm_algebraMap, d] using congrArg (Algebra.norm K) hz
  let y := equiv (Algebra.norm K z)
  have hy : y ^ (d + 1) = (RatFunc.X : RatFunc ℂ) ^ d := by
    simpa only [map_pow, ht, y] using congrArg equiv hn
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hy
    exact pow_ne_zero _ RatFunc.X_ne_zero hy.symm
  have hdeg := congrArg RatFunc.intDegree hy
  simp only [intDegree_pow hy0, intDegree_pow RatFunc.X_ne_zero, RatFunc.intDegree_X,
    Nat.cast_add, Nat.cast_one, mul_one] at hdeg
  have hdiv : ((d : ℤ) + 1) ∣ (d : ℤ) := ⟨RatFunc.intDegree y, hdeg.symm⟩
  have hle := Int.le_of_dvd (by exact_mod_cast hd) hdiv
  omega

end

end OMA.P_mo_316622

open OMA.P_mo_316622

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316622.main) := by
  intro h
  obtain ⟨U, hU, _, p, _, ⟨iso⟩, _⟩ :=
    h (Polynomial ℂ) Set.univ isOpen_univ Set.univ_nonempty
  letI : Countable (FundamentalGroup (OpenPoint U) p) :=
    countable_fundamentalGroup (lineOpenHomeomorph U) (isOpen_lineSet hU) p
  exact not_countable_galois_line iso.symm.injective.countable
