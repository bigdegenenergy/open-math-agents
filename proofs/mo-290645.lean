import OMAStatements.S_mo_290645

open OMA.S_mo_290645
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped BigOperators NNReal InnerProductSpace

namespace OMA.P_mo_290645

lemma herm {n : ℕ} (u : Fin n → Fin n → ℝ) : (mat n u).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, mat]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst j; simp
  · simp [h, not_lt_of_ge h.le]

lemma rows {n : ℕ} [Nonempty (Fin n)] (u : Fin n → Fin n → ℝ) (a b : ℝ)
    (hn : 0 < (n : ℝ)) (hp : ∀ i j, 0 ≤ mat n u i j)
    (hl : ∀ i, a ≤ ∑ j, mat n u i j) (hu : ∀ i, ∑ j, mat n u i j ≤ b) :
    a ≤ lmax (mat n u) ∧ lmax (mat n u) ≤ b := by
  classical
  let A := mat n u
  have hA : A.IsHermitian := herm u
  have hA' : (mat n u).IsHermitian := hA
  rw [lmax, dif_pos hA']
  change a ≤ (⨆ i, hA.eigenvalues i) ∧ (⨆ i, hA.eigenvalues i) ≤ b
  constructor
  · let T := A.toEuclideanLin
    have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => 1)
    have hv : v ≠ 0 := by
      intro h
      have := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w (Classical.choice inferInstance)) h
      simpa [v] using this
    letI : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨v, 0, hv⟩⟩
    obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq finrank_euclideanSpace
      hT.hasEigenvalue_iSup_of_finiteDimensional
    let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))) i
    have hj : hA.eigenvalues j = hT.eigenvalues finrank_euclideanSpace i := by
      simp [j, Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀, T]
    have hbdd : BddAbove (Set.range (fun x : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} =>
        RCLike.re (inner ℝ (T x) x) / ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) := by
      let S := T.toContinuousLinearMap
      refine ⟨‖S‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (le_abs_self _).trans (S.rayleighQuotient_le_norm x)
    have hvle := le_ciSup hbdd ⟨v, hv⟩
    have hvnorm : ‖v‖ ^ 2 = (n : ℝ) := by
      simp [v, PiLp.norm_sq_eq_of_L2]
    have hinner : RCLike.re (inner ℝ (T v) v) = ∑ i, ∑ j, A i j := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, T, v, Matrix.toEuclideanLin_apply,
        Matrix.mulVec, dotProduct]
    rw [hinner, hvnorm] at hvle
    have ha : a ≤ (∑ i, ∑ j, A i j) / n := by
      apply (le_div_iff₀ hn).2
      simpa [mul_comm] using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hl i))
    have hle := le_ciSup (Set.finite_range hA.eigenvalues).bddAbove j
    rw [hj] at hle
    change hT.eigenvalues finrank_euclideanSpace i =
      (⨆ x : {x : EuclideanSpace ℝ (Fin n) // x ≠ 0},
        RCLike.re (inner ℝ (T x) x) / ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) at hi
    rw [hi] at hle
    exact ha.trans (hvle.trans hle)
  · apply ciSup_le
    intro i
    have he : Module.End.HasEigenvalue A.toLin' (hA.eigenvalues i) := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
      exact hA.eigenvalues_mem_spectrum_real i
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
    have hd : A k k = 0 := by simp [A, mat]
    rw [Metric.mem_closedBall, Real.dist_eq, hd, sub_zero] at hk
    refine (le_abs_self _).trans (hk.trans ?_)
    have hs : (∑ j ∈ Finset.univ.erase k, ‖A k j‖) = ∑ j, A k j := by
      calc
        _ = ∑ j ∈ Finset.univ.erase k, A k j := by
          apply Finset.sum_congr rfl
          intro j _
          exact Real.norm_of_nonneg (hp k j)
        _ = _ := by rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hd, sub_zero]
    rw [hs]
    exact hu k

lemma uniform_properties {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (h : μ.map X = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) ∧ HasSubgaussianMGF (fun ω => X ω - 1/2) (1/4) μ := by
  have hm : AEMeasurable X μ := by
    apply AEMeasurable.of_map_ne_zero
    rw [h]
    intro hz
    have := congrArg (fun m : Measure ℝ => m Set.univ) hz
    simpa using this
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
    apply (ae_map_iff hm (p := fun x : ℝ => x ∈ Set.Icc 0 1) measurableSet_Icc).mp
    rw [h]
    exact ae_restrict_mem measurableSet_Icc
  have hc : ∫ ω, X ω ∂μ = 1/2 := by
    change (∫ ω, id (X ω) ∂μ) = 1/2
    rw [← integral_map (f := id) hm measurable_id.aestronglyMeasurable, h,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    change (∫ x : ℝ in 0..1, x) = 1/2
    rw [integral_id]
    norm_num
  refine ⟨hb, ?_⟩
  have hg := hasSubgaussianMGF_of_mem_Icc hm hb
  rw [hc] at hg
  convert hg using 1 <;> norm_num

def edge {n : ℕ} (i : Fin n) (j : {j : Fin n // j ≠ i}) : Idx n :=
  if h : i < j.1 then ⟨(i,j.1),h⟩ else ⟨(j.1,i),lt_of_le_of_ne (le_of_not_gt h) j.2⟩

lemma edge_inj {n : ℕ} (i : Fin n) : Function.Injective (edge i) := by
  intro j k h
  apply Subtype.ext
  have hh := congrArg Subtype.val h
  by_cases hj : i < j.1 <;> by_cases hk : i < k.1 <;>
    simp [edge, hj, hk] at hh
  · exact hh
  · exact (k.2 hh.1.symm).elim
  · exact (j.2 hh.1).elim
  · exact hh

lemma edge_eq {n : ℕ} (i : Fin n) (j : {j : Fin n // j ≠ i}) (u : Fin n → Fin n → ℝ) :
    u (edge i j).1.1 (edge i j).1.2 = mat n u i j.1 := by
  by_cases h : i < j.1
  · simp [edge, mat, h]
  · have h' : j.1 < i := lt_of_le_of_ne (le_of_not_gt h) j.2
    simp [edge, mat, h, h']

lemma row_eq {n : ℕ} (i : Fin n) (u : Fin n → Fin n → ℝ) :
    ∑ j : {j : Fin n // j ≠ i}, (mat n u i j.1 - 1/2) =
      (∑ j, mat n u i j) - (n - 1 : ℕ) / 2 := by
  classical
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_subtype_compl]
  simp only [Fintype.card_subtype_eq, Fintype.card_fin, mul_one_div]
  congr 1
  have h := Fintype.sum_eq_add_sum_subtype_ne (fun j => mat n u i j) i
  simpa [show mat n u i i = 0 by simp [mat]] using h.symm

end OMA.P_mo_290645

open OMA.P_mo_290645

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_290645.main := by
  classical
  intro Ω m P prob U hind hmap ε hε
  let c := ε^2 / 8
  have hc : 0 < c := by positivity
  have hlim : Tendsto (fun n : ℕ => 2 * (n : ℝ) * Real.exp (-c * n)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [mul_assoc, Real.rpow_one] using h.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ ε * n := by
      refine (eventually_ge_atTop 2).and ?_
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε).eventually_ge_atTop 1
    filter_upwards [hlarge] with n ⟨hn, hnε⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    letI : Countable (Idx n) := by unfold Idx; infer_instance
    have props (p : Idx n) := uniform_properties (P n) (U n p.1.1 p.1.2) (hmap n _ _ p.2)
    have hpos : ∀ᵐ ω ∂P n, ∀ i j, 0 ≤ mat n (fun i j => U n i j ω) i j := by
      have h := ae_all_iff.mpr (fun p : Idx n => (props p).1)
      filter_upwards [h] with ω hw
      intro i j
      unfold mat
      split
      · exact (hw ⟨(i,j),by assumption⟩).1
      split
      · exact (hw ⟨(j,i),by assumption⟩).1
      · exact le_rfl
    let X (i : Fin n) (j : {j : Fin n // j ≠ i}) (ω : Ω n) :=
      U n (edge i j).1.1 (edge i j).1.2 ω - 1/2
    let S (i : Fin n) (ω : Ω n) := ∑ j, X i j ω
    have sg (i : Fin n) : HasSubgaussianMGF (S i) (∑ _ : {j : Fin n // j ≠ i}, (1/4 : ℝ≥0)) (P n) := by
      apply HasSubgaussianMGF.sum_of_iIndepFun
      · exact ((hind n).precomp (edge_inj i)).comp (fun _ x => x - 1/2) (by fun_prop)
      · intro j _
        exact (props (edge i j)).2
    let E (i : Fin n) := {ω | ε * n / 2 ≤ S i ω} ∪ {ω | ε * n / 2 ≤ - S i ω}
    have htail (i : Fin n) : (P n).real (E i) ≤ 2 * Real.exp (-c * n) := by
      have h1 := (sg i).measure_ge_le (show 0 ≤ ε * n / 2 by positivity)
      have h2 := (sg i).neg.measure_ge_le (show 0 ≤ ε * n / 2 by positivity)
      have hex : -(ε * n / 2)^2 / (2 * (↑(∑ _ : {j : Fin n // j ≠ i}, (1/4 : ℝ≥0)) : ℝ)) ≤ -c * n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, Fintype.card_fin, NNReal.coe_nsmul, nsmul_eq_mul,
          NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
        push_cast
        rw [NNReal.coe_sub (by exact_mod_cast (by omega : 1 ≤ n))]
        push_cast
        have hn1 : 0 < (n : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
        apply (div_le_iff₀ (by positivity : 0 < 2 * (((n : ℝ) - 1) * (1/4)))).2
        dsimp [c]
        nlinarith [sq_nonneg (ε * (n:ℝ)), mul_nonneg (sq_nonneg ε) hn'.le]
      have hh := Real.exp_le_exp.mpr hex
      have h2' : (P n).real {ω | ε * n / 2 ≤ -S i ω} ≤ Real.exp (-c * n) := h2.trans hh
      exact (measureReal_union_le _ _).trans (by change _ + _ ≤ _; linarith [h1.trans hh, h2'])
    have hsub : {ω | ε < |lmax (mat n (fun i j => U n i j ω)) / n - 1/2|} ≤ᵐ[P n] ⋃ i, E i := by
      filter_upwards [hpos] with ω hw
      intro hbad
      by_contra hnot
      have hb (i : Fin n) : |S i ω| ≤ ε * n / 2 := by
        have hh : ω ∉ E i := fun hi => hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)
        simp [E] at hh
        exact abs_le.mpr (by constructor <;> linarith [hh.1, hh.2])
      have he (i : Fin n) : S i ω = (∑ j, mat n (fun i j => U n i j ω) i j) - (n - 1 : ℕ) / 2 := by
        change (∑ j : {j : Fin n // j ≠ i}, (U n (edge i j).1.1 (edge i j).1.2 ω - 1/2)) = _
        have hterm (j : {j : Fin n // j ≠ i}) : U n (edge i j).1.1 (edge i j).1.2 ω =
            mat n (fun i j => U n i j ω) i j.1 := edge_eq i j (fun i j => U n i j ω)
        simp_rw [hterm]
        exact row_eq i _
      have hh := rows (fun i j => U n i j ω) ((n:ℝ)/2 - ε*n) ((n:ℝ)/2 + ε*n) hn' hw
        (fun i => by have := (abs_le.mp (hb i)).1; rw [he, Nat.cast_sub (by omega : 1 ≤ n)] at this; push_cast at this; linarith)
        (fun i => by have := (abs_le.mp (hb i)).2; rw [he, Nat.cast_sub (by omega : 1 ≤ n)] at this; push_cast at this; linarith)
      have hgood : |lmax (mat n (fun i j => U n i j ω)) / n - 1/2| ≤ ε := by
        apply abs_le.mpr
        constructor
        · have := (le_div_iff₀ hn').2 (show (1/2 - ε) * n ≤ lmax (mat n (fun i j => U n i j ω)) by nlinarith [hh.1])
          linarith
        · have := (div_le_iff₀ hn').2 (show lmax (mat n (fun i j => U n i j ω)) ≤ (1/2 + ε) * n by nlinarith [hh.2])
          linarith
      exact (not_lt_of_ge hgood) hbad
    calc
      _ ≤ (P n).real (⋃ i, E i) := ENNReal.toReal_mono (by finiteness) (measure_mono_ae hsub)
      _ ≤ ∑ i, (P n).real (E i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin n, 2 * Real.exp (-c * n) := Finset.sum_le_sum fun i _ => htail i
      _ = _ := by simp [mul_left_comm, mul_comm, mul_assoc]
