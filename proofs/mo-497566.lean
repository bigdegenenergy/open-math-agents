import OMAStatements.S_mo_497566

open OMA.S_mo_497566
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace OMA.P_mo_497566

noncomputable def mesh (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

lemma mesh_lim : Tendsto mesh atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => mesh_pos n⟩
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

def cell (a : ℝ) (n i : ℕ) : Set ℝ :=
  Ioc (a + (i : ℝ) * mesh n) (a + (i : ℝ) * mesh n + mesh n)

noncomputable def energy (μ : Measure ℝ) (a : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (↑(n + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range (n+1), μ (cell a n i) ^ 2

lemma cell_cover (a : ℝ) (n : ℕ) :
    Ioc a (a+1) ⊆ ⋃ i ∈ Finset.range (n+1), cell a n i := by
  have h := Ioc_subset_biUnion_Ioc (n+1) (fun i => a + (i : ℝ) * mesh n)
  have hn : ((n : ℝ) + 1) * mesh n = 1 := by
    unfold mesh
    apply mul_inv_cancel₀
    positivity
  simpa [cell, Nat.cast_add, add_mul, add_assoc, hn] using h

lemma cell_disj (a : ℝ) (n : ℕ) : Pairwise fun i j : ℕ => Disjoint (cell a n i) (cell a n j) := by
  intro i j hij
  have aux (i j : ℕ) (h : i < j) : Disjoint (cell a n i) (cell a n j) := by
    apply Ioc_disjoint_Ioc_of_le
    have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hh (mesh_pos n).le]
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm

lemma compact_zero (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ)
    (h : liminf (energy μ a) atTop < ⊤) (K : Set ℝ) (hK : IsCompact K)
    (hKa : K ⊆ Ioc a (a+1)) (hnull : volume K = 0) : μ K = 0 := by
  classical
  obtain ⟨C, hC, hCt⟩ := exists_between h
  have hCp : 0 < C.toReal := ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt hC)) hCt.ne
  by_contra hn
  have hm : 0 < (μ K).toReal := ENNReal.toReal_pos hn (measure_ne_top μ K)
  let e : ℝ := (μ K).toReal ^ 2 / C.toReal
  have he : 0 < e := by unfold e; positivity
  obtain ⟨U, hKU, hU, hUv⟩ := K.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal e)
    (by rw [hnull]; exact ENNReal.ofReal_pos.mpr he)
  obtain ⟨d, hd, hdu⟩ := hK.exists_thickening_subset_open hU hKU
  have hev : ∀ᶠ n in atTop, mesh n < d :=
    (tendsto_order.1 (tendsto_nhdsWithin_iff.mp mesh_lim).1).2 d hd
  obtain ⟨n, hnC, hnd⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) hC).and_eventually hev).exists
  let s := (Finset.range (n+1)).filter fun i => (cell a n i ∩ K).Nonempty
  have hsU : ∀ i ∈ s, cell a n i ⊆ U := by
    intro i hi x hx
    obtain ⟨y, hy, hyK⟩ := (Finset.mem_filter.mp hi).2
    apply hdu
    apply Metric.mem_thickening_iff.mpr
    refine ⟨y, hyK, ?_⟩
    rw [Real.dist_eq, abs_lt]
    change a + (i : ℝ) * mesh n < x ∧ x ≤ _ at hx
    change a + (i : ℝ) * mesh n < y ∧ y ≤ _ at hy
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hsK : K ⊆ ⋃ i ∈ s, cell a n i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (cell_cover a n (hKa hx))
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ⟨x,hxi,hx⟩⟩, hxi⟩
  have hmass : (μ K).toReal ≤ ∑ i ∈ s, (μ (cell a n i)).toReal := by
    have hh := (measure_mono (μ := μ) hsK).trans (measure_biUnion_finset_le (μ := μ) s (cell a n))
    simpa only [ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)] using
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ _) hh
  have hv : (s.card : ℝ) * mesh n < e := by
    have hb : volume (⋃ i ∈ s, cell a n i) ≤ volume U := measure_mono (iUnion₂_subset hsU)
    rw [measure_biUnion_finset ((cell_disj a n).set_pairwise _) (fun i _ => measurableSet_Ioc)] at hb
    have hc : ∀ i, volume (cell a n i) = ENNReal.ofReal (mesh n) := by
      intro i
      unfold cell
      rw [Real.volume_Ioc]
      congr 1 <;> ring
    simp_rw [hc] at hb
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hb
    exact (ENNReal.ofReal_lt_ofReal_iff he).mp (hb.trans_lt hUv)
  have hsum : ((∑ i ∈ s, (μ (cell a n i)).toReal) ^ 2) ≤
      (s.card : ℝ) * ∑ i ∈ Finset.range (n+1), (μ (cell a n i)).toReal ^ 2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
      (fun i => (μ (cell a n i)).toReal)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _) (by positivity))
  have hE : ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n+1), (μ (cell a n i)).toReal ^ 2 < C.toReal := by
    have ht := (ENNReal.toReal_lt_toReal (ne_top_of_lt hnC) hCt.ne).mpr hnC
    simpa [energy, ENNReal.toReal_mul, ENNReal.toReal_sum, ENNReal.toReal_pow, measure_ne_top, ENNReal.toReal_add] using ht
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hnmesh : mesh n * ((n : ℝ) + 1) = 1 := by unfold mesh; exact inv_mul_cancel₀ hN.ne'
  have hcc : (s.card : ℝ) < e * ((n : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_right hv hN
    rwa [mul_assoc, hnmesh, mul_one] at this
  have hsq : (μ K).toReal ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ Finset.range (n+1), (μ (cell a n i)).toReal ^ 2 :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hmass 2).trans hsum
  have hfinal : (μ K).toReal ^ 2 < e * C.toReal := calc
    _ ≤ (s.card : ℝ) * ∑ i ∈ Finset.range (n+1), (μ (cell a n i)).toReal ^ 2 := hsq
    _ ≤ (e * ((n : ℝ) + 1)) * ∑ i ∈ Finset.range (n+1), (μ (cell a n i)).toReal ^ 2 :=
      mul_le_mul_of_nonneg_right hcc.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hE he
  dsimp [e] at hfinal
  rw [div_mul_cancel₀ _ hCp.ne'] at hfinal
  exact (lt_irrefl _ hfinal)

end OMA.P_mo_497566

open OMA.P_mo_497566

theorem OMA.solution : type_of% @OMA.S_mo_497566.main := by
  classical
  intro Ω _ P _ κ hmean hlim
  obtain ⟨C, hC, hCt⟩ := exists_between hlim
  have he := mesh_lim.eventually (eventually_lt_of_limsup_lt hC)
  have hm : ∀ᵐ ω ∂P, κ ω univ < ⊤ := by
    apply ae_lt_top (κ.measurable_coe MeasurableSet.univ)
    rw [hmean univ MeasurableSet.univ, measure_univ]
    simp
  have henergy (a : ℝ) : ∀ᵐ ω ∂P, liminf (energy (κ ω) a) atTop < ⊤ := by
    have hmeas (n : ℕ) : Measurable fun ω => energy (κ ω) a n := by
      unfold energy
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ => (κ.measurable_coe measurableSet_Ioc).pow_const _)
    apply ae_lt_top (Measurable.liminf hmeas)
    apply ne_top_of_le_ne_top hCt.ne
    refine (lintegral_liminf_le hmeas).trans (liminf_le_of_frequently_le' ?_)
    apply he.frequently.mono
    intro n hn
    have hnp : 0 < (n : ℝ) + 1 := by positivity
    have hnE : (↑(n+1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hcell (i : ℕ) : (∫⁻ ω, κ ω (cell a n i) ^ 2 ∂P) ≤ C * ((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹)^2 := by
      have hh := (le_iSup_of_le (a + (i : ℝ) * mesh n) (le_iSup_of_le (a + (i : ℝ) * mesh n) le_rfl)).trans hn.le
      have hden : ENNReal.ofReal (mesh n ^ 2) = ((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹)^2 := by
        rw [ENNReal.ofReal_pow (mesh_pos n).le, mesh, ENNReal.ofReal_inv_of_pos hnp]
        simp [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
      have hb := (ENNReal.div_le_iff (by simp [hden, hnE]) (by simp [hden, hnE])).mp hh
      rw [hden] at hb
      simpa [cell, pow_two] using hb
    have hmc (i : ℕ) : Measurable (fun ω => κ ω (cell a n i) ^ 2) :=
      (κ.measurable_coe measurableSet_Ioc).pow_const _
    unfold energy
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmc i),
      lintegral_finsetSum _ (fun i _ => hmc i)]
    refine (mul_le_mul_right (Finset.sum_le_sum fun i _ => hcell i) _).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      _ = C * ((↑(n+1 : ℕ) : ℝ≥0∞) * (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹)^2 := by
        simp only [pow_two]; ac_rfl
      _ ≤ C := by rw [ENNReal.mul_inv_cancel hnE (by simp), one_pow, mul_one]
  filter_upwards [hm, ae_all_iff.mpr (fun a : ℤ => henergy (a : ℝ))] with ω hfin hgood
  letI : IsFiniteMeasure (κ ω) := ⟨hfin⟩
  intro A hA
  let B := toMeasurable volume A
  have hB : volume B = 0 := by simpa [B] using hA
  have hzero (a : ℤ) : κ ω (B ∩ Ioc (a : ℝ) (a+1)) = 0 := by
    by_contra hn
    obtain ⟨K, hKsub, hK, hKm⟩ := ((measurableSet_toMeasurable volume A).inter measurableSet_Ioc).exists_lt_isCompact (μ := κ ω) (pos_iff_ne_zero.mpr hn)
    have hv : volume K = 0 := measure_mono_null (hKsub.trans inter_subset_left) hB
    exact hKm.ne' (compact_zero (κ ω) a (hgood a) K hK (hKsub.trans inter_subset_right) hv)
  have hcover : B ⊆ ⋃ a : ℤ, B ∩ Ioc (a : ℝ) (a+1) := by
    intro x hx
    have hu : x ∈ ⋃ a : ℤ, Ioc (a : ℝ) (a+1) := by rw [iUnion_Ioc_intCast]; trivial
    obtain ⟨a,ha⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨a,hx,ha⟩
  exact measure_mono_null ((subset_toMeasurable volume A).trans hcover) (measure_iUnion_null hzero)
