import OMAStatements.S_mo_349136

open OMA.S_mo_349136
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.P_mo_349136

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

lemma tv_bound {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tv P Q ≤ 1 := by
  unfold tv
  apply ciSup_le
  intro A
  have hP : (P A.1).toReal ≤ 1 := measureReal_le_one
  have hQ : (Q A.1).toReal ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := P A.1)],
    by linarith [ENNReal.toReal_nonneg (a := Q A.1)]⟩

lemma diff_le_dobrushin (K : Kernel E E) [IsMarkovKernel K] (x y : E)
    (A : Set E) (hA : MeasurableSet A) :
    (K x A).toReal - (K y A).toReal ≤ dobrushin K := by
  calc
    _ ≤ |(K x A).toReal - (K y A).toReal| := le_abs_self _
    _ ≤ tv (K x) (K y) := by
      unfold tv
      refine le_ciSup (f := fun B : {B : Set E // MeasurableSet B} => |(K x B.1).toReal - (K y B.1).toReal|) ?_ ⟨A, hA⟩
      refine ⟨1, ?_⟩
      rintro _ ⟨B, rfl⟩
      have hP : (K x B.1).toReal ≤ 1 := measureReal_le_one
      have hQ : (K y B.1).toReal ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := K x B.1)],
        by linarith [ENNReal.toReal_nonneg (a := K y B.1)]⟩
    _ ≤ dobrushin K := by
      unfold dobrushin
      refine le_ciSup (f := fun p : E × E => tv (K p.1) (K p.2)) ?_ (x,y)
      refine ⟨1, ?_⟩
      rintro _ ⟨p, rfl⟩
      exact tv_bound

lemma lower (ε δ : ℝ) (hd : 0 ≤ δ) (K : Kernel E E) [IsMarkovKernel K]
    (hK : ∀ x : E, K x {y | ε < dist y x} ≤ ENNReal.ofReal δ) :
    1 - δ ≤ dobrushin K := by
  have hb (n : ℕ) : K 0 (Metric.closedBall 0 n) ≤ ENNReal.ofReal (dobrushin K + δ) := by
    obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ E ((n : ℝ) + ε)
    have hsub : Metric.closedBall (0 : E) n ⊆ {y | ε < dist y x} := by
      intro y hy
      have hy' : dist y (0 : E) ≤ n := Metric.mem_closedBall.mp hy
      have ht := dist_triangle x y (0 : E)
      rw [dist_zero_right, dist_comm x y] at ht
      change ε < dist y x
      linarith
    have hx' : (K x (Metric.closedBall 0 n)).toReal ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hd ((measure_mono hsub).trans (hK x))
    have hh := diff_le_dobrushin K 0 x (Metric.closedBall 0 n) measurableSet_closedBall
    have hreal : (K 0 (Metric.closedBall 0 n)).toReal ≤ dobrushin K + δ := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (K 0) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hm : Monotone (fun n : ℕ => Metric.closedBall (0 : E) n) := by
    intro i j hij
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast hij)
  have hu : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (dobrushin K + δ) := by
    calc
      1 = K 0 Set.univ := (measure_univ).symm
      _ = K 0 (⋃ n : ℕ, Metric.closedBall 0 n) := by rw [Metric.iUnion_closedBall_nat]
      _ = ⨆ n : ℕ, K 0 (Metric.closedBall 0 n) := hm.measure_iUnion
      _ ≤ _ := iSup_le hb
  have := ENNReal.one_le_ofReal.mp hu
  linarith

noncomputable def mix (δ : ℝ) : Kernel E E :=
  ⟨fun x => ENNReal.ofReal (1 - δ) • Measure.dirac x +
    ENNReal.ofReal δ • Measure.dirac (0 : E), by
      apply Measure.measurable_of_measurable_coe
      intro s hs
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact (measurable_const.mul ((Measure.measurable_coe hs).comp Measure.measurable_dirac)).add measurable_const⟩

lemma mix_apply (δ : ℝ) (x : E) (s : Set E) :
    mix δ x s = ENNReal.ofReal (1 - δ) * Measure.dirac x s +
      ENNReal.ofReal δ * Measure.dirac (0 : E) s := by
  simp [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]

lemma mix_markov (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ < 1) : IsMarkovKernel (mix δ : Kernel E E) := by
  constructor
  intro x
  constructor
  rw [mix_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith : 0 ≤ 1 - δ) hd]
  simp

lemma mix_local (ε δ : ℝ) (he : 0 < ε) (x : E) :
    mix δ x {y | ε < dist y x} ≤ ENNReal.ofReal δ := by
  rw [mix_apply]
  have h : MeasurableSet {y : E | ε < dist y x} := by
    convert (measurableSet_closedBall (x := x) (ε := ε)).compl using 1
    ext y
    simp [not_le]
  rw [Measure.dirac_apply' x h, Set.indicator_of_notMem (by simpa using he.not_gt)]
  simp only [mul_zero, zero_add]
  calc
    _ ≤ ENNReal.ofReal δ * 1 := by
      gcongr
      exact prob_le_one
    _ = _ := mul_one _

lemma mix_bound (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ < 1) :
    dobrushin (mix δ : Kernel E E) ≤ 1 - δ := by
  unfold dobrushin
  apply ciSup_le
  intro p
  unfold tv
  apply ciSup_le
  intro A
  have h (x : E) : (mix δ x A.1).toReal =
      (1 - δ) * (Measure.dirac x A.1).toReal + δ * (Measure.dirac (0 : E) A.1).toReal := by
    rw [mix_apply, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ)]
  rw [h p.1, h p.2]
  have hp : (Measure.dirac p.1 A.1).toReal ≤ 1 := measureReal_le_one
  have hq : (Measure.dirac p.2 A.1).toReal ≤ 1 := measureReal_le_one
  have hp0 : 0 ≤ (Measure.dirac p.1 A.1).toReal := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ (Measure.dirac p.2 A.1).toReal := ENNReal.toReal_nonneg
  have he : 0 ≤ 1 - δ := by linarith
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg he hp0, mul_nonneg he hq0,
    mul_nonneg he (sub_nonneg.mpr hp), mul_nonneg he (sub_nonneg.mpr hq)]

end OMA.P_mo_349136

open OMA.P_mo_349136

theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  intro E _ _ _ _ _ ε δ he hd hd'
  letI : IsMarkovKernel (mix δ : Kernel E E) := mix_markov δ hd hd'
  have hl : ∀ (x : E), mix δ x {y | ε < dist y x} ≤ ENNReal.ofReal δ := mix_local ε δ he
  constructor
  · exact ⟨mix δ, inferInstance, hl, le_antisymm (lower ε δ hd _ hl) (mix_bound δ hd hd')⟩
  · rintro r ⟨K, hK, hh, rfl⟩
    letI := hK
    exact lower ε δ hd K hh
