import OMAStatements.S_mo_119318
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_119318
open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal

namespace OMA.P_mo_119318

theorem small_piece {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [Q.OuterRegular] [NullSingletonClass Q]
    {S : Set X} {r : ℝ} (hr : 0 < r) (hS : 0 < P.real S) :
    ∃ U : Set X, IsOpen U ∧ Q.real U < r ∧ 0 < P.real (U ∩ S) := by
  classical
  have h (x : X) : ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ Q.real U < r := by
    have hs : Q ({x} : Set X) < ENNReal.ofReal r := by simp [hr]
    obtain ⟨U, hx, ho, hu⟩ := ({x} : Set X).exists_isOpen_lt_of_lt _ hs
    refine ⟨U, hx (by simp), ho, ?_⟩
    simpa only [Measure.real, ENNReal.toReal_ofReal hr.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top Q U) ENNReal.ofReal_ne_top).2 hu
  choose U hx ho hu using h
  obtain ⟨T, ht, he⟩ := isOpen_iUnion_countable U ho
  have hall : (⋃ i, U i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hx x⟩
  by_contra! hn
  have hz : P.restrict S (⋃ i ∈ T, U i) = 0 := by
    apply (measure_biUnion_null_iff ht).2
    intro i _
    rw [Measure.restrict_apply (ho i).measurableSet]
    exact (measureReal_eq_zero_iff (μ := P)).mp (le_antisymm (hn _ (ho i) (hu i)) measureReal_nonneg)
  rw [he, hall, Measure.restrict_apply_univ] at hz
  exact hS.ne' ((measureReal_eq_zero_iff (μ := P)).mpr hz)

theorem strict_opt : strictOptimality := by
  intro X _ _ _ _ P Q _ _ _ _ ε D hD hε
  constructor
  · intro opt
    by_contra h
    have hp : 0 < P.real Dᶜ := by
      rw [probReal_compl_eq_one_sub hD]
      exact sub_pos.mpr (lt_of_le_of_ne measureReal_le_one h)
    obtain ⟨U, ho, hu, hpU⟩ := small_piece P Q (sub_pos.mpr hε) hp
    have hd : Disjoint D (U ∩ Dᶜ) :=
      disjoint_compl_right.mono_right inter_subset_right
    have hm := ho.measurableSet.inter hD.compl
    have hq := measureReal_union_le (μ := Q) D (U ∩ Dᶜ)
    have hqU := measureReal_mono (μ := Q) (inter_subset_left : U ∩ Dᶜ ⊆ U)
    have hb := opt (D ∪ (U ∩ Dᶜ)) (hD.union hm) (by linarith)
    rw [measureReal_union hd hm] at hb
    linarith
  · intro h A _ _
    rw [h]
    exact measureReal_le_one

theorem strict_approx : strictApproximation := by
  intro X _ _ _ _ P Q _ _ _ _ ε δ D hε hδ hD hb
  by_cases hs : Q.real D < ε
  · exact ⟨D, Subset.rfl, hD, hs, by linarith⟩
  have hp : 0 < Q.real D := by linarith
  obtain ⟨U, ho, hu, hq⟩ := small_piece Q P hδ hp
  have hm := ho.measurableSet.inter hD
  have hi : U ∩ D ⊆ D := inter_subset_right
  refine ⟨D \ (U ∩ D), sdiff_subset, hD.diff hm, ?_, ?_⟩
  · rw [measureReal_sdiff hi hm]
    linarith
  · rw [measureReal_sdiff hi hm]
    have := measureReal_mono (μ := P) (inter_subset_left : U ∩ D ⊆ U)
    linarith

theorem gaussian : gaussianNonattainment := by
  intro signal competitor variance hv ε hb
  rintro ⟨D, hD, hq, opt⟩
  letI := nullSingletonClass_gaussianReal (μ := competitor) hv
  have hp := (strict_opt ℝ (gaussianReal signal variance) (gaussianReal competitor variance)
    ε D hD hq).mp opt
  have hz : gaussianReal signal variance Dᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub hD, hp, sub_self]
  have hzero := gaussianReal_absolutelyContinuous competitor hv
    (gaussianReal_absolutelyContinuous' signal hv hz)
  have hc := (measureReal_eq_zero_iff (μ := gaussianReal competitor variance)).mpr hzero
  rw [probReal_compl_eq_one_sub hD] at hc
  linarith

theorem likelihood : likelihoodOptimality := by
  intro X _ μ p q u v k hk hv hu hon hoff hup hvp huq hvq hb
  have h := integral_mono (hvp.sub (hvq.const_mul k)) (hup.sub (huq.const_mul k)) (by
    intro x
    change v x * p x - k * (v x * q x) ≤ u x * p x - k * (u x * q x)
    rcases lt_trichotomy (k * q x) (p x) with ht | ht | ht
    · rw [hon x ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hv x).2) (sub_nonneg.mpr ht.le)]
    · rw [← ht]
      ring_nf
      exact le_rfl
    · rw [hoff x ht]
      nlinarith [mul_nonneg (hv x).1 (sub_nonneg.mpr ht.le)])
  rw [integral_sub' hvp (hvq.const_mul k), integral_sub' hup (huq.const_mul k),
    integral_const_mul, integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left hb hk]

theorem quantized : quantizedCertificate := by
  intro n p q b k hk
  have hs (d : Vec n) : mass p d - k * mass q d =
      ∑ i, d i * (p i - k * q i) := by
    simp only [mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    ext i
    ring
  have bound (d : Vec n) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hb : mass q d ≤ b) :
      mass p d ≤ upper p q b k := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show d i * (p i - k * q i) ≤ max (p i - k * q i) 0 by
        by_cases hi : 0 ≤ p i - k * q i
        · rw [max_eq_left hi]
          simpa using mul_le_mul_of_nonneg_right (hd i).2 hi
        · rw [max_eq_right (le_of_not_ge hi)]
          exact mul_nonpos_of_nonneg_of_nonpos (hd i).1 (le_of_not_ge hi))
    rw [← hs] at h
    unfold upper
    linarith [mul_le_mul_of_nonneg_left hb hk]
  refine ⟨bound, ?_⟩
  intro d j θ hp hθ hθ₁ hj _ hon hoff hb
  have he : mass p d - k * mass q d = ∑ i, max (p i - k * q i) 0 := by
    rw [hs]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (k * q i) (p i) with ht | ht | ht
    · rw [hon i ht, one_mul, max_eq_left (sub_nonneg.mpr ht.le)]
    · rw [← ht, sub_self, mul_zero, max_self]
    · rw [hoff i ht, zero_mul, max_eq_right (sub_nonpos.mpr ht.le)]
  have heq : mass p d + θ * p j = upper p q b k := by
    unfold upper
    rw [← hb, hj]
    linear_combination he
  exact ⟨heq, fun v hv hbv => by
    have := bound v hv hbv
    have := mul_le_mul_of_nonneg_right hθ₁ hp
    constructor <;> linarith⟩

theorem deterministic : deterministicOptimum := by
  intro bins
  induction bins with
  | nil =>
    intro cap
    refine ⟨⟨[], .slnil, Nat.zero_le _, rfl⟩, ?_⟩
    intro use hu _
    cases hu
    exact le_rfl
  | cons bin rest ih =>
    intro cap
    obtain ⟨c, a⟩ := bin
    obtain ⟨⟨u, hu, huc, hua⟩, ub⟩ := ih cap
    refine ⟨?_, ?_⟩
    · by_cases hc : c ≤ cap
      · obtain ⟨⟨v, hv, hvc, hva⟩, _⟩ := ih (cap - c)
        rcases le_total (a + best rest (cap - c)) (best rest cap) with h | h
        · exact ⟨u, hu.cons _, huc, by simpa [best, hc, max_eq_left h] using hua⟩
        · refine ⟨(c, a) :: v, hv.cons_cons _, ?_, ?_⟩
          · change c + falseCount v ≤ cap
            omega
          · change a + trueCount v = best ((c, a) :: rest) cap
            simp [hva, best, hc, max_eq_right h]
      · exact ⟨u, hu.cons _, huc, by simpa [best, hc] using hua⟩
    · intro use hu' hb
      cases hu' with
      | cons _ h =>
        by_cases hc : c ≤ cap
        · exact (ub _ h hb).trans (by simp [best, hc])
        · simpa [best, hc] using ub _ h hb
      | cons_cons _ h =>
        change c + falseCount _ ≤ cap at hb
        have hc : c ≤ cap := by omega
        have ht := (ih (cap - c)).2 _ h (by omega)
        change a + trueCount _ ≤ best ((c, a) :: rest) cap
        simp only [best, if_pos hc]
        exact (Nat.add_le_add_left ht a).trans (le_max_right _ _)

end OMA.P_mo_119318

open OMA.P_mo_119318

theorem OMA.solution : type_of% @OMA.S_mo_119318.main :=
  ⟨strict_opt, strict_approx, gaussian, likelihood, quantized, deterministic⟩
