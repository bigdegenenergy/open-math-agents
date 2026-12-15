import OMAReductions.R_Erdos1002_erdos_1002_R2
import Mathlib

-- Credit: @bigdegenenergy
open Real Set Filter Finset MeasureTheory
open scoped ENNReal

private noncomputable def normalizedSum (n : ℕ) (a : ℝ) : ℝ :=
  (1 / log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (a * k))

-- The integer sum of floors determines at most one point on a given level.
private lemma normalizedSum_countable (n : ℕ) (hn : 2 ≤ n) (c : ℝ) :
    {a | normalizedSum n a = c}.Countable := by
  let s := Finset.Icc (1 : ℕ) n
  let L : ℝ := 1 / log n
  let S : ℝ := ∑ k ∈ s, (k : ℝ)
  let A : ℝ := ∑ _k ∈ s, (1 / 2 : ℝ)
  let Z (a : ℝ) : ℤ := ∑ k ∈ s, ⌊a * (k : ℝ)⌋
  have hL : L ≠ 0 :=
    one_div_ne_zero ((Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne')
  have hmem : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hS : 0 < S := by
    have h := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ))
      (fun k _ ↦ Nat.cast_nonneg k) hmem
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < (↑(1 : ℕ) : ℝ)) h
  let r (z : ℤ) : ℝ := (A + (z : ℝ) - c / L) / S
  refine (Set.countable_range r).mono ?_
  intro a ha
  change L * (∑ k ∈ s, (1 / 2 - Int.fract (a * k))) = c at ha
  have hsum : (∑ k ∈ s, (1 / 2 - Int.fract (a * k))) = A - a * S + (Z a : ℝ) := by
    simp only [A, S, Z, Int.fract, Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, mul_comm L] at ha
  have hlevel := (eq_div_iff hL).mpr ha
  refine ⟨Z a, (div_eq_iff hS.ne').mpr ?_⟩
  linarith

private lemma normalizedSum_reflection (n : ℕ) :
    ∀ᵐ a : ℝ ∂volume, normalizedSum n (1 - a) = -normalizedSum n a := by
  have hirr : ∀ᵐ a : ℝ ∂volume, Irrational a := by
    apply ae_iff.mpr
    simpa only [Irrational, not_not, Set.setOf_mem_eq] using
      (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
  filter_upwards [hirr] with a ha
  unfold normalizedSum
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hnz : Int.fract (a * (k : ℝ)) ≠ 0 := by
    intro he
    obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp he
    exact (ha.mul_natCast hk0).ne_rational z 1 (by simpa using hz.symm)
  rw [show (1 - a) * (k : ℝ) = (k : ℝ) + -(a * k) by ring,
    Int.fract_natCast_add, Int.fract_neg hnz]
  ring

private lemma normalizedSum_measurable (n : ℕ) : Measurable (normalizedSum n) := by
  unfold normalizedSum
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact measurable_const.sub (measurable_id.mul_const _).fract

private lemma reflected_cdf (F : ℝ → ℝ) (hm : Measurable F)
    (hr : ∀ᵐ a : ℝ ∂volume, F (1 - a) = -F a) (c : ℝ)
    (hnull : volume {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ F a = -c} = 0) :
    (volume {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ F a ≤ c}).toReal =
      1 - (volume {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ F a ≤ -c}).toReal := by
  let I := Set.Ioo (0 : ℝ) 1
  let B (t : ℝ) : Set ℝ := {a | a ∈ I ∧ F a ≤ t}
  let R (a : ℝ) : ℝ := 1 - a
  have hB (t : ℝ) : MeasurableSet (B t) :=
    measurableSet_Ioo.inter (measurableSet_le hm measurable_const)
  have havoid : ∀ᵐ a : ℝ ∂volume, ¬(a ∈ I ∧ F a = -c) :=
    ae_iff.mpr (by simpa only [not_not] using hnull)
  -- Away from the level at -c, the reflected sublevel set is the complement
  -- of the sublevel set at -c inside the unit interval.
  have heq : R ⁻¹' B c =ᵐ[(volume : Measure ℝ)] I \ B (-c) := by
    filter_upwards [hr, havoid] with a har han
    apply propext
    change ((1 - a ∈ I ∧ F (1 - a) ≤ c) ↔ (a ∈ I ∧ ¬(a ∈ I ∧ F a ≤ -c)))
    have hI : 1 - a ∈ I ↔ a ∈ I := by
      change (0 < 1 - a ∧ 1 - a < 1) ↔ (0 < a ∧ a < 1)
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [har, hI]
    constructor
    · rintro ⟨hai, hle⟩
      refine ⟨hai, ?_⟩
      rintro ⟨_, hle'⟩
      exact han ⟨hai, by linarith⟩
    · rintro ⟨hai, hnot⟩
      have hlt : -c < F a := lt_of_not_ge (fun hle ↦ hnot ⟨hai, hle⟩)
      exact ⟨hai, by linarith⟩
  have hpres : MeasurePreserving R volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left 1
  have hvol : volume (B c) = volume (I \ B (-c)) :=
    (hpres.measure_preimage (hB c).nullMeasurableSet).symm.trans (measure_congr heq)
  change volume.real (B c) = 1 - volume.real (B (-c))
  have hI : volume I = 1 := by
    simp [I, Real.volume_Ioo]
  have hfin : volume I ≠ ∞ := hI ▸ ENNReal.one_ne_top
  have hsub : B (-c) ⊆ I := fun _ ha ↦ ha.1
  calc
    volume.real (B c) = volume.real (I \ B (-c)) := congrArg ENNReal.toReal hvol
    _ = volume.real I - volume.real (B (-c)) := measureReal_sdiff hsub (hB (-c)) hfin
    _ = 1 - volume.real (B (-c)) := by
      change (volume I).toReal - _ = _
      rw [hI, ENNReal.toReal_one]

theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R2.H1 := by
  intro n hn c
  have hnull (t : ℝ) : volume {a | a ∈ Set.Ioo (0 : ℝ) 1 ∧ normalizedSum n a = t} = 0 :=
    ((normalizedSum_countable n hn t).mono (fun _ ha ↦ ha.2)).measure_zero volume
  exact ⟨hnull c, reflected_cdf _ (normalizedSum_measurable n)
    (normalizedSum_reflection n) c (hnull (-c))⟩
