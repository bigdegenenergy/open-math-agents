import OMAStatements.S_mo_220687
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_220687
open Set MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_220687

lemma countable_cover (X : Set ℝ) (hX : X.Countable) : IsStrongMeasureZero X := by
  intro f
  obtain ⟨b, hb⟩ := countable_iff_exists_subset_range.mp hX
  have hinterval (n : ℕ) : ∃ q : ℚ,
      b n ∈ Ioo (q : ℝ) ((q : ℝ) + (2 : ℝ) ^ (-(f n : ℤ))) := by
    have hpos : 0 < (2 : ℝ) ^ (-(f n : ℤ)) := by positivity
    obtain ⟨q, hq₁, hq₂⟩ :=
      exists_rat_btwn (sub_lt_self (b n) hpos)
    exact ⟨q, hq₂, by linarith⟩
  choose a ha using hinterval
  refine ⟨a, ?_⟩
  intro x hx
  obtain ⟨n, rfl⟩ := hb hx
  exact mem_iUnion.mpr ⟨n, ha n⟩

lemma volume_bound (X : Set ℝ) (hX : IsStrongMeasureZero X) (k : ℕ) :
    volume X ≤ ENNReal.ofReal ((1 / (2 : ℝ)) ^ k) := by
  obtain ⟨a, ha⟩ := hX (fun n => k + 1 + n)
  let d : ℝ := (1 / 2) ^ k
  change volume X ≤ ENNReal.ofReal d
  have hlength (n : ℕ) :
      (2 : ℝ) ^ (-((k + 1 + n : ℕ) : ℤ)) = d / 2 / 2 ^ n := by
    rw [zpow_neg, zpow_natCast]
    simp [d, one_div, inv_pow, pow_add, div_eq_mul_inv, mul_assoc] <;> ring
  simp only [hlength] at ha
  calc
    volume X ≤ volume (⋃ n : ℕ, Ioo (a n : ℝ) ((a n : ℝ) + d / 2 / 2 ^ n)) :=
      measure_mono ha
    _ ≤ ∑' n : ℕ, volume (Ioo (a n : ℝ) ((a n : ℝ) + d / 2 / 2 ^ n)) :=
      measure_iUnion_le _
    _ = ENNReal.ofReal d := by
      simp only [Real.volume_Ioo, add_sub_cancel_left]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [d]; positivity)
        (summable_geometric_two' d), tsum_geometric_two']

end OMA.P_mo_220687

theorem OMA.solution : type_of% @OMA.S_mo_220687.main := by
  refine ⟨OMA.P_mo_220687.countable_cover, ?_⟩
  intro X hX
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  change volume X ≤ 0 + (ε : ℝ≥0∞)
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε' (show (1 / (2 : ℝ)) < 1 by norm_num)
  simpa only [zero_add, ENNReal.ofReal_coe_nnreal] using
    (OMA.P_mo_220687.volume_bound X hX k).trans (ENNReal.ofReal_le_ofReal hk.le)
