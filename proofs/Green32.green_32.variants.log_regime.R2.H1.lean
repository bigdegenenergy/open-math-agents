import OMAReductions.R_Green32_green_32_variants_log_regime_R2
import Mathlib

/- Credit: @bigdegenenergy. -/

open scoped Pointwise

namespace OMA.Green32TwoProgressions

private lemma gap_of_two_intervals {p : ℕ} [NeZero p] (a b : ZMod p) (m n t : ℕ)
    (h : m + n + 2 * t < p) :
    Green32.HasGap ((Finset.range m).image (fun j : ℕ => a + (j : ZMod p)) ∪
      (Finset.range n).image (fun j : ℕ => b + (j : ZMod p))) (t + 1) := by
  classical
  -- Extend each progression backwards by t to cover all bad starting points.
  let bad (s : ZMod p) (k : ℕ) :=
    (Finset.range (k + t)).image (fun j : ℕ => s - (t : ZMod p) + (j : ZMod p))
  have hbad (s : ZMod p) (k : ℕ) : (bad s k).card ≤ k + t := by
    simpa [bad] using
      (Finset.card_image_le (s := Finset.range (k + t))
        (f := fun j : ℕ => s - (t : ZMod p) + (j : ZMod p)))
  have hc : (bad a m ∪ bad b n).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    have hu := Finset.card_union_le (bad a m) (bad b n)
    have ha := hbad a m
    have hb := hbad b n
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨x, fun i hi hmem => hx ?_⟩
  have cover (s : ZMod p) (k : ℕ)
      (hs : x + (i : ZMod p) ∈ (Finset.range k).image (fun j : ℕ => s + (j : ZMod p))) :
      x ∈ bad s k := by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hs
    have hj' := Finset.mem_range.mp hj
    have hnat : t + j - i + i = t + j := by omega
    have hz : ((t + j - i : ℕ) : ZMod p) + (i : ZMod p) = (t : ZMod p) + (j : ZMod p) := by
      simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ZMod p)) hnat
    apply Finset.mem_image.mpr
    refine ⟨t + j - i, Finset.mem_range.mpr (by omega), ?_⟩
    exact add_right_cancel (show
        s - (t : ZMod p) + ((t + j - i : ℕ) : ZMod p) + (i : ZMod p) = x + (i : ZMod p) from
      calc
        _ = s + (j : ZMod p) := by rw [add_assoc, hz]; abel
        _ = _ := heq)
  rcases Finset.mem_union.mp hmem with ha | hb
  · exact Finset.mem_union_left _ (cover a m ha)
  · exact Finset.mem_union_right _ (cover b n hb)

private lemma two_progressions : OMA.R_Green32_green_32_variants_log_regime_R2.H1 := by
  intro p hp A hA
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨d, a, b, m, n, hm, hn, hd, rfl⟩ := hA
  have hcard (s : ZMod p) (k : ℕ) (hk : k ≤ p) :
      ((Finset.range k).image (fun j : ℕ => s + d • (j : ZMod p))).card = k := by
    calc
      _ = (Finset.range k).card := by
        apply Finset.card_image_of_injOn
        intro i hi j hj hij
        change s + d • (i : ZMod p) = s + d • (j : ZMod p) at hij
        have heq := congrArg (fun z : ZMod p => d⁻¹ • z) (add_left_cancel hij)
        have hc : (i : ZMod p) = (j : ZMod p) := by simpa [smul_smul] using heq
        have hi' : i < p := (Finset.mem_range.mp hi).trans_le hk
        have hj' : j < p := (Finset.mem_range.mp hj).trans_le hk
        simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val hc
      _ = k := Finset.card_range k
  -- Dilation by the inverse of the common difference makes both steps equal to one.
  have hstraight (s : ZMod p) (k : ℕ) :
      d⁻¹ • (Finset.range k).image (fun j : ℕ => s + d • (j : ZMod p)) =
        (Finset.range k).image (fun j : ℕ => d⁻¹ • s + (j : ZMod p)) := by
    rw [← Finset.image_smul, Finset.image_image]
    simp [Function.comp_def, smul_add, smul_smul]
  refine ⟨d⁻¹, ?_⟩
  rw [Finset.card_union_of_disjoint hd, hcard a m hm, hcard b n hn,
    Finset.smul_finset_union, hstraight a m, hstraight b n]
  cases hL : (p - (m + n)) / 2 with
  | zero => exact Green32.hasGap_zero _
  | succ t => exact gap_of_two_intervals (d⁻¹ • a) (d⁻¹ • b) m n t (by omega)

end OMA.Green32TwoProgressions

theorem OMA.solution : OMA.R_Green32_green_32_variants_log_regime_R2.H1 :=
  OMA.Green32TwoProgressions.two_progressions
