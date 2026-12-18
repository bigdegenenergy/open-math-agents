import OMAReductions.R_Erdos288_erdos_288_variants_exists_k_gt_2_R2
import Mathlib

/-! The three-singleton case of Erdős Problem 288. -/

-- Credit: @bigdegenenergy.

open scoped BigOperators

private lemma invNat_le {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (y : ℚ)⁻¹ ≤ (x : ℚ)⁻¹ :=
  inv_anti₀ (by exact_mod_cast hx) (by exact_mod_cast hxy)

-- If the largest denominator is at least seven, the other two are small
-- enough that we can exhaust the possible integer sums.
set_option maxHeartbeats 1000000 in
private lemma largest_le_six {a b c m : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hm : 0 < m)
    (hs : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ = (m : ℚ)) : c ≤ 6 := by
  by_contra! hlarge
  have hc : 0 < (c : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < c by omega))
  have h7 := invNat_le (x := 7) (y := c) (by decide) (by omega)
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have ha3 : a ≤ 3 := by
    by_contra! h
    have hA := invNat_le (x := 4) (y := a) (by decide) (by omega)
    have hB := invNat_le (x := 4) (y := b) (by decide) (by omega)
    norm_num at hA hB h7
    linarith
  have hb4 : b ≤ 4 := by
    by_contra! h
    have hB := invNat_le (x := 5) (y := b) (by decide) (by omega)
    norm_num at hB h7
    by_cases hA : a = 1
    · subst a
      have hbp : 0 < (b : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < b by omega))
      norm_num at hs
      have hmgt : (1 : ℚ) < (m : ℚ) := by linarith
      have hm2 : (2 : ℚ) ≤ (m : ℚ) := by
        have hn : 1 < m := by exact_mod_cast hmgt
        exact_mod_cast (show 2 ≤ m by omega)
      linarith
    · have hA' := invNat_le (x := 2) (y := a) (by decide) (by omega)
      norm_num at hA'
      linarith
  have hm3 : m ≤ 3 := by
    have hA := invNat_le (x := 1) (y := a) (by decide) (by omega)
    have hB := invNat_le (x := 1) (y := b) (by decide) (by omega)
    have hC := invNat_le (x := 1) (y := c) (by decide) (by omega)
    norm_num at hA hB hC
    have h : (m : ℚ) ≤ 3 := by linarith
    exact_mod_cast h
  have hb : 0 < b := by omega
  norm_num at h7
  interval_cases a <;> interval_cases b <;> interval_cases m <;>
    norm_num at hs <;> first | omega | linarith only [hs, hc, h7]

private lemma third_le_six {a b c m : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m)
    (hs : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ = (m : ℚ)) : c ≤ 6 := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact largest_le_six ha hab hbc hm hs
    · by_cases hac : a ≤ c
      · exact (show c ≤ b by omega).trans (largest_le_six ha hac (by omega) hm
          (by simpa only [add_assoc, add_comm, add_left_comm] using hs))
      · exact (show c ≤ b by omega).trans (largest_le_six hc (by omega) hab hm
          (by simpa only [add_assoc, add_comm, add_left_comm] using hs))
  · by_cases hac : a ≤ c
    · exact largest_le_six hb (by omega) hac hm (by simpa only [add_assoc, add_comm, add_left_comm] using hs)
    · by_cases hbc : b ≤ c
      · exact (show c ≤ a by omega).trans (largest_le_six hb hbc (by omega) hm
          (by simpa only [add_assoc, add_comm, add_left_comm] using hs))
      · exact (show c ≤ a by omega).trans (largest_le_six hc (by omega) (show b ≤ a by omega) hm
          (by simpa only [add_assoc, add_comm, add_left_comm] using hs))

private lemma singleton_sum (x y : ℕ+) (h : x = y) :
    (∑ t ∈ Set.Icc x y, (t⁻¹ : ℚ)) = ((x : ℕ) : ℚ)⁻¹ := by
  subst y
  have hx : (Set.Icc x x).toFinset = {x} := by
    ext t
    simp only [Set.mem_toFinset, Set.Icc_self, Set.mem_singleton_iff, Finset.mem_singleton]
  rw [hx, Finset.sum_singleton]

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_exists_k_gt_2_R2.H1 := by
  classical
  unfold OMA.R_Erdos288_erdos_288_variants_exists_k_gt_2_R2.H1
  let s : Set ℕ+ := Set.Icc 1 6
  have hf : s.Finite := Set.finite_Icc _ _
  refine (Set.Finite.pi' (fun _ : Fin 3 => hf.prod hf)).subset ?_
  intro I hI
  obtain ⟨he, n, hn⟩ := hI
  let d (j : Fin 3) : ℕ := ((I j).1 : ℕ)
  have hp (j : Fin 3) : 0 < d j := (I j).1.property
  have hs : (∑ j : Fin 3, (d j : ℚ)⁻¹) = ((n : ℕ) : ℚ) := by
    rw [← hn]
    exact Finset.sum_congr rfl (fun j _ => (singleton_sum _ _ (he j)).symm)
  rw [Fin.sum_univ_three] at hs
  have h0 : d 0 ≤ 6 := by
    refine third_le_six (hp 1) (hp 2) (hp 0) n.property ?_
    calc
      _ = (d 0 : ℚ)⁻¹ + (d 1 : ℚ)⁻¹ + (d 2 : ℚ)⁻¹ := by ac_rfl
      _ = _ := hs
  have h1 : d 1 ≤ 6 := by
    refine third_le_six (hp 0) (hp 2) (hp 1) n.property ?_
    calc
      _ = (d 0 : ℚ)⁻¹ + (d 1 : ℚ)⁻¹ + (d 2 : ℚ)⁻¹ := by ac_rfl
      _ = _ := hs
  have h2 : d 2 ≤ 6 := third_le_six (hp 0) (hp 1) (hp 2) n.property hs
  intro j
  have hj : d j ≤ 6 := by fin_cases j <;> assumption
  have hmem : (I j).1 ∈ s := ⟨(show 1 ≤ d j by have := hp j; omega), hj⟩
  exact ⟨hmem, he j ▸ hmem⟩
