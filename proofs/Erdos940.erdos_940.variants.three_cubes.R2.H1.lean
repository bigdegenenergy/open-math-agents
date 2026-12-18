import OMAReductions.R_Erdos940_erdos_940_variants_three_cubes_R2

/-! # Density zero for sums of cubes with at most two distinct bases -/

-- Credit: @bigdegenenergy

open Filter
open scoped Topology

private noncomputable def cubeRoot (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 3 : ℝ)

private theorem cubeRoot_nonneg (N : ℕ) : 0 ≤ cubeRoot N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

private theorem cubeRoot_cubed (N : ℕ) : cubeRoot N ^ 3 = (N : ℝ) := by
  unfold cubeRoot
  convert Real.rpow_inv_natCast_pow (x := (N : ℝ)) (Nat.cast_nonneg N)
    (n := 3) (by decide) using 1 <;> norm_num [one_div]

private theorem base_le_floor_cubeRoot {a N : ℕ} (ha : a ^ 3 ≤ N) :
    a ≤ ⌊cubeRoot N⌋₊ := by
  apply Nat.le_floor
  have hc : (a : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast ha
  rw [← cubeRoot_cubed N] at hc
  by_contra! h
  have hh : cubeRoot N ^ 3 < (a : ℝ) ^ 3 := by gcongr; exact cubeRoot_nonneg N
  exact (not_lt_of_ge hc) hh

private theorem count_bound (N : ℕ) :
    ({n : ℕ | ∃ a b : ℕ, n = a ^ 3 + b ^ 3 ∨ n = a ^ 3 + a ^ 3 + b ^ 3}
      ∩ Set.Iio N).ncard ≤ 2 * (⌊cubeRoot N⌋₊ + 1) ^ 2 := by
  classical
  let R := Finset.range (⌊cubeRoot N⌋₊ + 1)
  let P := R ×ˢ R
  let f : ℕ × ℕ → ℕ := fun p => p.1 ^ 3 + p.2 ^ 3
  let g : ℕ × ℕ → ℕ := fun p => p.1 ^ 3 + p.1 ^ 3 + p.2 ^ 3
  have hcard : P.card = (⌊cubeRoot N⌋₊ + 1) ^ 2 := by simp [P, R, pow_two]
  have hsub :
      {n : ℕ | ∃ a b : ℕ, n = a ^ 3 + b ^ 3 ∨ n = a ^ 3 + a ^ 3 + b ^ 3}
        ∩ Set.Iio N ⊆ (↑(P.image f ∪ P.image g) : Set ℕ) := by
    rintro n ⟨⟨a, b, h⟩, hn⟩
    have hn' : n < N := hn
    have ha : a ^ 3 ≤ N := by rcases h with h | h <;> omega
    have hb : b ^ 3 ≤ N := by rcases h with h | h <;> omega
    have hp : (a, b) ∈ P := by
      simp only [P, R, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (base_le_floor_cubeRoot ha),
        Nat.lt_succ_of_le (base_le_floor_cubeRoot hb)⟩
    rw [Finset.mem_coe, Finset.mem_union]
    exact h.elim (fun he => Or.inl (Finset.mem_image.mpr ⟨(a, b), hp, he.symm⟩))
      (fun he => Or.inr (Finset.mem_image.mpr ⟨(a, b), hp, he.symm⟩))
  calc
    _ ≤ (↑(P.image f ∪ P.image g) : Set ℕ).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ (P.image f).card + (P.image g).card := by
      rw [Set.ncard_coe_finset]
      exact Finset.card_union_le _ _
    _ ≤ P.card + P.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by rw [hcard, two_mul]

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_cubes_R2.H1 := by
  simp only [OMA.R_Erdos940_erdos_940_variants_three_cubes_R2.H1,
    Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  have hr : Tendsto cubeRoot atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hr.const_div_atTop (8 : ℝ)) (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (1 : ℝ))] with N hrN
  change 1 ≤ cubeRoot N at hrN
  have hpos : 0 < cubeRoot N := lt_of_lt_of_le zero_lt_one hrN
  have hfloor : (⌊cubeRoot N⌋₊ : ℝ) + 1 ≤ 2 * cubeRoot N := by
    linarith [Nat.floor_le (cubeRoot_nonneg N)]
  have hc := count_bound N
  have hc' : ((({n : ℕ | ∃ a b : ℕ, n = a ^ 3 + b ^ 3 ∨ n = a ^ 3 + a ^ 3 + b ^ 3}
      ∩ Set.Iio N).ncard : ℕ) : ℝ) ≤ 2 * ((⌊cubeRoot N⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast hc
  calc
    _ ≤ (2 * ((⌊cubeRoot N⌋₊ : ℝ) + 1) ^ 2) / N :=
      div_le_div_of_nonneg_right hc' (Nat.cast_nonneg N)
    _ ≤ (8 * cubeRoot N ^ 2) / N := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      have hs : ((⌊cubeRoot N⌋₊ : ℝ) + 1) ^ 2 ≤ (2 * cubeRoot N) ^ 2 := by
        gcongr
      nlinarith only [hs]
    _ = 8 / cubeRoot N := by
      rw [← cubeRoot_cubed N]
      field_simp [ne_of_gt hpos]
