import OMAStatements.S_erdos_335

open OMA.S_erdos_335 Filter Topology Set

private def residue (r : ℕ) : Set ℕ := {n | n % 5 = r}

private theorem residue_count (r n : ℕ) (hr : r < 5) :
    (residue r ∩ Iio n).ncard = (n + 4 - r) / 5 := by
  rw [← Set.ncard_Iio_nat ((n + 4 - r) / 5)]
  apply Set.ncard_congr (fun a _ => a / 5)
  · intro a ha
    change a % 5 = r ∧ a < n at ha
    change a / 5 < (n + 4 - r) / 5
    omega
  · intro a b ha hb hab
    change a % 5 = r ∧ a < n at ha
    change b % 5 = r ∧ b < n at hb
    omega
  · intro b hb
    change b < (n + 4 - r) / 5 at hb
    have h : 5 * b + r ∈ residue r ∩ Iio n := by
      change (5 * b + r) % 5 = r ∧ 5 * b + r < n
      omega
    exact ⟨5 * b + r, h, by omega⟩

private theorem residue_density (r : ℕ) (hr : r < 5) :
    HasDensity (residue r) (1 / 5) := by
  unfold HasDensity
  simp_rw [residue_count r _ hr]
  have ht := tendsto_const_div_atTop_nhds_zero_nat (5 : ℝ)
  have hl : Tendsto (fun n : ℕ => (1 / 5 : ℝ) - 5 / n) atTop (𝓝 (1 / 5)) := by
    simpa using (tendsto_const_nhds (x := (1 / 5 : ℝ))).sub ht
  have hu : Tendsto (fun n : ℕ => (1 / 5 : ℝ) + 5 / n) atTop (𝓝 (1 / 5)) := by
    simpa using (tendsto_const_nhds (x := (1 / 5 : ℝ))).add ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h : n ≤ 5 * ((n + 4 - r) / 5) + 5 := by omega
    have h' : (n : ℝ) ≤ 5 * (((n + 4 - r) / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ hn').2
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h : 5 * ((n + 4 - r) / 5) ≤ n + 5 := by omega
    have h' : 5 * (((n + 4 - r) / 5 : ℕ) : ℝ) ≤ (n : ℝ) + 5 := by exact_mod_cast h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hn').2
    field_simp
    linarith

private theorem density_union {S T : Set ℕ} {x y : ℝ}
    (hd : Disjoint S T) (hs : HasDensity S x) (ht : HasDensity T y) :
    HasDensity (S ∪ T) (x + y) := by
  unfold HasDensity at *
  have he (n : ℕ) : ((S ∪ T) ∩ Iio n).ncard =
      (S ∩ Iio n).ncard + (T ∩ Iio n).ncard := by
    rw [Set.union_inter_distrib_right]
    exact Set.ncard_union_eq
      (hd.mono inter_subset_left inter_subset_left)
      ((finite_Iio n).subset inter_subset_right)
      ((finite_Iio n).subset inter_subset_right)
  simpa only [he, Nat.cast_add, add_div] using hs.add ht

private theorem residues_disjoint {r s : ℕ} (h : r ≠ s) :
    Disjoint (residue r) (residue s) := by
  rw [Set.disjoint_left]
  intro n hn hm
  change n % 5 = r at hn
  change n % 5 = s at hm
  omega

theorem OMA.solution : type_of% @OMA.S_erdos_335.main := by
  have ha : A = residue 0 ∪ residue 1 := rfl
  have hb : B = residue 0 ∪ residue 2 := rfl
  have h0 := residue_density 0 (by decide)
  have h1 := residue_density 1 (by decide)
  have h2 := residue_density 2 (by decide)
  have h3 := residue_density 3 (by decide)
  have da := density_union (residues_disjoint (by decide : 0 ≠ 1)) h0 h1
  have db := density_union (residues_disjoint (by decide : 0 ≠ 2)) h0 h2
  rw [ha, hb]
  constructor
  · convert da using 1 <;> norm_num
  constructor
  · convert db using 1 <;> norm_num
  have he : Set.image2 (· + ·) (residue 0 ∪ residue 1)
      (residue 0 ∪ residue 2) = (residue 0 ∪ residue 1) ∪ (residue 2 ∪ residue 3) := by
    ext n
    simp only [Set.mem_image2, Set.mem_union, residue, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      omega
    · intro h
      rcases h with (h | h) | (h | h)
      · exact ⟨n, Or.inl h, 0, Or.inl rfl, by omega⟩
      · exact ⟨n, Or.inr h, 0, Or.inl rfl, by omega⟩
      · exact ⟨n - 2, Or.inl (by omega), 2, Or.inr rfl, by omega⟩
      · exact ⟨n - 2, Or.inr (by omega), 2, Or.inr rfl, by omega⟩
  rw [he]
  have dc := density_union (residues_disjoint (by decide : 2 ≠ 3)) h2 h3
  have hd : Disjoint (residue 0 ∪ residue 1) (residue 2 ∪ residue 3) := by
    rw [Set.disjoint_left]
    intro n hn hm
    change n % 5 = 0 ∨ n % 5 = 1 at hn
    change n % 5 = 2 ∨ n % 5 = 3 at hm
    omega
  convert density_union hd da dc using 1 <;> norm_num
