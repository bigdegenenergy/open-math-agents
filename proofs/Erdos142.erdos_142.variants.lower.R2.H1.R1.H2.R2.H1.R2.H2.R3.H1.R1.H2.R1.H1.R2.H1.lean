import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R2

namespace OMA.Erdos142BlockBound

open Finset

/-- An AP-free set has no `k` terms `a, a + d, …` with `0 < d`. -/
lemma no_ap_of_free {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hA : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  rintro ⟨a, d, hd, hterms⟩
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x; simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)

/-- Each block of four consecutive integers misses a point of a 4-AP-free set. -/
lemma block_bound {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ (S : Set ℕ)) :
    4 * S.card ≤ 3 * (N + 3) := by
  let g : ℕ → ℕ := fun x => (x - 1) / 4
  have hfib : ∀ j ∈ S.image g, (S.filter (fun x => g x = j)).card ≤ 3 := by
    intro j _
    by_contra hlt
    push_neg at hlt
    have hsub : S.filter (fun x => g x = j) ⊆ Finset.Icc (4 * j + 1) (4 * j + 4) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := (Finset.mem_Icc.mp (hS hx.1)).1
      have h2 := hx.2
      simp only [g] at h2
      rw [Finset.mem_Icc]; omega
    have hc : (Finset.Icc (4 * j + 1) (4 * j + 4)).card = 4 := by
      rw [Nat.card_Icc]; omega
    have heq : S.filter (fun x => g x = j) = Finset.Icc (4 * j + 1) (4 * j + 4) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    apply hno
    refine ⟨4 * j + 1, 1, by norm_num, fun i hi => ?_⟩
    have hm : 4 * j + 1 + i * 1 ∈ S.filter (fun x => g x = j) := by
      rw [heq, Finset.mem_Icc]; omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp hm).1
  have h1 : S.card ≤ 3 * (S.image g).card := by
    rw [Finset.card_eq_sum_card_image g S]
    calc ∑ j ∈ S.image g, (S.filter (fun x => g x = j)).card
        ≤ ∑ _j ∈ S.image g, 3 := Finset.sum_le_sum hfib
      _ = 3 * (S.image g).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : S.image g ⊆ Finset.range ((N + 3) / 4) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    have := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_range]; simp only [g]; omega
  have h3 := Finset.card_le_card h2
  rw [Finset.card_range] at h3
  have h4 : 4 * ((N + 3) / 4) ≤ N + 3 := Nat.mul_div_le (N + 3) 4
  omega

lemma natCast_inj_of_lt {p x y : ℕ} (hx : x < p) (hy : y < p)
    (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

end OMA.Erdos142BlockBound

open OMA.Erdos142BlockBound in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R2.H1
  intro N hN S hS hfree
  have hno := no_ap_of_free (k := 4) (by norm_num) (by exact_mod_cast hfree)
  refine ⟨block_bound hS hno, ?_⟩
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hle' : p ≤ 4 * N := by omega
  have hmemlt : ∀ x ∈ S, x < p := fun x hx => by
    have := Finset.mem_Icc.mp (hS hx); omega
  have hmem1 : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hS hx)
  refine ⟨p, hp, hlt, hle', ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact natCast_inj_of_lt (hmemlt x hx) (hmemlt y hy) hxy
  · rintro ⟨a, d, hd, hap⟩
    obtain ⟨x0, hx0S, hx0⟩ := Finset.mem_image.mp (hap 0 (by norm_num))
    obtain ⟨x1, hx1S, hx1⟩ := Finset.mem_image.mp (hap 1 (by norm_num))
    obtain ⟨x2, hx2S, hx2⟩ := Finset.mem_image.mp (hap 2 (by norm_num))
    obtain ⟨x3, hx3S, hx3⟩ := Finset.mem_image.mp (hap 3 (by norm_num))
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero] at hx0 hx1 hx2 hx3
    have b0 := hmem1 x0 hx0S
    have b1 := hmem1 x1 hx1S
    have b2 := hmem1 x2 hx2S
    have b3 := hmem1 x3 hx3S
    have e1 : x0 + x2 = 2 * x1 := by
      apply natCast_inj_of_lt (p := p) (by omega) (by omega)
      push_cast
      linear_combination hx0 + hx2 - 2 * hx1
    have e2 : x1 + x3 = 2 * x2 := by
      apply natCast_inj_of_lt (p := p) (by omega) (by omega)
      push_cast
      linear_combination hx1 + hx3 - 2 * hx2
    have hne : x0 ≠ x1 := by
      rintro rfl
      apply hd
      linear_combination hx0 - hx1
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hno
      refine ⟨x0, x1 - x0, by omega, fun i hi => ?_⟩
      interval_cases i
      · rw [Finset.mem_coe]; convert hx0S using 1; omega
      · rw [Finset.mem_coe]; convert hx1S using 1; omega
      · rw [Finset.mem_coe]; convert hx2S using 1; omega
      · rw [Finset.mem_coe]; convert hx3S using 1; omega
    · apply hno
      refine ⟨x3, x0 - x1, by omega, fun i hi => ?_⟩
      interval_cases i
      · rw [Finset.mem_coe]; convert hx3S using 1; omega
      · rw [Finset.mem_coe]; convert hx2S using 1; omega
      · rw [Finset.mem_coe]; convert hx1S using 1; omega
      · rw [Finset.mem_coe]; convert hx0S using 1; omega
