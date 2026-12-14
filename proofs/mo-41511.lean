import OMAStatements.S_mo_41511

open OMA.S_mo_41511

namespace OMA.P_mo_41511

lemma prime_square : primeAboveTwo ^ 2 = Ideal.span ({(2 : R)} : Set R) := by
  let s : R := ⟨1, 1⟩
  change Ideal.span ({(2 : R), s} : Set R) ^ 2 = _
  rw [pow_two, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    change z ∈ Ideal.span ({(2 : R)} : Set R)
    rw [Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨s, rfl⟩
    · exact ⟨s, mul_comm s 2⟩
    · exact ⟨⟨-2, 1⟩, by decide⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h₁ : (2 : R) * 2 ∈ Ideal.span ({2 * 2, 2 * s, s * 2, s * s} : Set R) :=
      Ideal.subset_span (by simp)
    have h₂ : (2 : R) * s ∈ Ideal.span ({2 * 2, 2 * s, s * 2, s * s} : Set R) :=
      Ideal.subset_span (by simp)
    have h₃ : s * s ∈ Ideal.span ({2 * 2, 2 * s, s * 2, s * s} : Set R) :=
      Ideal.subset_span (by simp)
    rw [show (2 : R) = (2 * 2 + 2 * 2) + (s * s - 2 * s) by decide]
    exact Ideal.add_mem _ (Ideal.add_mem _ h₁ h₁) (Ideal.sub_mem _ h₃ h₂)

lemma norm_dvd {a b : R} (h : a ∣ b) : a.norm ∣ b.norm := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.norm, Zsqrtd.norm_mul a c⟩

lemma prime_nonprincipal : ¬ primeAboveTwo.IsPrincipal := by
  intro hp
  obtain ⟨z, hz⟩ := hp.principal
  change primeAboveTwo = Ideal.span ({z} : Set R) at hz
  have heq : Ideal.span ({z ^ 2} : Set R) = Ideal.span ({(2 : R)} : Set R) := by
    simpa only [hz, Ideal.span_singleton_pow] using prime_square
  have hn : (z ^ 2).norm = (2 : R).norm :=
    Int.dvd_antisymm (Zsqrtd.norm_nonneg (by decide) _) (Zsqrtd.norm_nonneg (by decide) _)
      (norm_dvd (Ideal.span_singleton_le_span_singleton.mp heq.ge))
      (norm_dvd (Ideal.span_singleton_le_span_singleton.mp heq.le))
  rw [pow_two, Zsqrtd.norm_mul] at hn
  change z.norm * z.norm = 2 * 2 at hn
  rcases mul_self_eq_mul_self_iff.mp hn with h | h
  · change z.re * z.re - (-5) * z.im * z.im = 2 at h
    have hi : z.im = 0 := by
      by_contra hne
      have hpos : 0 < z.im * z.im := mul_self_pos.mpr hne
      have hlarge : 1 ≤ z.im * z.im := by omega
      nlinarith [mul_self_nonneg z.re]
    rw [hi] at h
    have hlo : -1 ≤ z.re := by nlinarith
    have hhi : z.re ≤ 1 := by nlinarith
    interval_cases z.re <;> norm_num at h
  · have hnonneg := Zsqrtd.norm_nonneg (by decide : (-5 : ℤ) ≤ 0) z
    omega

lemma unit_real (u : Rˣ) : (u : R).re = 1 ∨ (u : R).re = -1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-5 : ℤ) ≤ 0) (u : R)).mpr u.isUnit
  change (u : R).re * (u : R).re - (-5) * (u : R).im * (u : R).im = 1 at h
  have hi : (u : R).im = 0 := by
    by_contra hne
    have hpos : 0 < (u : R).im * (u : R).im := mul_self_pos.mpr hne
    have hlarge : 1 ≤ (u : R).im * (u : R).im := by omega
    nlinarith [mul_self_nonneg (u : R).re]
  apply mul_self_eq_mul_self_iff.mp
  simpa [hi] using h

lemma square_real_mod_four (a b : ℤ) : (a * a + (-5) * b * b) % 4 ≠ 2 := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Int.add_emod, mul_assoc (-5) b b, Int.mul_emod a a 4,
    Int.mul_emod (-5) (b * b) 4, Int.mul_emod b b 4]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    norm_num [ha, hb]

end OMA.P_mo_41511

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41511.main) := by
  open OMA.P_mo_41511 in
  intro h
  obtain ⟨u, x, y, he⟩ := h prime_nonprincipal 2 prime_square.symm
  have hre : (u : R).re * 2 = x.re * x.re + (-5) * x.im * x.im + 4 * y.re := by
    simpa [pow_two] using congrArg (fun z : R => z.re) he
  have hmod : (x.re * x.re + (-5) * x.im * x.im) % 4 = 2 := by
    have hrem := congrArg (fun n : ℤ => n % 4) hre
    rw [Int.add_mul_emod_self_left] at hrem
    rcases unit_real u with hu | hu <;> rw [hu] at hrem <;> exact hrem.symm
  exact square_real_mod_four x.re x.im hmod
