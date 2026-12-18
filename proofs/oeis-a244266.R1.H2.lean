import OMAReductions.R_oeis_a244266_R1

/-!
# `oeis-a244266.R1.H2`: the finite pattern construction

For `k > 0` put `E = 2^k`, `M = (E!)^2`, `D = 4 M 2^k`, and `N = count Prime (D+1)`.

* Prime offsets: `H = {4 M 2^i : i < k}`. Test offsets: `T = {2 M (2^i + 2^j) : i ≠ j < k}`
  (the midpoints; `2^i + 2^j` is never `2^(l+1)` for `i ≠ j`, so `H` and `T` are disjoint).
* Residues: `v p = 1` for `p ≤ E` (then `p^2 ∣ M` divides every offset); for a prime
  `q = nth Prime (N+u)` with `u ≤ D`, `u ∉ H`, put `v q = q - u` (it marks `u`);
  every other prime gets `v p = 0` (`p` is coprime to `2M` and `p^2 > 2^(k+1)`).
-/

namespace OMA.A244266H2

open Finset

theorem two_pow_add_ne {i j l : ℕ} (hij : i < j) : 2 ^ i + 2 ^ j ≠ 2 ^ (l + 1) := by
  intro h
  have hj : 2 ^ j < 2 ^ (l + 1) := by have := Nat.one_le_two_pow (n := i); omega
  have hjl : j < l + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hj
  have e1 : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (l + 1) = 2 ^ i * 2 ^ (l + 1 - i) := by rw [← pow_add]; congr 1; omega
  rw [e1, e2] at h
  have h' : 1 + 2 ^ (j - i) = 2 ^ (l + 1 - i) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i)
    rw [mul_add, mul_one]; exact h
  have hodd : ¬ 2 ∣ 1 + 2 ^ (j - i) := by
    have : 2 ∣ 2 ^ (j - i) := dvd_pow_self 2 (by omega)
    omega
  rcases Nat.eq_zero_or_pos (l + 1 - i) with h0 | hpos
  · rw [h0, pow_zero] at h'
    have := Nat.one_le_two_pow (n := j - i); omega
  · exact hodd (by rw [h']; exact dvd_pow_self 2 (by omega))

theorem main : OMA.R_oeis_a244266_R1.H2 := by
  classical
  intro k hk
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (E.factorial) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 4 * M * 2 ^ k := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Nat.count Nat.Prime (D + 1) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset ℕ, H = (range k).image (fun i => 4 * M * 2 ^ i) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      T = (range k).offDiag.image (fun ij => 2 * M * (2 ^ ij.1 + 2 ^ ij.2)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ, v = fun p =>
      if p ≤ E then 1
      else if D < p ∧ Nat.count Nat.Prime p - N ≤ D ∧ Nat.count Nat.Prime p - N ∉ H
        then p - (Nat.count Nat.Prime p - N) else 0 := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; positivity
  have hEpos : 2 ≤ E := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [hE]; simpa using this
  have hED : E ≤ D := by
    rw [hD, hE]
    have h1 : 1 ≤ 4 * M := by omega
    calc 2 ^ k = 1 * 2 ^ k := (one_mul _).symm
      _ ≤ 4 * M * 2 ^ k := Nat.mul_le_mul_right _ h1
  have hinf := Nat.infinite_setOfPred_prime
  have hHmem : ∀ h ∈ H, ∃ i < k, h = 4 * M * 2 ^ i := by
    intro h hh; rw [hH, mem_image] at hh
    obtain ⟨i, hi, rfl⟩ := hh; exact ⟨i, mem_range.1 hi, rfl⟩
  have hTmem : ∀ z ∈ T, ∃ i < k, ∃ j < k, i ≠ j ∧ z = 2 * M * (2 ^ i + 2 ^ j) := by
    intro z hz; rw [hT, mem_image] at hz
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hz
    rw [mem_offDiag] at hij
    exact ⟨i, mem_range.1 hij.1, j, mem_range.1 hij.2.1, hij.2.2, rfl⟩
  have hpowle : ∀ i < k, 2 ^ i ≤ 2 ^ k := fun i hi => Nat.pow_le_pow_right (by norm_num) hi.le
  have hHle : ∀ h ∈ H, h ≤ D := by
    intro h hh; obtain ⟨i, hi, rfl⟩ := hHmem h hh
    rw [hD]; exact Nat.mul_le_mul_left _ (hpowle i hi)
  have hTle : ∀ z ∈ T, z ≤ D := by
    intro z hz; obtain ⟨i, hi, j, hj, -, rfl⟩ := hTmem z hz
    have := hpowle i hi; have := hpowle j hj
    have h2 : 2 * M * (2 ^ i + 2 ^ j) ≤ 2 * M * (2 ^ k + 2 ^ k) :=
      Nat.mul_le_mul_left _ (by omega)
    calc 2 * M * (2 ^ i + 2 ^ j) ≤ 2 * M * (2 ^ k + 2 ^ k) := h2
      _ = D := by rw [hD]; ring
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ E → p ^ 2 ∣ M := by
    intro p hp hpE
    rw [hM]; exact pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial hp).2 hpE) 2
  have hlarge : ∀ p : ℕ, p.Prime → E < p → Nat.Coprime (p ^ 2) (2 * M) := by
    intro p hp hpE
    apply Nat.Coprime.pow_left
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h2 | hMd
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · rw [hM] at hMd
      have := (Nat.Prime.dvd_factorial hp).1 (hp.dvd_of_dvd_pow hMd); omega
  have hsq : ∀ p : ℕ, 2 ≤ p → 2 * p ≤ p ^ 2 := by
    intro p hp; rw [pow_two]; exact Nat.mul_le_mul_right p hp
  have hcount : ∀ u : ℕ, Nat.count Nat.Prime (Nat.nth Nat.Prime (N + u)) - N = u := by
    intro u; rw [Nat.count_nth_of_infinite hinf]; omega
  have hbig : ∀ u : ℕ, D < Nat.nth Nat.Prime (N + u) := by
    intro u
    have h1 : D + 1 ≤ Nat.nth Nat.Prime N := by rw [hN]; exact Nat.le_nth_count hinf (D + 1)
    have h2 : Nat.nth Nat.Prime N ≤ Nat.nth Nat.Prime (N + u) :=
      Nat.nth_monotone hinf (by omega)
    omega
  refine ⟨H, T, D, Nat.nth Nat.Prime (N + D), v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- k ≤ H.card
    have hinj : Function.Injective (fun i : ℕ => 4 * M * 2 ^ i) := by
      intro a b hab
      have hab' : 4 * M * 2 ^ a = 4 * M * 2 ^ b := hab
      have : 2 ^ a = 2 ^ b := Nat.eq_of_mul_eq_mul_left (by omega) hab'
      exact Nat.pow_right_injective (le_refl 2) this
    rw [hH, card_image_of_injective _ hinj, card_range]
  · -- Disjoint H T
    rw [Finset.disjoint_left]
    intro x hxH hxT
    obtain ⟨l, -, rfl⟩ := hHmem x hxH
    obtain ⟨i, -, j, -, hij, hz⟩ := hTmem _ hxT
    have h2 : 2 ^ (l + 1) = 2 ^ i + 2 ^ j := by
      have : (2 * M) * 2 ^ (l + 1) = (2 * M) * (2 ^ i + 2 ^ j) := by
        calc (2 * M) * 2 ^ (l + 1) = 4 * M * 2 ^ l := by ring
          _ = 2 * M * (2 ^ i + 2 ^ j) := hz
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact two_pow_add_ne (l := l) h h2.symm
    · exact two_pow_add_ne (l := l) h (by omega)
  · -- admissibility
    intro p hp
    have hp2 := hp.two_le
    have hp2p := hsq p hp2
    by_cases hpE : p ≤ E
    · have hvp : v p = 1 := by simp [hv, hpE]
      have hsqM := hsmall p hp hpE
      have hpM : p ∣ M := dvd_trans (dvd_pow_self p (by norm_num)) hsqM
      refine ⟨fun h hh => ?_, fun z hz => ?_⟩
      · obtain ⟨i, -, rfl⟩ := hHmem h hh
        rw [hvp]; intro hd
        have h4 : p ∣ 4 * M * 2 ^ i := Dvd.dvd.mul_right (Dvd.dvd.mul_left hpM 4) _
        have h1 : p ∣ 1 := (Nat.dvd_add_right h4).1 (by rwa [add_comm] at hd)
        exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
      · obtain ⟨i, -, j, -, -, rfl⟩ := hTmem z hz
        rw [hvp]; intro hd
        have h4 : p ^ 2 ∣ 2 * M * (2 ^ i + 2 ^ j) :=
          Dvd.dvd.mul_right (Dvd.dvd.mul_left hsqM 2) _
        have h1 : p ^ 2 ∣ 1 := (Nat.dvd_add_right h4).1 (by rwa [add_comm] at hd)
        have := Nat.le_of_dvd (by norm_num) h1
        omega
    · replace hpE : E < p := Nat.lt_of_not_le hpE
      by_cases hc : D < p ∧ Nat.count Nat.Prime p - N ≤ D ∧ Nat.count Nat.Prime p - N ∉ H
      · have hvp : v p = p - (Nat.count Nat.Prime p - N) := by
          simp only [hv]; rw [if_neg (show ¬ p ≤ E by omega), if_pos hc]
        obtain ⟨hDp, hu, huH⟩ := hc
        generalize Nat.count Nat.Prime p - N = u at hvp hu huH
        refine ⟨fun h hh => ?_, fun z hz => ?_⟩
        · have hhD := hHle h hh
          rw [hvp]; intro hd
          obtain ⟨c, hc⟩ := hd
          have hc1 : c = 1 := by
            rcases Nat.lt_trichotomy c 1 with h0 | h1 | h2
            · have : c = 0 := by omega
              subst this; omega
            · exact h1
            · have : p * 2 ≤ p * c := Nat.mul_le_mul_left p h2
              omega
          subst hc1
          have : h = u := by omega
          exact huH (by rw [← this]; exact hh)
        · have hzD := hTle z hz
          rw [hvp]; intro hd
          have := Nat.le_of_dvd (by omega) hd
          omega
      · have hvp : v p = 0 := by
          simp only [hv]; rw [if_neg (show ¬ p ≤ E by omega), if_neg hc]
        have hcop := hlarge p hp hpE
        have hcop1 : Nat.Coprime p (2 * M) :=
          Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by norm_num)) hcop
        refine ⟨fun h hh => ?_, fun z hz => ?_⟩
        · obtain ⟨i, -, rfl⟩ := hHmem h hh
          rw [hvp, zero_add]; intro hd
          have h1 : p ∣ 2 * M * (2 * 2 ^ i) := by
            have e : 4 * M * 2 ^ i = 2 * M * (2 * 2 ^ i) := by ring
            rwa [e] at hd
          have h2 : p ∣ 2 * 2 ^ i := hcop1.dvd_of_dvd_mul_left h1
          have h3 : p ∣ 2 := by
            rw [← pow_succ'] at h2; exact hp.dvd_of_dvd_pow h2
          have := Nat.le_of_dvd (by norm_num) h3
          omega
        · obtain ⟨i, hi, j, hj, -, rfl⟩ := hTmem z hz
          rw [hvp, zero_add]; intro hd
          have h2 : p ^ 2 ∣ 2 ^ i + 2 ^ j := hcop.dvd_of_dvd_mul_left hd
          have hpos : 0 < 2 ^ i + 2 ^ j := by positivity
          have hle := Nat.le_of_dvd hpos h2
          have hi' : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hi
          have hj' : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hj
          have hkp : 2 ^ k < p := by rw [← hE]; exact hpE
          omega
  · -- offsets of H are at most D and divisible by 4
    intro h hh
    refine ⟨hHle h hh, ?_⟩
    obtain ⟨i, -, rfl⟩ := hHmem h hh
    exact Dvd.dvd.mul_right (Dvd.intro M rfl) _
  · -- every other position up to D is marked by a prime at most F
    intro u hu huH
    refine ⟨Nat.nth Nat.Prime (N + u), Nat.prime_nth_prime _, Nat.nth_monotone hinf (by omega), ?_⟩
    have hq := hbig u
    have hvq : v (Nat.nth Nat.Prime (N + u)) = Nat.nth Nat.Prime (N + u) - u := by
      simp only [hv]
      rw [if_neg (show ¬ Nat.nth Nat.Prime (N + u) ≤ E by omega), hcount u, if_pos ⟨hq, hu, huH⟩]
    rw [hvq, Nat.sub_add_cancel (show u ≤ Nat.nth Nat.Prime (N + u) by omega)]
  · -- midpoints
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := hHmem a ha
    obtain ⟨j, hj, rfl⟩ := hHmem b hb
    have hij : i ≠ j := by rintro rfl; exact hab rfl
    refine ⟨2 * M * (2 ^ i + 2 ^ j), ?_, by ring, ?_⟩
    · rw [hT, mem_image]
      exact ⟨(i, j), mem_offDiag.2 ⟨mem_range.2 hi, mem_range.2 hj, hij⟩, rfl⟩
    · exact Dvd.dvd.mul_right (Dvd.intro M rfl) _

end OMA.A244266H2

theorem OMA.solution : OMA.R_oeis_a244266_R1.H2 := OMA.A244266H2.main
