import OMAStatements.S_mo_331989
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.Data.Nat.Prime.Infinite

open OMA.S_mo_331989 PrimeSpectrum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331989.main) := by
  intro h
  let p : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  have hm : (⊥ : Ideal ℤ).primeCompl = nonZeroDivisors ℤ := by
    ext x
    rw [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero]
    simp
  letI : IsLocalization (⊥ : Ideal ℤ).primeCompl ℚ := by
    rw [hm]
    exact Rat.isFractionRing
  have hl := h ℤ ℚ (⊥ : Ideal ℤ)
  have hp (q : PrimeSpectrum ℚ) : comap (algebraMap ℤ ℚ) q = p := by
    apply PrimeSpectrum.ext
    rw [comap_asIdeal, Ideal.eq_bot_of_prime q.asIdeal]
    change Ideal.comap (algebraMap ℤ ℚ) ⊥ = ⊥
    ext x
    simp only [Ideal.mem_comap, Submodule.mem_bot]
    exact IsFractionRing.to_map_eq_zero_iff
  have hr : Set.range (comap (algebraMap ℤ ℚ)) = {p} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, rfl⟩
      exact Set.mem_singleton_iff.mpr (hp q)
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨⟨⊥, Ideal.isPrime_bot⟩, hp _⟩
  rw [hr] at hl
  obtain ⟨U, Z, hU, hZ, hUZ⟩ := hl
  have hd : closure ({p} : Set (PrimeSpectrum ℤ)) = Set.univ := by
    rw [PrimeSpectrum.closure_singleton]
    exact zeroLocus_bot
  have hz : Z = Set.univ := by
    apply Set.univ_subset_iff.mp
    rw [← hd]
    apply closure_minimal _ hZ
    rw [hUZ]
    exact Set.inter_subset_right
  rw [hz, Set.inter_univ] at hUZ
  have ho : IsOpen ({p} : Set (PrimeSpectrum ℤ)) := hUZ ▸ hU
  obtain ⟨_, ⟨f, rfl⟩, hpf, hf⟩ :=
    isTopologicalBasis_basic_opens.isOpen_iff.mp ho p (Set.mem_singleton p)
  have hf0 : f ≠ 0 := by
    simpa [p, mem_basicOpen] using hpf
  obtain ⟨n, hn, hnp⟩ := Nat.exists_infinite_primes (f.natAbs + 1)
  let q : PrimeSpectrum ℤ :=
    ⟨Ideal.span {(n : ℤ)}, Ideal.isPrime_int_iff.mpr (Or.inr ⟨n, hnp, rfl⟩)⟩
  have hqf : q ∈ basicOpen f := by
    rw [mem_basicOpen]
    change f ∉ Ideal.span {(n : ℤ)}
    intro H
    have hn_dvd : n ∣ f.natAbs := by
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      exact Ideal.mem_span_singleton.mp H
    exact (Nat.not_le_of_gt (Nat.lt_of_succ_le hn))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hf0) hn_dvd)
  have hqp := Set.mem_singleton_iff.mp (hf hqf)
  have hmem : (n : ℤ) ∈ q.asIdeal := Ideal.mem_span_singleton_self _
  rw [hqp] at hmem
  have hn0 : (n : ℤ) = 0 := by
    simpa only [Submodule.mem_bot] using (show (n : ℤ) ∈ (⊥ : Ideal ℤ) from hmem)
  exact hnp.ne_zero (Int.ofNat_eq_zero.mp hn0)
