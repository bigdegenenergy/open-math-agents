import OMAStatements.S_mo_430794

open OMA.S_mo_430794
open scoped Pointwise
open PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_430794.main := by
  intro A B G _ _ _ _ _ _ _ _ _ _ _ p _ P _ _
  dsimp only
  let I := p.map (algebraMap A B)
  letI : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have hmap (Q : Ideal B) [Q.LiesOver p] : I ≤ Q :=
    Ideal.map_le_iff_le_comap.mpr (Q.over_def p).le
  have hmin : I.minimalPrimes = MulAction.orbit G P := by
    rw [Algebra.IsInvariant.orbit_eq_primesOver A B G p P]
    ext Q
    constructor
    · intro hQ
      letI : Q.IsPrime := hQ.isPrime
      obtain ⟨R, hRQ, hpR, hRp⟩ :=
        Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q
          (Ideal.map_le_iff_le_comap.mp hQ.le)
      letI : R.LiesOver p := hRp
      have heq : R = Q := le_antisymm hRQ (hQ.2 ⟨hpR, hmap R⟩ hRQ)
      exact ⟨hQ.isPrime, heq ▸ hRp⟩
    · intro hQ
      letI : Q.LiesOver p := hQ.2
      letI : Q.IsPrime := hQ.1
      simpa only [← Q.over_def p] using
        (Ideal.IsIntegral.mem_minimalPrimes_map_under (R := A) Q)
  refine ⟨hmin, ?_, ?_⟩
  · calc
      Nat.card (irreducibleComponents (zeroLocus (I : Set B))) =
          Nat.card I.minimalPrimes :=
        Nat.card_congr (Ideal.minimalPrimes.equivIrreducibleComponents I).toEquiv.symm
      _ = (MulAction.stabilizer G P).index := by
        rw [hmin, MulAction.index_stabilizer, Nat.card_coe_set_eq]
  · intro Q _ R _
    refine ⟨(zeroLocus_sup Q R).symm, ?_⟩
    rw [← zeroLocus_sup]
    exact zeroLocus_empty_iff_eq_top
