import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R3
import Mathlib.NumberTheory.SumTwoSquares

/- Credit: @bigdegenenergy. -/

private lemma square_full (a : ℕ) : (2).Full (a ^ 2) := by
  intro p hp
  exact pow_dvd_pow_of_dvd
    ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)) 2

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_powerful_R3.H1 := by
  intro n hn
  obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.mpr hn
  refine ⟨a ^ 2 ::ₘ b ^ 2 ::ₘ 0, by simp, ?_, ?_⟩
  · intro s hs
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hs
    rcases hs with rfl | rfl
    · exact square_full a
    · exact square_full b
  · simpa using hab
