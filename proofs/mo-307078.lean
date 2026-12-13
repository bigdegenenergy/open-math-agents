import OMAStatements.S_mo_307078
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Data.Finset.Max

open OMA.S_mo_307078 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_307078.main := by
  constructor
  · intro P hodd
    by_contra hn
    have noRoot (y : ℝ) (hy : P.IsRoot y) : False := hn ⟨y, hy⟩
    have hleft : ∀ y, P.IsRoot y → (0 : ℝ) < y := fun y hy => (noRoot y hy).elim
    have hright : ∀ y, P.IsRoot y → y < (0 : ℝ) := fun y hy => (noRoot y hy).elim
    have hsign : (P.natDegree : ℤ).negOnePow = -1 :=
      Int.negOnePow_odd _ ((Int.odd_coe_nat _).mpr hodd)
    rcases le_total 0 P.leadingCoeff with hlc | hlc
    · have hp := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hright hlc
      have hn' := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hleft hlc
      have hn'' : 0 < -P.eval 0 := by simpa [hsign] using hn'
      exact (not_lt_of_ge hp.le) (neg_pos.mp hn'')
    · have hn' := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hright hlc
      have hp := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos hleft hlc
      have hp' : -P.eval 0 < 0 := by simpa [hsign] using hp
      exact (not_lt_of_ge (neg_lt_zero.mp hp').le) hn'
  · intro R _ _ _ P hP hex
    let s := P.roots.toFinset
    have mem (x : R) : x ∈ s ↔ P.eval x = 0 :=
      Multiset.mem_toFinset.trans (Polynomial.mem_roots hP)
    obtain ⟨a, ha⟩ := hex
    have hs : s.Nonempty := ⟨a, (mem a).mpr ha⟩
    let r := s.min' hs
    have hr : P.eval r = 0 := (mem r).mp (s.min'_mem hs)
    have hmin (x : R) (hx : P.eval x = 0) : r ≤ x :=
      s.min'_le x ((mem x).mpr hx)
    exact ⟨r, ⟨hr, hmin⟩, fun x hx => le_antisymm (hx.2 r hr) (hmin x hx.1)⟩
