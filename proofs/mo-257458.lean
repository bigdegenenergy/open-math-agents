import OMAStatements.S_mo_257458

open OMA.S_mo_257458 LaurentPolynomial

namespace OMA.P_mo_257458

lemma coeff_trunc (i j : ℤ) (p : ℤ[T;T⁻¹]) (n : ℤ) :
    (degTrunc i j p).coeff n = if i ≤ n ∧ n ≤ j then p.coeff n else 0 := by
  unfold degTrunc
  simp_rw [← single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_apply']
  simp_rw [Finsupp.single_apply]
  by_cases h : i ≤ n ∧ n ≤ j
  · rw [if_pos h, Finset.sum_eq_single n, if_pos rfl]
    · intro k _ hkn
      rw [if_neg hkn]
    · intro hn
      have hz : p.coeff n = 0 := by
        by_contra hp
        exact hn (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hp, h⟩)
      simp [hz]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≠ n := by
      rintro rfl
      exact h (Finset.mem_filter.mp hk).2
    rw [if_neg hkn]

lemma trunc_eq_self {i j : ℤ} {p : ℤ[T;T⁻¹]} (hp : InRange i j p) :
    degTrunc i j p = p := by
  apply LaurentPolynomial.ext
  intro n
  rw [coeff_trunc]
  split_ifs with h
  · rfl
  · exact (not_not.mp (mt (hp n) h)).symm

lemma T_inRange {i j n : ℤ} (hn : i ≤ n ∧ n ≤ j) : InRange i j (T n) := by
  intro k hk
  by_cases h : n = k
  · simpa only [← h] using hn
  · exact (hk (by simp [T_apply, h])).elim

lemma trunc_T_out {i j n : ℤ} (hn : ¬ (i ≤ n ∧ n ≤ j)) :
    degTrunc i j (T n : ℤ[T;T⁻¹]) = 0 := by
  apply LaurentPolynomial.ext
  intro k
  rw [coeff_trunc]
  by_cases h : n = k
  · subst k
    simp [hn]
  · simp [T_apply, h]

lemma trunc_left {i j : ℤ} (ends : i = 0 ∨ j = 0)
    {a b c : ℤ[T;T⁻¹]} (ha : InRange i j a) (hb : InRange i j b)
    (hc : InRange i j c) :
    degTrunc i j (degTrunc i j (a * b) * c) = degTrunc i j ((a * b) * c) := by
  apply LaurentPolynomial.ext
  intro n
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hn
  · rw [AddMonoidAlgebra.coeff_mul_apply_right, AddMonoidAlgebra.coeff_mul_apply_right]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := hc k (Finsupp.mem_support_iff.mp hk)
    dsimp only
    rw [coeff_trunc]
    split_ifs with h
    · rfl
    · have hz : (a * b).coeff (n + -k) = 0 := by
        rw [AddMonoidAlgebra.coeff_mul]
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        dsimp only
        have hx' := ha x (Finsupp.mem_support_iff.mp hx)
        have hy' := hb y (Finsupp.mem_support_iff.mp hy)
        rw [if_neg]
        intro he
        rcases ends with hi | hj <;> omega
      rw [hz]
  · rfl

end OMA.P_mo_257458

open OMA.P_mo_257458

theorem OMA.solution : type_of% @OMA.S_mo_257458.main := by
  intro i j hij
  constructor
  · rintro ⟨hassoc, u, hrange, hu⟩
    have hunit := hu (T i) (T_inRange ⟨le_rfl, hij⟩)
    have hc := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) hunit
    change (degTrunc i j (u * T i)).coeff i = (T i : ℤ[T;T⁻¹]).coeff i at hc
    rw [coeff_trunc, if_pos ⟨le_rfl, hij⟩, T_apply, if_pos rfl, T,
      AddMonoidAlgebra.coeff_mul_single_apply] at hc
    rw [add_neg_cancel, mul_one] at hc
    have hz := hrange 0 (by rw [hc]; decide)
    by_contra hends
    have hi : i ≤ -1 := by omega
    have hj : 1 ≤ j := by omega
    have hminus : InRange i j (T (-1)) := T_inRange ⟨hi, by omega⟩
    have hplus : InRange i j (T 1) := T_inRange ⟨by omega, hj⟩
    have htop : InRange i j (T j) := T_inRange ⟨hij, le_rfl⟩
    have he := hassoc (T (-1)) (T 1) (T j) hminus hplus htop
    have hprod : truncMul i j (T (-1)) (T 1) = 1 := by
      unfold truncMul
      rw [← T_add, show (-1 : ℤ) + 1 = 0 by decide, trunc_eq_self (T_inRange hz), T_zero]
    rw [hprod] at he
    unfold truncMul at he
    rw [one_mul, trunc_eq_self htop, ← T_add,
      trunc_T_out (n := 1 + j) (by omega), mul_zero] at he
    have hh := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff j) he
    simpa [coeff_trunc, T_apply] using hh
  · intro hends
    have hz : i ≤ 0 ∧ 0 ≤ j := by rcases hends with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> omega
    have hend : i = 0 ∨ j = 0 := hends.imp And.left And.right
    constructor
    · intro a b c ha hb hc
      unfold truncMul
      rw [trunc_left hend ha hb hc, mul_comm a (degTrunc i j (b * c)),
        trunc_left hend hb hc ha, mul_comm (b * c) a, mul_assoc]
    · refine ⟨1, T_zero (R := ℤ) ▸ T_inRange hz, ?_⟩
      intro a ha
      rw [truncMul, one_mul, trunc_eq_self ha]
