import OMAStatements.S_mo_335408
import Mathlib.Tactic

open OMA.S_mo_335408

namespace OMA.P_mo_335408

open Finset

lemma coeff_mul_eq {K : Type*} [Field K] (a : ℕ → K) (Q : Polynomial K) (k n : ℕ)
    (hQ : Q.natDegree ≤ k) (hn : k ≤ n) :
    PowerSeries.coeff n ((Q : PowerSeries K) * PowerSeries.mk a) =
      ∑ i ∈ range (k + 1), Q.coeff i * a (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (Q : PowerSeries K) * PowerSeries.coeff j (PowerSeries.mk a))]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

lemma part1 {K : Type*} [Field K] (a : ℕ → K) (k : ℕ) :
    DenominatorBound a k ↔ RecurrenceBound a k := by
  constructor
  · rintro ⟨P, Q, hQ0, hQd, h⟩
    refine ⟨fun i => Q.coeff i, hQ0, P.natDegree + 1 + k, fun n hn => ?_⟩
    rw [← coeff_mul_eq a Q k n hQd (by omega), h, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rintro ⟨c, hc0, N, hN⟩
    set Q : Polynomial K := ∑ i ∈ range (k + 1), Polynomial.C (c i) * Polynomial.X ^ i with hQdef
    have hQc : ∀ j, Q.coeff j = if j < k + 1 then c j else 0 := by
      intro j
      rw [hQdef, Polynomial.finset_sum_coeff]
      simp [Polynomial.coeff_C_mul_X_pow]
    have hQd : Q.natDegree ≤ k := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hQc, if_neg]
      omega
    refine ⟨PowerSeries.trunc (N + k + 1) ((Q : PowerSeries K) * PowerSeries.mk a), Q, ?_, hQd, ?_⟩
    · rw [hQc]; simp [hc0]
    · ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with h
      · rfl
      · rw [coeff_mul_eq a Q k n hQd (by omega), ← hN n (by omega)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hQc, if_pos (by simpa using hi)]

lemma key (p d n y : ℕ) (hp : p.Prime) (hd : 0 < d) (hy : y ≠ 0) :
    p ^ n ∣ y ^ d ↔ p ^ ((n + d - 1) / d) ∣ y := by
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hy), hp.pow_dvd_iff_le_factorization hy,
    Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  set v := y.factorization p
  have e1 : n + d - 1 + 1 = n + d := by omega
  constructor
  · intro h
    have : (n + d - 1) / d < v + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd]; nlinarith
    omega
  · intro h
    have := (Nat.div_lt_iff_lt_mul hd).mp (show (n + d - 1) / d < v + 1 by omega)
    nlinarith

lemma t_le (d n : ℕ) (hd : 0 < d) : (n + d - 1) / d ≤ n := by
  have : (n + d - 1) / d < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have : n ≤ n * d := Nat.le_mul_of_pos_right n hd
    have : n + d - 1 < n + d := by omega
    nlinarith
  omega

lemma divm (x d m : ℕ) (hd : 0 < d) (h1 : m * d ≤ x) (h2 : x < m * d + d) : x / d = m := by
  apply le_antisymm
  · have : x / d < m + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd]; nlinarith
    omega
  · rw [Nat.le_div_iff_mul_le hd]; exact h1

lemma counts_eq (p d n : ℕ) (hp : p.Prime) (hd : 0 < d) :
    counts p d n = (p : ℚ) ^ (n - (n + d - 1) / d) := by
  have ht := t_le d n hd
  unfold counts
  have hf : (range (p ^ n)).filter (fun x => p ^ n ∣ (x + 1) ^ d) =
      (range (p ^ n)).filter (fun x => p ^ ((n + d - 1) / d) ∣ x + 1) := by
    apply Finset.filter_congr
    intro x _
    exact key p d n (x + 1) hp hd (by omega)
  rw [hf, Nat.card_multiples, Nat.pow_div ht hp.pos]
  push_cast
  rfl

lemma rel_shift (p d m : ℕ) (hp : p.Prime) (hd : 0 < d) :
    counts p d (m + d) = (p : ℚ) ^ (d - 1) * counts p d m := by
  rw [counts_eq p d _ hp hd, counts_eq p d _ hp hd, ← pow_add]
  congr 1
  have h1 : (m + d + d - 1) / d = (m + d - 1) / d + 1 := by
    rw [show m + d + d - 1 = (m + d - 1) + d by omega, Nat.add_div_right _ hd]
  have ht := t_le d m hd
  omega

lemma rel1 (p d m i : ℕ) (hp : p.Prime) (hd : 0 < d) (hm : 1 ≤ m) (hi1 : 1 ≤ i) (hi2 : i ≤ d - 1) :
    counts p d (d * m + 1 - i) = (p : ℚ) * counts p d (d * m - i) := by
  rw [counts_eq p d _ hp hd, counts_eq p d _ hp hd, ← pow_succ']
  congr 1
  have hdm : d + m ≤ d * m + 1 := by nlinarith
  have hc : m * d = d * m := mul_comm _ _
  have a1 : (d * m + 1 - i + d - 1) / d = m := divm _ _ _ hd (by omega) (by omega)
  have a2 : (d * m - i + d - 1) / d = m := divm _ _ _ hd (by omega) (by omega)
  rw [a1, a2]
  omega

lemma rel2 (p d m : ℕ) (hp : p.Prime) (hd : 0 < d) (hm : 1 ≤ m) :
    counts p d (d * m + 1) = counts p d (d * m) := by
  rw [counts_eq p d _ hp hd, counts_eq p d _ hp hd]
  congr 1
  have hdm : d + m ≤ d * m + 1 := by nlinarith
  have hc : m * d = d * m := mul_comm _ _
  have a1 : (d * m + 1 + d - 1) / d = m + 1 := divm _ _ _ hd (by rw [add_mul]; omega)
    (by rw [add_mul]; omega)
  have a2 : (d * m + d - 1) / d = m := divm _ _ _ hd (by omega) (by omega)
  rw [a1, a2]
  omega

lemma part2 (p d : ℕ) (hp : p.Prime) (hd : 0 < d) (k : ℕ) :
    RecurrenceBound (counts p d) k ↔ d ≤ k := by
  constructor
  · rintro ⟨c, hc0, N, hN⟩
    by_contra hk
    push_neg at hk
    set m := N + 1 with hm
    have hm1 : 1 ≤ m := by omega
    have hdm : N ≤ d * m := by nlinarith
    have h0 := hN (d * m) hdm
    have h1 := hN (d * m + 1) (by omega)
    rw [Finset.sum_range_succ'] at h0 h1
    have hs : ∑ i ∈ range k, c (i + 1) * counts p d (d * m + 1 - (i + 1)) =
        (p : ℚ) * ∑ i ∈ range k, c (i + 1) * counts p d (d * m - (i + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [rel1 p d m (i + 1) hp hd hm1 (by omega) (by omega)]
      ring
    rw [hs, hc0, Nat.sub_zero, rel2 p d m hp hd hm1] at h1
    rw [hc0, Nat.sub_zero] at h0
    have hpos : (0 : ℚ) < counts p d (d * m) := by
      rw [counts_eq p d _ hp hd]; exact pow_pos (by exact_mod_cast hp.pos) _
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hz : ((p : ℚ) - 1) * counts p d (d * m) = 0 := by
      linear_combination (p : ℚ) * h0 - h1
    rcases mul_eq_zero.mp hz with h | h
    · linarith
    · linarith
  · intro hk
    refine ⟨fun i => (if i = 0 then 1 else 0) - (if i = d then (p : ℚ) ^ (d - 1) else 0),
      by simp [hd.ne', hd.ne], d, fun n hn => ?_⟩
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_range]
    rw [if_pos (by omega), if_pos (by omega), Nat.sub_zero]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + d := ⟨n - d, by omega⟩
    rw [Nat.add_sub_cancel, rel_shift p d j hp hd]
    ring

end OMA.P_mo_335408

theorem OMA.solution : type_of% @OMA.S_mo_335408.main := by
  refine ⟨fun K _ a k => OMA.P_mo_335408.part1 a k, fun p d hp hd k => ?_⟩
  rw [OMA.P_mo_335408.part1]
  exact OMA.P_mo_335408.part2 p d hp hd k
