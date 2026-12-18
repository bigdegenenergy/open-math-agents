import OMAReductions.R_mo_457918_R1

/- The parity reduction is due to @bigdegenenergy. -/

open scoped BigOperators

private lemma parity_char_one : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have h := ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
  norm_num only [Int.cast_one, Nat.cast_ofNat] at h
  rw [h, show (2 : ℂ) * Real.pi * Complex.I * 1 / 2 = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

private lemma parity_char_nat (n : ℕ) :
    ZMod.stdAddChar (n : ZMod 2) = (-1 : ℂ) ^ n := by
  rw [← nsmul_one (A := ZMod 2) n, AddChar.map_nsmul_eq_pow, parity_char_one]

private lemma parity_alt (m : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k) = (-1 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), mul_add, ih,
        pow_succ]
      ring

private lemma parity_multiples (N p : ℕ) (hp : 0 < p) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), (-1 : ℝ) ^ n) =
      ∑ k ∈ Finset.Icc 1 (N / p), (-1 : ℝ) ^ (p * k) := by
  symm
  refine Finset.sum_bij (fun k _ => p * k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hp hk₁, by simpa only [Nat.mul_comm k p] using (Nat.le_div_iff_mul_le hp).mp hk₂⟩,
      dvd_mul_right p k⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp hab
  · intro n hn
    obtain ⟨hn, k, rfl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hp).mpr ?_⟩, rfl⟩
    · by_contra! h
      have : k = 0 := by omega
      simp [this] at hn₁
    · simpa only [Nat.mul_comm k p] using hn₂

private lemma parity_weight (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, if p ∣ n then (1 : ℝ) else 0 := by
  have hn' := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have heq : ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · exact fun h => ⟨h.1.2, h.2, hn0⟩
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨⟨hp.pos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans hn'.2⟩, hp⟩, hd⟩
  rw [← Finset.sum_filter, heq, Finset.sum_const, nsmul_eq_mul, mul_one,
    ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

private lemma parity_weighted_bound (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) * (-1 : ℝ) ^ n| ≤ N := by
  classical
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let F := fun p => ∑ k ∈ Finset.Icc 1 (N / p), (-1 : ℝ) ^ (p * k)
  have hexpand :
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) * (-1 : ℝ) ^ n) =
        ∑ p ∈ P, F p := by
    calc
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ P, if p ∣ n then (-1 : ℝ) ^ n else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [parity_weight N n hn, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        split <;> simp_all
      _ = ∑ p ∈ P, F p := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [← Finset.sum_filter]
        exact parity_multiples N p (Finset.mem_filter.mp hp).2.pos
  have htwo : F 2 = (N / 2 : ℕ) := by
    simp [F, pow_mul, Nat.card_Icc]
  have hodd (p : ℕ) (hp : p ∈ P) (hp' : p ≠ 2) : -1 ≤ F p ∧ F p ≤ 0 := by
    have hprime := (Finset.mem_filter.mp hp).2
    have ho := (hprime.eq_two_or_odd'.resolve_left hp').neg_one_pow (α := ℝ)
    simp only [F, pow_mul, ho]
    have ht := parity_alt (N / p)
    rcases neg_one_pow_eq_or ℝ (N / p) with h | h <;> rw [h] at ht <;> constructor <;> linarith
  rw [hexpand, abs_le]
  constructor
  · have hcard : P.card ≤ N := by
      simpa [Nat.card_Icc] using Finset.card_filter_le (s := Finset.Icc 1 N) (p := Nat.Prime)
    calc
      -(N : ℝ) ≤ -(P.card : ℝ) := by exact neg_le_neg (by exact_mod_cast hcard)
      _ = ∑ p ∈ P, (-1 : ℝ) := by simp
      _ ≤ ∑ p ∈ P, F p := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases he : p = 2
        · subst p
          rw [htwo]
          exact (by norm_num : (-1 : ℝ) ≤ 0).trans (Nat.cast_nonneg _)
        · exact (hodd p hp he).1
  · calc
      _ ≤ ∑ p ∈ P, if p = 2 then (N : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases he : p = 2
        · subst p
          simp only [htwo]
          exact_mod_cast Nat.div_le_self N 2
        · simpa [he] using (hodd p hp he).2
      _ ≤ (N : ℝ) := by
        simp only [Finset.sum_ite_eq']
        split
        · exact le_rfl
        · exact Nat.cast_nonneg _

theorem OMA.solution : OMA.R_mo_457918_R1.H1 := by
  intro x hx
  have hu (a : (ZMod 2)ˣ) : a = 1 := by
    apply Units.ext
    have hv := ZMod.val_lt (a : ZMod 2)
    have hn : (a : ZMod 2) ≠ 0 := Units.ne_zero a
    have he : (a : ZMod 2).val ≠ 0 := by
      intro h
      apply hn
      simpa [h] using (ZMod.natCast_zmod_val (a : ZMod 2)).symm
    have hv' : (a : ZMod 2).val = 1 := by omega
    simpa [hv'] using (ZMod.natCast_zmod_val (a : ZMod 2)).symm
  have huniv : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by
    apply Finset.ext
    intro a
    rw [Finset.mem_singleton]
    exact iff_of_true (Finset.mem_univ a) (hu a)
  have hx0 : 0 ≤ x := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h.le] at hx
    norm_num at hx
  rw [huniv, Finset.sum_singleton]
  change ‖ZMod.stdAddChar (1 : ZMod 2) * OMA.S_mo_457918.innerSum x (1 : ZMod 2)‖ ≤ x
  rw [parity_char_one, norm_mul, norm_neg, norm_one, one_mul]
  unfold OMA.S_mo_457918.innerSum
  simp only [mul_one, parity_char_nat]
  have hcast :
      ((↑(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.cardDistinctFactors n : ℝ) *
        (-1 : ℝ) ^ n)) : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.cardDistinctFactors n : ℂ) * (-1 : ℂ) ^ n := by
    push_cast
    rfl
  rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  exact (parity_weighted_bound _).trans (Nat.floor_le hx0)
