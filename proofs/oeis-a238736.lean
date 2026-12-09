import OMAStatements.S_oeis_a238736

open OMA.S_oeis_a238736

namespace OMA.P_oeis_a238736

/-! ## Part 1: Half companion Pell numbers and exact identities -/

/-- Half companion Pell numbers (OEIS A001333): `H_0 = 1`, `H_1 = 1`, `H_{n+2} = 2 * H_{n+1} + H_n`. -/
private def halfPell : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * halfPell (n + 1) + halfPell n

private lemma halfPell_pell_succ (n : ℕ) :
    halfPell (n + 1) = halfPell n + 2 * pell n ∧ pell (n + 1) = halfPell n + pell n := by
  induction n with
  | zero =>
    constructor <;> rfl
  | succ n ih =>
    rcases ih with ⟨ihH, ihP⟩
    constructor
    · change 2 * halfPell (n + 1) + halfPell n = halfPell (n + 1) + 2 * pell (n + 1)
      linarith
    · change 2 * pell (n + 1) + pell n = halfPell (n + 1) + pell (n + 1)
      linarith

private lemma halfPell_succ (n : ℕ) : halfPell (n + 1) = halfPell n + 2 * pell n :=
  (halfPell_pell_succ n).1

private lemma pell_succ (n : ℕ) : pell (n + 1) = halfPell n + pell n :=
  (halfPell_pell_succ n).2

private lemma halfPell_sq_sub_two_pell_sq (n : ℕ) :
    halfPell n ^ 2 - 2 * pell n ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero =>
    simp [halfPell, pell]
  | succ n ih =>
    rw [halfPell_succ, pell_succ, pow_succ]
    linear_combination -ih

private lemma balancing_eq_pell_mul_halfPell_pair (n : ℕ) :
    balancing n = pell n * halfPell n ∧ balancing (n + 1) = pell (n + 1) * halfPell (n + 1) := by
  induction n with
  | zero =>
    constructor <;> rfl
  | succ n ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    change 6 * balancing (n + 1) - balancing n = pell (n + 2) * halfPell (n + 2)
    rw [ih1, ih0, pell_succ (n + 1), halfPell_succ (n + 1), pell_succ n, halfPell_succ n]
    ring

private lemma balancing_eq_pell_mul_halfPell (n : ℕ) :
    balancing n = pell n * halfPell n :=
  (balancing_eq_pell_mul_halfPell_pair n).1

/-! ## Part 2: Linear-time evaluator for `pell` -/

private def pellPair : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 =>
    let ab := pellPair n
    (ab.2, 2 * ab.2 + ab.1)

private lemma pellPair_eq (n : ℕ) : pellPair n = (pell n, pell (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pellPair, ih]
    rfl

private lemma pell_eq_pellPair (n : ℕ) : pell n = (pellPair n).1 := by
  rw [pellPair_eq]

/-! ## Part 3: Divisibility `p ∣ pell (p - (2/p))` via `QuadraticAlgebra (ZMod p) 2 0` -/

private abbrev Q2 (p : ℕ) := QuadraticAlgebra (ZMod p) 2 0

private lemma charP_Q2 (p : ℕ) : CharP (Q2 p) p := by
  refine ⟨fun n => ?_⟩
  have hcast : ∀ k : ℕ, ((k : Q2 p).re = (k : ZMod p) ∧ (k : Q2 p).im = 0) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      constructor
      · simp [Nat.cast_succ, ih.1]; rfl
      · simp [Nat.cast_succ, ih.2]; rfl
  constructor
  · intro h
    have hre : ((n : Q2 p).re) = 0 := by rw [h]; rfl
    rw [(hcast n).1] at hre
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    ext
    · rw [(hcast n).1]
      exact (ZMod.natCast_eq_zero_iff n p).mpr hdvd
    · rw [(hcast n).2]
      rfl

private lemma alpha_pow (p n : ℕ) :
    (⟨1, 1⟩ : Q2 p) ^ n = ⟨(halfPell n : ZMod p), (pell n : ZMod p)⟩ := by
  induction n with
  | zero =>
    ext
    · change (1 : ZMod p) = (halfPell 0 : ZMod p)
      simp [halfPell]
    · change (0 : ZMod p) = (pell 0 : ZMod p)
      simp [pell]
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp only [QuadraticAlgebra.re_mul, mul_one, halfPell_succ]
      push_cast
      ring
    · simp only [QuadraticAlgebra.im_mul, mul_one, pell_succ]
      push_cast
      ring

private lemma mk_zero_pow (p : ℕ) (a : ZMod p) (k : ℕ) :
    (⟨a, 0⟩ : Q2 p) ^ k = ⟨a ^ k, 0⟩ := by
  induction k with
  | zero =>
    simp only [pow_zero]
    ext <;> rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [pow_succ]

private lemma omega_sq (p : ℕ) : (⟨0, 1⟩ : Q2 p) ^ 2 = ⟨(2 : ZMod p), 0⟩ := by
  rw [sq]
  ext <;> simp

private lemma omega_pow_odd (p : ℕ) (hp : Odd p) :
    (⟨0, 1⟩ : Q2 p) ^ p = ⟨0, (2 : ZMod p) ^ (p / 2)⟩ := by
  have hdecomp : p = 2 * (p / 2) + 1 := by
    rcases hp with ⟨k, rfl⟩
    omega
  conv_lhs => arg 2; rw [hdecomp]
  rw [pow_succ, pow_mul, omega_sq, mk_zero_pow]
  ext <;> simp

private lemma alpha_pow_prime (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (⟨1, 1⟩ : Q2 p) ^ p = ⟨1, (jacobiSym 2 p : ZMod p)⟩ := by
  have : CharP (Q2 p) p := charP_Q2 p
  have hsplit : (⟨1, 1⟩ : Q2 p) = 1 + ⟨0, 1⟩ := by
    ext
    · change (1 : ZMod p) = 1 + 0; ring
    · change (1 : ZMod p) = 0 + 1; ring
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rw [hsplit, add_pow_char, one_pow, omega_pow_odd p hodd]
  have hleg : ((2 : ZMod p) ^ (p / 2)) = (jacobiSym 2 p : ZMod p) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p 2]
    simpa using (legendreSym.eq_pow (p := p) 2).symm
  rw [hleg]
  ext
  · change (1 : ZMod p) + 0 = 1; ring
  · change (0 : ZMod p) + (jacobiSym 2 p : ZMod p) = (jacobiSym 2 p : ZMod p); ring

private lemma prime_dvd_pell_sub_jacobi (p : ℕ) (hp : Nat.Prime p) :
    (p : ℤ) ∣ pell ((p : ℤ) - jacobiSym 2 p).toNat := by
  by_cases hp2 : p = 2
  · subst hp2
    have hJ : jacobiSym 2 2 = 0 := jacobiSym.eq_zero_iff.mpr ⟨by decide, by decide⟩
    rw [hJ]
    decide
  · have : Fact p.Prime := ⟨hp⟩
    have hpow := alpha_pow_prime p hp2
    have hcop : (2 : ℤ).gcd p = 1 := by
      have hcop_nat : Nat.Coprime 2 p := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (by
          intro h2
          have hle := Nat.le_of_dvd (by decide) h2
          have hge := hp.two_le
          omega)
      simpa [Int.gcd_eq_natAbs] using hcop_nat
    rcases jacobiSym.eq_one_or_neg_one hcop with hJ | hJ
    · have hidx : ((p : ℤ) - jacobiSym 2 p).toNat = p - 1 := by
        rw [hJ]
        omega
      rw [hidx]
      have h1 : (⟨1, 1⟩ : Q2 p) ^ (p - 1) * ⟨1, 1⟩ = ⟨1, 1⟩ := by
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
        rw [← pow_succ, hsub, hpow, hJ]
        simp
      have hinv : (⟨1, 1⟩ : Q2 p) * ⟨-1, 1⟩ = 1 := by
        ext
        · simp only [QuadraticAlgebra.re_mul]
          change (1 : ZMod p) * (-1) + 2 * 1 * 1 = 1
          ring
        · simp only [QuadraticAlgebra.im_mul]
          change (1 : ZMod p) * 1 + 1 * (-1) + 0 * 1 * 1 = 0
          ring
      have hpm1 : (⟨1, 1⟩ : Q2 p) ^ (p - 1) = 1 := by
        calc
          (⟨1, 1⟩ : Q2 p) ^ (p - 1)
              = (⟨1, 1⟩ : Q2 p) ^ (p - 1) * (⟨1, 1⟩ * ⟨-1, 1⟩) := by rw [hinv, mul_one]
          _ = ((⟨1, 1⟩ : Q2 p) ^ (p - 1) * ⟨1, 1⟩) * ⟨-1, 1⟩ := by rw [mul_assoc]
          _ = ⟨1, 1⟩ * ⟨-1, 1⟩ := by rw [h1]
          _ = 1 := hinv
      have him : ((⟨1, 1⟩ : Q2 p) ^ (p - 1)).im = 0 := by
        rw [hpm1]
        rfl
      rw [alpha_pow] at him
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (pell (p - 1)) p).mp him
    · have hidx : ((p : ℤ) - jacobiSym 2 p).toNat = p + 1 := by
        rw [hJ]
        omega
      rw [hidx]
      have hpp1 : (⟨1, 1⟩ : Q2 p) ^ (p + 1) = ⟨-1, 0⟩ := by
        rw [pow_succ, hpow, hJ]
        ext
        · simp; ring
        · simp
      have him : ((⟨1, 1⟩ : Q2 p) ^ (p + 1)).im = 0 := by
        rw [hpp1]
      rw [alpha_pow] at him
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (pell (p + 1)) p).mp him

/-! ## Part 4: Equivalence between Pell-quotient and balancing-number definitions -/

private lemma jacobiSym_eight (b : ℕ) : jacobiSym 8 b = jacobiSym 2 b := by
  have h8 : (8 : ℤ) = 2 ^ 3 := by norm_num
  rw [h8, jacobiSym.pow_left]
  rcases jacobiSym.trichotomy 2 b with h | h | h <;> rw [h] <;> norm_num

private lemma not_dvd_halfPell_of_dvd_pell (p m : ℕ) (hp : Nat.Prime p)
    (hdvd : (p : ℤ) ∣ pell m) : ¬ ((p : ℤ) ∣ halfPell m) := by
  intro hH
  have h1 : (p : ℤ) ∣ halfPell m ^ 2 - 2 * pell m ^ 2 := by
    refine dvd_sub ?_ ?_
    · exact dvd_pow hH (by decide)
    · exact dvd_mul_of_dvd_right (dvd_pow hdvd (by decide)) 2
  rw [halfPell_sq_sub_two_pell_sq] at h1
  have h2 : (p : ℤ) ∣ ((-1 : ℤ) ^ m) ^ 2 := dvd_pow h1 (by decide)
  have hsq : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  rw [hsq] at h2
  have hnat : p ∣ 1 := by
    exact Int.natCast_dvd_natCast.mp (by simpa using h2)
  exact hp.not_dvd_one hnat

private lemma isBalancingWieferichPrime_iff_balancing (p : ℕ) (hp : Nat.Prime p) :
    IsBalancingWieferichPrime p ↔ (p : ℤ) ^ 2 ∣ balancing ((p : ℤ) - jacobiSym 8 p).toNat := by
  set m := ((p : ℤ) - jacobiSym 2 p).toNat with hm_def
  have h8 : ((p : ℤ) - jacobiSym 8 p).toNat = m := by
    rw [jacobiSym_eight, hm_def]
  rw [h8, balancing_eq_pell_mul_halfPell]
  have hdvdP : (p : ℤ) ∣ pell m := prime_dvd_pell_sub_jacobi p hp
  have hnotH : ¬ ((p : ℤ) ∣ halfPell m) := not_dvd_halfPell_of_dvd_pell p m hp hdvdP
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases hdvdP with ⟨q, hq⟩
  have hquot : pellQuotient p = q := by
    unfold pellQuotient
    rw [← hm_def, hq, Int.mul_ediv_cancel_left q hp0]
  unfold IsBalancingWieferichPrime
  rw [hquot]
  constructor
  · intro ⟨_, hq_dvd⟩
    rcases hq_dvd with ⟨r, rfl⟩
    refine ⟨r * halfPell m, ?_⟩
    rw [hq]
    ring
  · intro hsq
    refine ⟨hp, ?_⟩
    rw [hq] at hsq
    rcases hsq with ⟨r, hr⟩
    have hmul : (p : ℤ) ∣ q * halfPell m := by
      refine ⟨r, ?_⟩
      have hcancel : (p : ℤ) * (q * halfPell m) = (p : ℤ) * ((p : ℤ) * r) := by
        linarith
      exact mul_left_cancel₀ hp0 hcancel
    have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hprimeZ.dvd_or_dvd hmul with hq_dvd | hH_dvd
    · exact hq_dvd
    · exact False.elim (hnotH hH_dvd)

/-! ## Part 5: Characterization of all balancing Wieferich primes `p ≤ 31` -/

private lemma isBalancingWieferichPrime_iff_odd_computable {p : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) :
    IsBalancingWieferichPrime p ↔
      (p : ℤ) ∣ (pellPair ((p : ℤ) - ZMod.χ₈ p).toNat).1 / (p : ℤ) := by
  unfold IsBalancingWieferichPrime pellQuotient
  rw [jacobiSym.at_two hodd, pell_eq_pellPair]
  simp [hp]

private lemma not_bw_2 : ¬ IsBalancingWieferichPrime 2 := by
  unfold IsBalancingWieferichPrime pellQuotient
  have hJ : jacobiSym 2 2 = 0 := jacobiSym.eq_zero_iff.mpr ⟨by decide, by decide⟩
  rw [hJ, pell_eq_pellPair]
  decide

private lemma bw_13 : IsBalancingWieferichPrime 13 := by
  rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)]
  decide

private lemma bw_31 : IsBalancingWieferichPrime 31 := by
  rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)]
  decide

private lemma bw_le_31_iff (p : ℕ) (hle : p ≤ 31) :
    IsBalancingWieferichPrime p ↔ p = 13 ∨ p = 31 := by
  constructor
  · intro hbw
    interval_cases p
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 0) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 1) hbw.1)
    · exact False.elim (not_bw_2 hbw)
    · rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)] at hbw
      exact False.elim ((by decide : ¬ ((3 : ℤ) ∣ (pellPair ((3 : ℤ) - ZMod.χ₈ 3).toNat).1 / 3)) hbw)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 4) hbw.1)
    · rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)] at hbw
      exact False.elim ((by decide : ¬ ((5 : ℤ) ∣ (pellPair ((5 : ℤ) - ZMod.χ₈ 5).toNat).1 / 5)) hbw)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 6) hbw.1)
    · rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)] at hbw
      exact False.elim ((by decide : ¬ ((7 : ℤ) ∣ (pellPair ((7 : ℤ) - ZMod.χ₈ 7).toNat).1 / 7)) hbw)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 8) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 9) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 10) hbw.1)
    · rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)] at hbw
      exact False.elim ((by decide : ¬ ((11 : ℤ) ∣ (pellPair ((11 : ℤ) - ZMod.χ₈ 11).toNat).1 / 11)) hbw)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 12) hbw.1)
    · exact Or.inl rfl
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 14) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 15) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 16) hbw.1)
    · rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)] at hbw
      exact False.elim ((by decide : ¬ ((17 : ℤ) ∣ (pellPair ((17 : ℤ) - ZMod.χ₈ 17).toNat).1 / 17)) hbw)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 18) hbw.1)
    · rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)] at hbw
      exact False.elim ((by decide : ¬ ((19 : ℤ) ∣ (pellPair ((19 : ℤ) - ZMod.χ₈ 19).toNat).1 / 19)) hbw)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 20) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 21) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 22) hbw.1)
    · rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)] at hbw
      exact False.elim ((by decide : ¬ ((23 : ℤ) ∣ (pellPair ((23 : ℤ) - ZMod.χ₈ 23).toNat).1 / 23)) hbw)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 24) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 25) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 26) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 27) hbw.1)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 28) hbw.1)
    · rw [isBalancingWieferichPrime_iff_odd_computable (by decide) (by decide)] at hbw
      exact False.elim ((by decide : ¬ ((29 : ℤ) ∣ (pellPair ((29 : ℤ) - ZMod.χ₈ 29).toNat).1 / 29)) hbw)
    · exact False.elim (by exact (by decide : ¬ Nat.Prime 30) hbw.1)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact bw_13
    · exact bw_31

theorem main_proof :
    (∀ p : ℕ, Nat.Prime p →
      (p : ℤ) ∣ pell ((p : ℤ) - jacobiSym 2 p).toNat ∧
      (IsBalancingWieferichPrime p ↔
        (p : ℤ) ^ 2 ∣ balancing ((p : ℤ) - jacobiSym 8 p).toNat)) ∧
    (∀ p : ℕ, p ≤ 31 → (IsBalancingWieferichPrime p ↔ p = 13 ∨ p = 31)) :=
  ⟨fun p hp => ⟨prime_dvd_pell_sub_jacobi p hp, isBalancingWieferichPrime_iff_balancing p hp⟩,
   bw_le_31_iff⟩

end OMA.P_oeis_a238736

theorem OMA.solution : type_of% @OMA.S_oeis_a238736.main :=
  OMA.P_oeis_a238736.main_proof
