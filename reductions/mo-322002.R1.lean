import OMAStatements.S_mo_322002

/-!
Credit: @bigdegenenergy

The square-product case is elementary when the additive prime lies between the
square root of the product and twice that root. Off that family the remaining
sieve question is to find a bounded prime shift leaving a composite with no
prime factor below the cube-root threshold. Such a composite is automatically
a product of two primes, and the upper bounds on its two factors follow from
the lower bounds.
-/

namespace OMA.R_mo_322002_R1

open OMA.S_mo_322002 (PrimeInRange HasRepresentation)

/-- Square products with an additive prime of comparable size. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → 8 ≤ p → p ≤ r → r ≤ 2 * p →
    HasRepresentation (p ^ 2 + r)

/-- On the complement of the square-product family, find a prime shift leaving
an integer at least two that is not prime and whose smallest prime factor is
at least the cube root of the original number. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 8 ≤ p ∧ p ≤ r ∧ r ≤ 2 * p ∧ n = p ^ 2 + r) →
    ∃ r : ℕ, r.Prime ∧ n ≤ r ^ 3 ∧ r ^ 3 ≤ n ^ 2 ∧
      2 ≤ n - r ∧ ¬ (n - r).Prime ∧ n ≤ (n - r).minFac ^ 3

theorem primeInRange_of_cubes {n p : ℕ} (hp : p.Prime)
    (hl : n ≤ p ^ 3) (hu : p ^ 3 ≤ n ^ 2) : PrimeInRange n p := by
  have h₁ : (((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ)) = (n : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h₂ : (((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)) = (n : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num [Real.rpow_two]
  have mono (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x ^ (3 : ℕ) ≤ y ^ (3 : ℕ) ↔ x ≤ y := by
    simpa only [Real.rpow_natCast] using
      (Real.rpow_le_rpow_iff hx hy (show (0 : ℝ) < ((3 : ℕ) : ℝ) by norm_num))
  refine ⟨hp, ⟨(mono _ _ (by positivity) (by positivity)).mp ?_,
    (mono _ _ (by positivity) (by positivity)).mp ?_⟩⟩
  · rw [h₁]
    exact_mod_cast hl
  · rw [h₂]
    exact_mod_cast hu

/-- The square-product case follows from integer inequalities, without a sieve. -/
theorem square_case : H1 := by
  intro p r hp hr hp8 hpr hrp
  have hn : p ^ 2 + r ≤ p ^ 3 := calc
    p ^ 2 + r ≤ p ^ 2 + 2 * p := Nat.add_le_add_left hrp _
    _ ≤ p ^ 2 + p * p := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right p (by omega)) _
    _ = 2 * p ^ 2 := by ring
    _ ≤ p * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = p ^ 3 := by ring
  have hupper : r ^ 3 ≤ (p ^ 2 + r) ^ 2 := calc
    r ^ 3 ≤ (2 * p) ^ 3 := pow_le_pow_left' hrp _
    _ = 8 * p ^ 3 := by ring
    _ ≤ p * p ^ 3 := Nat.mul_le_mul_right _ hp8
    _ = (p ^ 2) ^ 2 := by ring
    _ ≤ (p ^ 2 + r) ^ 2 := pow_le_pow_left' (Nat.le_add_right _ _) _
  have hpr3 : p ^ 3 ≤ r ^ 3 := pow_le_pow_left' hpr _
  have hpRange := primeInRange_of_cubes hp hn (hpr3.trans hupper)
  exact ⟨r, p, p, by rw [pow_two, Nat.add_comm],
    primeInRange_of_cubes hr (hn.trans hpr3) hupper, hpRange, hpRange⟩

/-- The square-product case gives arbitrarily large even examples, already with `r = p`. -/
theorem square_examples_unbounded (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ B ≤ p ^ 2 + p ∧
      Even (p ^ 2 + p) ∧ HasRepresentation (p ^ 2 + p) := by
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max B 8)
  have hp8 := (le_max_right B 8).trans hpB
  have heven : Even (p ^ 2 + p) := by
    simpa only [Nat.mul_add, pow_two, Nat.mul_one] using Nat.even_mul_succ_self p
  exact ⟨p, hp, hp8, ((le_max_left B 8).trans hpB).trans (Nat.le_add_left _ _),
    heven, square_case p p hp hp hp8 le_rfl (by omega)⟩

private theorem cube_le_square {n a b : ℕ} (hn : 0 < n) (hab : a * b ≤ n)
    (hb : n ≤ b ^ 3) : a ^ 3 ≤ n ^ 2 := by
  have h : a ^ 3 * n ≤ n ^ 2 * n := calc
    a ^ 3 * n ≤ a ^ 3 * b ^ 3 := Nat.mul_le_mul_left _ hb
    _ = (a * b) ^ 3 := (mul_pow _ _ _).symm
    _ ≤ n ^ 3 := pow_le_pow_left' hab _
    _ = n ^ 2 * n := by ring
  exact Nat.le_of_mul_le_mul_right h hn

private theorem of_rough_composite {n r : ℕ} (hr : r.Prime)
    (hrlo : n ≤ r ^ 3) (hrhi : r ^ 3 ≤ n ^ 2) (hm : 2 ≤ n - r)
    (hc : ¬ (n - r).Prime) (hrough : n ≤ (n - r).minFac ^ 3) :
    HasRepresentation n := by
  let m := n - r
  change 2 ≤ m at hm
  change ¬ m.Prime at hc
  let p := m.minFac
  change n ≤ p ^ 3 at hrough
  have hrpos := hr.pos
  have hm_lt : m < n := by dsimp [m]; omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd m
  change m = p * q at hq
  have hqpos : 0 < q := by
    by_contra h
    have hzero : q = 0 := by omega
    simp [hzero] at hq
    omega
  have hqne : q ≠ 1 := by
    intro heq
    apply hc
    simpa [heq, hq] using hp
  have hqd : q ∣ m := ⟨p, by simpa [Nat.mul_comm] using hq⟩
  have hqprime : q.Prime := by
    by_contra hnot
    have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime hqne).two_le ((Nat.minFac_dvd q).trans hqd)
    have hs : p ^ 2 ≤ q :=
      (pow_le_pow_left' hmin 2).trans (Nat.minFac_sq_le_self hqpos hnot)
    have hbad : n ≤ m := calc
      n ≤ p ^ 3 := hrough
      _ = p * p ^ 2 := by ring
      _ ≤ p * q := Nat.mul_le_mul_left _ hs
      _ = m := hq.symm
    omega
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hqprime.two_le hqd
  have hqlo : n ≤ q ^ 3 := hrough.trans (pow_le_pow_left' hpq 3)
  have hmul : p * q ≤ n := hq.symm.le.trans hm_lt.le
  have hnpos : 0 < n := by omega
  have heq : n = r + p * q := by rw [← hq]; dsimp [m]; omega
  exact ⟨r, p, q, heq, primeInRange_of_cubes hr hrlo hrhi,
    primeInRange_of_cubes hp hrough (cube_le_square hnpos hmul hqlo),
    primeInRange_of_cubes hqprime hqlo
      (cube_le_square hnpos (by simpa [Nat.mul_comm] using hmul) hrough)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_322002.main := by
  intro h₁ h₂
  obtain ⟨N, hN⟩ := h₂
  refine ⟨N, ?_⟩
  intro n hn heven
  by_cases hs : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 8 ≤ p ∧ p ≤ r ∧ r ≤ 2 * p ∧ n = p ^ 2 + r
  · obtain ⟨p, r, hp, hr, hp8, hpr, hrp, rfl⟩ := hs
    exact h₁ p r hp hr hp8 hpr hrp
  · obtain ⟨r, hr, hlo, hhi, hm, hc, hrough⟩ := hN n hn heven hs
    exact of_rough_composite hr hlo hhi hm hc hrough

end OMA.R_mo_322002_R1
