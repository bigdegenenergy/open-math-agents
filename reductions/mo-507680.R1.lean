import OMAStatements.S_mo_507680

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_507680_R1

open OMA.S_mo_507680 (positiveSolutions firstRestricted secondRestricted unitEquationBound)

private theorem prime_family_equation {p t x y : ℕ}
    (h : (1 : ℤ) * (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = -((p : ℤ) * (t : ℤ))) :
    x ^ 2 + p * t = p * y ^ 2 := by
  exact_mod_cast (show (x : ℤ) ^ 2 + (p : ℤ) * (t : ℤ) = (p : ℤ) * (y : ℤ) ^ 2 by
    linarith)

/-- The prime-coefficient family with a local obstruction to either support condition. -/
def H1 : Prop :=
  ∀ (p t : ℕ), p.Prime → 0 < t → t % p = 1 →
    firstRestricted 1 p (-((p : ℤ) * (t : ℤ))) = ∅ ∧
    secondRestricted 1 p (-((p : ℤ) * (t : ℤ))) = ∅

/-- Outside this family, bound the two sets separately. Extended cardinality
records finiteness as well as the bound. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (c : ℤ), 0 < a → 0 < b → a.Coprime b → ¬ IsSquare (a * b) → c ≠ 0 →
    ¬ (a = 1 ∧ b.Prime ∧ ∃ t : ℕ, 0 < t ∧ t % b = 1 ∧ c = -((b : ℤ) * (t : ℤ))) →
    (firstRestricted a b c).encard ≤ (unitEquationBound (2 * a * c.natAbs) : ℕ∞) ∧
    (secondRestricted a b c).encard ≤ (unitEquationBound (2 * a * b * c.natAbs) : ℕ∞)

/-- The special case is elementary: reduce first modulo `p`, then cancel a
factor of `p` and reduce again. -/
theorem prime_family : H1 := by
  intro p t hp ht hmod
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y⟩ ⟨⟨_, _, he⟩, hs⟩
    have hx : x = 1 := Nat.eq_one_iff_not_exists_prime_dvd.mpr
      (fun q hq hqx => hq.ne_one (Nat.dvd_one.mp (hs q hq hqx)))
    have he' := prime_family_equation he
    rw [hx] at he'
    have hm := congrArg (fun z : ℕ => z % p) he'
    change (1 ^ 2 + p * t) % p = (p * y ^ 2) % p at hm
    rw [Nat.add_mod] at hm
    simp [Nat.mod_eq_of_lt hp.one_lt] at hm
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y⟩ ⟨⟨hxpos, _, he⟩, hs⟩
    have he' := prime_family_equation he
    have hm := congrArg (fun z : ℕ => z % p) he'
    change (x ^ 2 + p * t) % p = (p * y ^ 2) % p at hm
    rw [Nat.add_mod] at hm
    have hx2 : p ∣ x ^ 2 := Nat.dvd_of_mod_eq_zero (by simpa using hm)
    obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hx2
    rw [hk] at he'
    have hcancel : p * k ^ 2 + t = y ^ 2 := by
      apply mul_left_cancel₀ hp.ne_zero
      calc
        p * (p * k ^ 2 + t) = (p * k) ^ 2 + p * t := by ring
        _ = p * y ^ 2 := he'
    have hymod : y ^ 2 % p = 1 := by
      rw [← hcancel, Nat.add_mod]
      simp [hmod, Nat.mod_eq_of_lt hp.one_lt]
    have hnpy : ¬ p ∣ y := by
      intro hy
      obtain ⟨m, hm'⟩ := hy
      rw [hm', mul_pow] at hymod
      have hd : p ∣ p ^ 2 * m ^ 2 := ⟨p * m ^ 2, by ring⟩
      rw [Nat.mod_eq_zero_of_dvd hd] at hymod
      omega
    have hy : y = 1 := Nat.eq_one_iff_not_exists_prime_dvd.mpr (fun q hq hqy => by
      have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hs q hq hqy)
      exact hnpy (hqp ▸ hqy))
    rw [hy] at he'
    change 0 < x at hxpos
    have hx2pos : 0 < x ^ 2 := pow_pos hxpos _
    have hle : p ≤ p * t := by
      simpa using Nat.mul_le_mul_left p (show 1 ≤ t from ht)
    rw [← hk] at he'
    simp at he'
    omega

private theorem zero_rhs (a b : ℕ) (hns : ¬ IsSquare (a * b)) :
    positiveSolutions a b 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ ⟨_, hy, he⟩
  change 0 < y at hy
  change (a : ℤ) * (x : ℤ) ^ 2 - (b : ℤ) * (y : ℤ) ^ 2 = 0 at he
  have hq : (a : ℚ) * (x : ℚ) ^ 2 = (b : ℚ) * (y : ℚ) ^ 2 := by
    exact_mod_cast sub_eq_zero.mp he
  apply hns
  apply Rat.isSquare_ofNat_iff.mp
  refine ⟨(a : ℚ) * (x : ℚ) / (y : ℚ), ?_⟩
  change ((a * b : ℕ) : ℚ) = _
  rw [Nat.cast_mul]
  have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp
  linear_combination -(a : ℚ) * hq

/-- Use the local obstruction on the prime family and the individual bounds
elsewhere. The union estimate is ordinary cardinal subadditivity. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_507680.main := by
  intro h1 h2 a b c ha hb hab hns
  refine ⟨fun hc => hc ▸ zero_rhs a b hns, ?_⟩
  intro hc
  have hpair :
      (firstRestricted a b c).encard ≤ (unitEquationBound (2 * a * c.natAbs) : ℕ∞) ∧
      (secondRestricted a b c).encard ≤ (unitEquationBound (2 * a * b * c.natAbs) : ℕ∞) := by
    by_cases hcase : a = 1 ∧ b.Prime ∧ ∃ t : ℕ,
        0 < t ∧ t % b = 1 ∧ c = -((b : ℤ) * (t : ℤ))
    · obtain ⟨rfl, hp, t, ht, hm, rfl⟩ := hcase
      obtain ⟨hfirst, hsecond⟩ := h1 b t hp ht hm
      rw [hfirst, hsecond]
      simp
    · exact h2 a b c ha hb hab hns hc hcase
  obtain ⟨hf, hfcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hpair.1
  obtain ⟨hs, hscard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hpair.2
  change Nat.card (firstRestricted a b c) ≤ _ at hfcard
  change Nat.card (secondRestricted a b c) ≤ _ at hscard
  exact ⟨hf, hs, hfcard, hscard,
    (Set.card_union_le _ _).trans (Nat.add_le_add hfcard hscard)⟩

end OMA.R_mo_507680_R1
