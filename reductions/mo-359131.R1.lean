import OMAStatements.S_mo_359131

namespace OMA.R_mo_359131_R1

-- Credit: @bigdegenenergy

/-- The case of two summands when the target is a power of two at least 64. -/
def H1 : Prop :=
  ∀ e : ℕ, 6 ≤ e → ∃ a b x y : ℕ, 0 < a ∧ a < b ∧ a + b = 2 ^ e ∧
    Nat.totient a = x ^ 2 ∧ Nat.totient b = y ^ 2

/-- The remaining targets in the two-summand case. -/
def H2 : Prop :=
  ∃ s : ℕ, ∀ n : ℕ, s ≤ n → (¬ ∃ e : ℕ, n = 2 ^ e) →
    ∃ S : Finset ℕ, S.card = 2 ∧ 0 ∉ S ∧ S.sum id = n ∧
      ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ 2

/-- The cases of three or more summands. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ S.sum id = n ∧
      ∀ m ∈ S, ∃ x : ℕ, Nat.totient m = x ^ k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_359131.main := by
  intro h1 h2 h3 k hk
  by_cases hk1 : k = 1
  · subst k
    refine ⟨1, ?_⟩
    intro n hn
    refine ⟨{n}, by simp, ?_, by simp, ?_⟩
    · have hne : 0 ≠ n := by omega
      simpa only [Finset.mem_singleton] using hne
    · intro m _
      exact ⟨Nat.totient m, by simp⟩
  by_cases hk2 : k = 2
  · subst k
    obtain ⟨s, hs⟩ := h2
    refine ⟨max 64 s, ?_⟩
    intro n hn
    by_cases hp : ∃ e : ℕ, n = 2 ^ e
    · obtain ⟨e, rfl⟩ := hp
      have h64 : 64 ≤ (2 : ℕ) ^ e := (le_max_left _ _).trans hn
      have he : 6 ≤ e := by
        by_contra! h
        interval_cases e <;> norm_num at h64
      obtain ⟨a, b, x, y, ha, hab, hsum, hx, hy⟩ := h1 e he
      refine ⟨{a, b}, ?_, ?_, ?_, ?_⟩
      · simp [hab.ne]
      · simp [ha.ne, (ha.trans hab).ne]
      · simpa [Finset.sum_insert, hab.ne] using hsum
      · intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ⟨x, hx⟩
        · exact ⟨y, hy⟩
    · exact hs n ((le_max_right _ _).trans hn) hp
  · exact h3 k (by omega)

private theorem totient_four_pow_mul (t m : ℕ) (hm : Even m) :
    Nat.totient (4 ^ t * m) = 4 ^ t * Nat.totient m := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ']
      have hp : Even (4 ^ t * m) := hm.mul_left _
      calc
        Nat.totient ((4 * 4 ^ t) * m) =
            Nat.totient (2 * (2 * (4 ^ t * m))) := by congr 1 <;> ring
        _ = 2 * Nat.totient (2 * (4 ^ t * m)) :=
          Nat.totient_two_mul_of_even (hp.mul_left 2)
        _ = (4 * 4 ^ t) * Nat.totient m := by
          rw [Nat.totient_two_mul_of_even hp, ih]
          ring

private theorem scaled_square (t m x : ℕ) (hm : Even m)
    (hx : Nat.totient m = x ^ 2) : Nat.totient (4 ^ t * m) = (2 ^ t * x) ^ 2 := by
  rw [totient_four_pow_mul t m hm, hx, mul_pow]
  have h : (4 : ℕ) ^ t = (2 ^ t) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm t, pow_mul]
    rfl
  rw [h]

private theorem scaled_pair (t a b x y : ℕ) (ha : Even a) (hb : Even b)
    (hpos : 0 < a) (hlt : a < b) (hx : Nat.totient a = x ^ 2)
    (hy : Nat.totient b = y ^ 2) :
    ∃ u v x' y' : ℕ, 0 < u ∧ u < v ∧ u + v = 4 ^ t * (a + b) ∧
      Nat.totient u = x' ^ 2 ∧ Nat.totient v = y' ^ 2 := by
  have ht : 0 < (4 : ℕ) ^ t := by positivity
  exact ⟨4 ^ t * a, 4 ^ t * b, 2 ^ t * x, 2 ^ t * y,
    mul_pos ht hpos, Nat.mul_lt_mul_of_pos_left hlt ht, (Nat.mul_add _ _ _).symm,
    scaled_square t a x ha hx, scaled_square t b y hb hy⟩

private theorem power_split (j t : ℕ) : (2 : ℕ) ^ (j + 2 * t) = 4 ^ t * 2 ^ j := by
  rw [pow_add, pow_mul, mul_comm]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The two odd pairs handle exponents 6 and 8. The two even pairs start
    the progressions of exponents 7, 9, ... and 10, 12, ..., respectively. -/
theorem powers_of_two : H1 := by
  intro e he
  by_cases h6 : e = 6
  · subst e
    exact ⟨1, 63, 1, 6, by decide, by decide, by decide, by decide, by decide⟩
  by_cases h8 : e = 8
  · subst e
    exact ⟨37, 219, 6, 12, by decide, by decide, by decide, by decide, by decide⟩
  by_cases heOdd : e % 2 = 1
  · let t := (e - 7) / 2
    have het : e = 7 + 2 * t := by dsimp [t]; omega
    rw [het, power_split]
    exact scaled_pair t 2 126 1 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · let t := (e - 10) / 2
    have het : e = 10 + 2 * t := by dsimp [t]; omega
    rw [het, power_split]
    exact scaled_pair t 394 630 14 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

end OMA.R_mo_359131_R1
