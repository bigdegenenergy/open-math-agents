import OMAStatements.S_mo_277883

open OMA.S_mo_277883

namespace OMA.P_mo_277883

def elemA : ℤ√(-5) := ⟨2, 0⟩
def elemB : ℤ√(-5) := ⟨-2, 1⟩
def elemC : ℤ√(-5) := ⟨1, 1⟩

lemma norm_eq (z : ℤ√(-5)) : z.norm = z.re * z.re + 5 * z.im * z.im := by
  rw [Zsqrtd.norm_def]
  ring

lemma norm_nonneg' (z : ℤ√(-5)) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by omega) z

lemma znorm_pow (z : ℤ√(-5)) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

lemma norm_elemA : elemA.norm = 4 := by
  rw [norm_eq]; decide

lemma norm_elemB : elemB.norm = 9 := by
  rw [norm_eq]; decide

lemma norm_elemC : elemC.norm = 6 := by
  rw [norm_eq]; decide

lemma elemC_sq : elemC * elemC = elemA * elemB := by
  ext <;> decide

lemma norm_ne_two (z : ℤ√(-5)) : z.norm ≠ 2 := by
  rw [norm_eq]
  by_cases h : z.im = 0
  · rw [h]; intro h2
    have : z.re * z.re = 2 := by linarith
    have h1 : z.re ≤ 1 ∨ 2 ≤ z.re := by omega
    have h2' : z.re ≤ -2 ∨ -1 ≤ z.re := by omega
    rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> nlinarith
  · have : 1 ≤ z.im * z.im := by
      have : z.im ≤ -1 ∨ 1 ≤ z.im := by omega
      rcases this with h1 | h1 <;> nlinarith
    nlinarith

lemma norm_ne_three (z : ℤ√(-5)) : z.norm ≠ 3 := by
  rw [norm_eq]
  by_cases h : z.im = 0
  · rw [h]; intro h3
    have : z.re * z.re = 3 := by linarith
    have h1 : z.re ≤ 1 ∨ 2 ≤ z.re := by omega
    have h2' : z.re ≤ -2 ∨ -1 ≤ z.re := by omega
    rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> nlinarith
  · have : 1 ≤ z.im * z.im := by
      have : z.im ≤ -1 ∨ 1 ≤ z.im := by omega
      rcases this with h1 | h1 <;> nlinarith
    nlinarith

lemma isUnit_iff_norm_eq_one (z : ℤ√(-5)) : IsUnit z ↔ z.norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by omega) z).symm

lemma irreducible_elemA : Irreducible elemA := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_norm_eq_one, norm_elemA]; omega
  · intro d e h
    have hn : d.norm * e.norm = 4 := by
      rw [← Zsqrtd.norm_mul, ← h, norm_elemA]
    have hd := norm_nonneg' d
    have he := norm_nonneg' e
    have hd2 := norm_ne_two d
    rw [isUnit_iff_norm_eq_one, isUnit_iff_norm_eq_one]
    have hd0 : d.norm ≠ 0 := by intro h0; rw [h0] at hn; omega
    have he0 : e.norm ≠ 0 := by intro h0; rw [h0] at hn; omega
    have hd1 : 1 ≤ d.norm := by omega
    have he1 : 1 ≤ e.norm := by omega
    have hd4 : d.norm ≤ 4 := by nlinarith
    have he4 : e.norm ≤ 4 := by nlinarith
    have : d.norm = 1 ∨ d.norm = 3 ∨ d.norm = 4 := by omega
    rcases this with h1 | h3 | h4
    · exact Or.inl h1
    · exfalso; exact norm_ne_three d h3
    · right; nlinarith

lemma irreducible_elemB : Irreducible elemB := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_norm_eq_one, norm_elemB]; omega
  · intro d e h
    have hn : d.norm * e.norm = 9 := by
      rw [← Zsqrtd.norm_mul, ← h, norm_elemB]
    have hd := norm_nonneg' d
    have he := norm_nonneg' e
    rw [isUnit_iff_norm_eq_one, isUnit_iff_norm_eq_one]
    have hd0 : d.norm ≠ 0 := by intro h0; rw [h0] at hn; omega
    have he0 : e.norm ≠ 0 := by intro h0; rw [h0] at hn; omega
    have hd3 := norm_ne_three d
    have he3 := norm_ne_three e
    by_cases h1 : d.norm = 1
    · exact Or.inl h1
    · by_cases h2 : e.norm = 1
      · exact Or.inr h2
      · have hd2 := norm_ne_two d
        have he2 := norm_ne_two e
        have : 4 ≤ d.norm := by omega
        have : 4 ≤ e.norm := by omega
        nlinarith

lemma irreducible_elemC : Irreducible elemC := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_norm_eq_one, norm_elemC]; omega
  · intro d e h
    have hn : d.norm * e.norm = 6 := by
      rw [← Zsqrtd.norm_mul, ← h, norm_elemC]
    have hd := norm_nonneg' d
    have he := norm_nonneg' e
    rw [isUnit_iff_norm_eq_one, isUnit_iff_norm_eq_one]
    have hd0 : d.norm ≠ 0 := by intro h0; rw [h0] at hn; omega
    have he0 : e.norm ≠ 0 := by intro h0; rw [h0] at hn; omega
    by_cases h1 : d.norm = 1
    · exact Or.inl h1
    · by_cases h2 : e.norm = 1
      · exact Or.inr h2
      · have hd2 := norm_ne_two d
        have hd3 := norm_ne_three d
        have : 4 ≤ d.norm := by omega
        have : 2 ≤ e.norm := by omega
        nlinarith

lemma not_three_dvd_add_mul {u v : ℤ√(-5)}
    (hu : ¬ (3 : ℤ) ∣ (u.re + u.im)) (hv : ¬ (3 : ℤ) ∣ (v.re + v.im)) :
    ¬ (3 : ℤ) ∣ ((u * v).re + (u * v).im) := by
  have hmul : (u * v).re + (u * v).im = (u.re + u.im) * (v.re + v.im) - 6 * u.im * v.im := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [hmul]
  intro h3
  have h3' : (3 : ℤ) ∣ (u.re + u.im) * (v.re + v.im) := by
    have : (u.re + u.im) * (v.re + v.im) = ((u.re + u.im) * (v.re + v.im) - 6 * u.im * v.im) + 3 * (2 * u.im * v.im) := by ring
    rw [this]
    exact dvd_add h3 (dvd_mul_right 3 _)
  rcases Int.prime_three.dvd_or_dvd h3' with h | h
  · exact hu h
  · exact hv h

lemma not_three_dvd_of_dvd {u x : ℤ√(-5)} (hux : u ∣ x)
    (hx : ¬ (3 : ℤ) ∣ (x.re + x.im)) : ¬ (3 : ℤ) ∣ (u.re + u.im) := by
  rcases hux with ⟨v, rfl⟩
  intro hu
  apply hx
  have hmul : (u * v).re + (u * v).im = (u.re + u.im) * (v.re + v.im) - 6 * u.im * v.im := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [hmul]
  exact dvd_sub (dvd_mul_of_dvd_left hu _) ⟨2 * u.im * v.im, by ring⟩

lemma not_three_dvd_pow {u : ℤ√(-5)} (hu : ¬ (3 : ℤ) ∣ (u.re + u.im)) (k : ℕ) :
    ¬ (3 : ℤ) ∣ ((u ^ k).re + (u ^ k).im) := by
  induction k with
  | zero =>
    rw [pow_zero]
    simp
  | succ k ih =>
    rw [pow_succ]
    exact not_three_dvd_add_mul ih hu

lemma elemA_dvd_of_four_dvd_norm {u : ℤ√(-5)} (h4 : (4 : ℤ) ∣ u.norm) : elemA ∣ u := by
  rw [norm_eq] at h4
  rcases h4 with ⟨t, ht⟩
  have hre : (2 : ℤ) ∣ u.re := by
    have hr := Int.emod_nonneg u.re (by omega : (2 : ℤ) ≠ 0)
    have hr2 := Int.emod_lt_of_pos u.re (by omega : (0 : ℤ) < 2)
    have hi := Int.emod_nonneg u.im (by omega : (2 : ℤ) ≠ 0)
    have hi2 := Int.emod_lt_of_pos u.im (by omega : (0 : ℤ) < 2)
    set r1 := u.re % 2
    set q1 := u.re / 2
    set r2 := u.im % 2
    set q2 := u.im / 2
    have hq1 : u.re = 2 * q1 + r1 := (Int.mul_ediv_add_emod u.re 2).symm
    have hq2 : u.im = 2 * q2 + r2 := (Int.mul_ediv_add_emod u.im 2).symm
    have hmod : (4 : ℤ) ∣ r1 * r1 + 5 * r2 * r2 := by
      refine ⟨t - q1 * q1 - q1 * r1 - 5 * q2 * q2 - 5 * q2 * r2, ?_⟩
      rw [hq1, hq2] at ht
      linarith
    rcases hmod with ⟨s, hs⟩
    have hr1c : r1 = 0 ∨ r1 = 1 := by omega
    have hr2c : r2 = 0 ∨ r2 = 1 := by omega
    have : r1 = 0 := by
      rcases hr1c with h1 | h1 <;> rcases hr2c with h2 | h2 <;> simp [h1, h2] at hs ⊢ <;> omega
    exact ⟨q1, by omega⟩
  have him : (2 : ℤ) ∣ u.im := by
    rcases hre with ⟨q1, hq1⟩
    have hi := Int.emod_nonneg u.im (by omega : (2 : ℤ) ≠ 0)
    have hi2 := Int.emod_lt_of_pos u.im (by omega : (0 : ℤ) < 2)
    set r2 := u.im % 2
    set q2 := u.im / 2
    have hq2 : u.im = 2 * q2 + r2 := (Int.mul_ediv_add_emod u.im 2).symm
    have hmod : (4 : ℤ) ∣ 5 * r2 * r2 := by
      refine ⟨t - q1 * q1 - 5 * q2 * q2 - 5 * q2 * r2, ?_⟩
      rw [hq1, hq2] at ht
      linarith
    rcases hmod with ⟨s, hs⟩
    have hr2c : r2 = 0 ∨ r2 = 1 := by omega
    have : r2 = 0 := by
      rcases hr2c with h2 | h2 <;> simp [h2] at hs ⊢ <;> omega
    exact ⟨q2, by omega⟩
  rcases hre with ⟨q1, hq1⟩
  rcases him with ⟨q2, hq2⟩
  refine ⟨⟨q1, q2⟩, ?_⟩
  ext
  · simp [elemA, hq1]
  · simp [elemA, hq2]

lemma elemC_dvd_of_six_dvd_norm {u : ℤ√(-5)} (h6 : (6 : ℤ) ∣ u.norm)
    (h3 : ¬ (3 : ℤ) ∣ (u.re + u.im)) : elemC ∣ u := by
  rw [norm_eq] at h6
  have h2 : (2 : ℤ) ∣ u.re * u.re + 5 * u.im * u.im := dvd_trans ⟨3, by ring⟩ h6
  have h3n : (3 : ℤ) ∣ u.re * u.re + 5 * u.im * u.im := dvd_trans ⟨2, by ring⟩ h6
  have h2diff : (2 : ℤ) ∣ (u.im - u.re) := by
    rcases h2 with ⟨t, ht⟩
    have hr := Int.emod_nonneg u.re (by omega : (2 : ℤ) ≠ 0)
    have hr2 := Int.emod_lt_of_pos u.re (by omega : (0 : ℤ) < 2)
    have hi := Int.emod_nonneg u.im (by omega : (2 : ℤ) ≠ 0)
    have hi2 := Int.emod_lt_of_pos u.im (by omega : (0 : ℤ) < 2)
    set r1 := u.re % 2
    set q1 := u.re / 2
    set r2 := u.im % 2
    set q2 := u.im / 2
    have hq1 : u.re = 2 * q1 + r1 := (Int.mul_ediv_add_emod u.re 2).symm
    have hq2 : u.im = 2 * q2 + r2 := (Int.mul_ediv_add_emod u.im 2).symm
    have hmod : (2 : ℤ) ∣ r1 * r1 + 5 * r2 * r2 := by
      refine ⟨t - 2 * q1 * q1 - 2 * q1 * r1 - 10 * q2 * q2 - 10 * q2 * r2, ?_⟩
      rw [hq1, hq2] at ht
      linarith
    rcases hmod with ⟨s, hs⟩
    have hr1c : r1 = 0 ∨ r1 = 1 := by omega
    have hr2c : r2 = 0 ∨ r2 = 1 := by omega
    have : r1 = r2 := by
      rcases hr1c with h1 | h1 <;> rcases hr2c with h2 | h2 <;> simp [h1, h2] at hs ⊢ <;> omega
    exact ⟨q2 - q1, by omega⟩
  have h3diff : (3 : ℤ) ∣ (u.re - u.im) := by
    have hid : (u.re - u.im) * (u.re + u.im) = (u.re * u.re + 5 * u.im * u.im) - 3 * (2 * u.im * u.im) := by ring
    have hdvd : (3 : ℤ) ∣ (u.re - u.im) * (u.re + u.im) := by
      rw [hid]
      exact dvd_sub h3n (dvd_mul_right 3 _)
    rcases Int.prime_three.dvd_or_dvd hdvd with h | h
    · exact h
    · exact absurd h h3
  have h6diff : (6 : ℤ) ∣ (u.im - u.re) := by
    rcases h2diff with ⟨a, ha⟩
    rcases h3diff with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    omega
  rcases h6diff with ⟨k, hk⟩
  have h6sum : (6 : ℤ) ∣ (u.re + 5 * u.im) := by
    refine ⟨u.im - k, ?_⟩
    omega
  rcases h6sum with ⟨j, hj⟩
  refine ⟨⟨j, k⟩, ?_⟩
  ext
  · simp [elemC]; omega
  · simp [elemC]; omega

lemma elemB_dvd_of_nine_dvd_norm {u : ℤ√(-5)} (h9 : (9 : ℤ) ∣ u.norm)
    (h3 : ¬ (3 : ℤ) ∣ (u.re + u.im)) : elemB ∣ u := by
  rw [norm_eq] at h9
  have h3n : (3 : ℤ) ∣ u.re * u.re + 5 * u.im * u.im := dvd_trans ⟨3, by ring⟩ h9
  have h3diff : (3 : ℤ) ∣ (u.re - u.im) := by
    have hid : (u.re - u.im) * (u.re + u.im) = (u.re * u.re + 5 * u.im * u.im) - 3 * (2 * u.im * u.im) := by ring
    have hdvd : (3 : ℤ) ∣ (u.re - u.im) * (u.re + u.im) := by
      rw [hid]
      exact dvd_sub h3n (dvd_mul_right 3 _)
    rcases Int.prime_three.dvd_or_dvd hdvd with h | h
    · exact h
    · exact absurd h h3
  rcases h3diff with ⟨k, hk⟩
  have hre : u.re = u.im + 3 * k := by omega
  have h9' : (9 : ℤ) ∣ 6 * u.im * (u.im + k) := by
    rcases h9 with ⟨t, ht⟩
    refine ⟨t - k * k, ?_⟩
    rw [hre] at ht
    linarith
  have h3prod : (3 : ℤ) ∣ u.im * (u.im + k) := by
    rcases h9' with ⟨t, ht⟩
    have : 2 * (u.im * (u.im + k)) = 3 * t := by linarith
    have hd : (3 : ℤ) ∣ 2 * (u.im * (u.im + k)) := ⟨t, this⟩
    rcases Int.prime_three.dvd_or_dvd hd with h2 | hrest
    · omega
    · exact hrest
  have hnot3im : ¬ (3 : ℤ) ∣ u.im := by
    intro him
    apply h3
    rcases him with ⟨m, hm⟩
    exact ⟨2 * m + k, by omega⟩
  have h3sum : (3 : ℤ) ∣ (u.im + k) := by
    rcases Int.prime_three.dvd_or_dvd h3prod with h | h
    · exact absurd h hnot3im
    · exact h
  rcases h3sum with ⟨s, hs⟩
  refine ⟨⟨s - k, -s⟩, ?_⟩
  ext
  · simp [elemB]; omega
  · simp [elemB]; omega

lemma associated_of_irreducible_of_dvd {p q : ℤ√(-5)} (hp : Irreducible p)
    (hq : ¬ IsUnit q) (hdvd : q ∣ p) : Associated p q := by
  rcases hdvd with ⟨r, rfl⟩
  rcases hp.isUnit_or_isUnit rfl with hq' | hr
  · exact absurd hq' hq
  · exact (associated_mul_unit_right q r hr).symm

lemma classify_irreducible_divisor {u : ℤ√(-5)} {n : ℕ}
    (hu : Irreducible u) (hdvd : u ∣ elemA * elemC ^ (2 * n)) :
    Associated u elemA ∨ Associated u elemB ∨ Associated u elemC := by
  have hx3 : ¬ (3 : ℤ) ∣ ((elemA * elemC ^ (2 * n)).re + (elemA * elemC ^ (2 * n)).im) := by
    apply not_three_dvd_add_mul
    · simp [elemA]
    · apply not_three_dvd_pow
      simp [elemC]
  have hu3 : ¬ (3 : ℤ) ∣ (u.re + u.im) := not_three_dvd_of_dvd hdvd hx3
  have hndvd : u.norm.natAbs ∣ 2 ^ (2 * n + 2) * 3 ^ (2 * n) := by
    rcases hdvd with ⟨v, hv⟩
    have hnorm : (elemA * elemC ^ (2 * n)).norm = u.norm * v.norm := by
      rw [hv, Zsqrtd.norm_mul]
    have hxnorm : (elemA * elemC ^ (2 * n)).norm = 2 ^ (2 * n + 2) * 3 ^ (2 * n) := by
      rw [Zsqrtd.norm_mul, znorm_pow, norm_elemA, norm_elemC]
      have h6 : (6 : ℤ) = 2 * 3 := by norm_num
      have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
      rw [h6, h4, mul_pow, pow_add]
      ring
    have hnat : u.norm.natAbs * v.norm.natAbs = 2 ^ (2 * n + 2) * 3 ^ (2 * n) := by
      have h1 := congrArg Int.natAbs hnorm
      rw [Int.natAbs_mul, hxnorm] at h1
      have h2 : ((2 ^ (2 * n + 2) * 3 ^ (2 * n) : ℤ)).natAbs = 2 ^ (2 * n + 2) * 3 ^ (2 * n) := by
        exact_mod_cast Int.natAbs_natCast (2 ^ (2 * n + 2) * 3 ^ (2 * n))
      omega
    exact ⟨v.norm.natAbs, hnat.symm⟩
  rcases Nat.dvd_mul.mp hndvd with ⟨d1, d2, hd1, hd2, hprod⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd1 with ⟨r, _, rfl⟩
  rcases (Nat.dvd_prime_pow Nat.prime_three).mp hd2 with ⟨s, _, rfl⟩
  have hunorm : u.norm = (2 : ℤ) ^ r * (3 : ℤ) ^ s := by
    have hnn := norm_nonneg' u
    have hcast : (u.norm.natAbs : ℤ) = u.norm := Int.natAbs_of_nonneg hnn
    rw [← hcast, ← hprod]
    push_cast
    rfl
  by_cases hr2 : 2 ≤ r
  · left
    have h4 : (4 : ℤ) ∣ u.norm := by
      rw [hunorm]
      obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr2
      refine ⟨(2 : ℤ) ^ r' * (3 : ℤ) ^ s, ?_⟩
      rw [pow_add]; ring
    exact associated_of_irreducible_of_dvd hu irreducible_elemA.not_isUnit (elemA_dvd_of_four_dvd_norm h4)
  · by_cases hr1 : r = 1
    · right; right
      have hs1 : 1 ≤ s := by
        by_contra hs0
        have hs : s = 0 := by omega
        rw [hr1, hs] at hunorm
        simp at hunorm
        exact norm_ne_two u hunorm
      have h6 : (6 : ℤ) ∣ u.norm := by
        rw [hunorm, hr1]
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs1
        refine ⟨(3 : ℤ) ^ s', ?_⟩
        rw [pow_add]; ring
      exact associated_of_irreducible_of_dvd hu irreducible_elemC.not_isUnit (elemC_dvd_of_six_dvd_norm h6 hu3)
    · right; left
      have hr0 : r = 0 := by omega
      have hs2 : 2 ≤ s := by
        by_contra hs2'
        have : s = 0 ∨ s = 1 := by omega
        rcases this with hs0 | hs1
        · rw [hr0, hs0] at hunorm
          simp at hunorm
          exact hu.not_isUnit ((isUnit_iff_norm_eq_one u).mpr hunorm)
        · rw [hr0, hs1] at hunorm
          simp at hunorm
          exact norm_ne_three u hunorm
      have h9 : (9 : ℤ) ∣ u.norm := by
        rw [hunorm, hr0]
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le hs2
        refine ⟨(3 : ℤ) ^ s', ?_⟩
        rw [pow_add]; ring
      exact associated_of_irreducible_of_dvd hu irreducible_elemB.not_isUnit (elemB_dvd_of_nine_dvd_norm h9 hu3)

lemma rel_replicate_of_forall {s : Multiset (ℤ√(-5))} {a : ℤ√(-5)}
    (h : ∀ u ∈ s, Associated u a) :
    Multiset.Rel Associated s (Multiset.replicate s.card a) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [Multiset.Rel.zero]
  | cons x s ih =>
    rw [Multiset.card_cons, Multiset.replicate_succ]
    exact Multiset.Rel.cons (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

lemma map_norm_eq_of_rel_associated {s t : Multiset (ℤ√(-5))}
    (h : Multiset.Rel Associated s t) :
    s.map Zsqrtd.norm = t.map Zsqrtd.norm := by
  induction h with
  | zero => rfl
  | cons hab _ ih =>
    simp [Zsqrtd.norm_eq_of_associated (by omega) hab, ih]

lemma norm_prod_eq_pow {s : Multiset (ℤ√(-5))} {k : ℤ}
    (h : ∀ u ∈ s, u.norm = k) :
    s.prod.norm = k ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, Zsqrtd.norm_mul, Multiset.card_cons, pow_succ',
        h x (by simp), ih (fun y hy => h y (by simp [hy]))]

lemma split_three_filters (s : Multiset (ℤ√(-5)))
    (h : ∀ u ∈ s, u.norm = 4 ∨ u.norm = 9 ∨ u.norm = 6) :
    s = s.filter (fun u => u.norm = 4) + s.filter (fun u => u.norm = 9) +
        s.filter (fun u => u.norm = 6) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have ih' := ih (fun y hy => h y (by simp [hy]))
    rcases h x (by simp) with h4 | h9 | h6
    · rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.filter_cons,
          if_pos h4, if_neg (by omega), if_neg (by omega)]
      simp only [zero_add, Multiset.singleton_add, Multiset.cons_add, ← ih']
    · rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.filter_cons,
          if_neg (by omega), if_pos h9, if_neg (by omega)]
      simp only [zero_add, Multiset.singleton_add, Multiset.add_cons, Multiset.cons_add, ← ih']
    · rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.filter_cons,
          if_neg (by omega), if_neg (by omega), if_pos h6]
      simp only [zero_add, Multiset.singleton_add, Multiset.add_cons, ← ih']

lemma pow_two_three_inj {a1 b1 a2 b2 : ℕ}
    (h : 2 ^ a1 * 3 ^ b1 = 2 ^ a2 * 3 ^ b2) : a1 = a2 ∧ b1 = b2 := by
  have h2 : a1 = a2 := by
    have f := congrArg (fun k => k.factorization 2) h
    simp [Nat.factorization_mul, Nat.factorization_pow,
          Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd] at f
    exact f
  have h3 : b1 = b2 := by
    have f := congrArg (fun k => k.factorization 3) h
    simp [Nat.factorization_mul, Nat.factorization_pow,
          Nat.Prime.factorization_self Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd] at f
    exact f
  exact ⟨h2, h3⟩

def repFact (m : ℕ) (i : Fin m) : Multiset (ℤ√(-5)) :=
  Multiset.replicate (i.val + 1) elemA +
  Multiset.replicate i.val elemB +
  Multiset.replicate (2 * (m - 1 - i.val)) elemC

lemma repFact_isFact {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    IsFact (elemA * elemC ^ (2 * (m - 1))) (repFact m i) := by
  constructor
  · intro u hu
    simp only [repFact, Multiset.mem_add, Multiset.mem_replicate] at hu
    rcases hu with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact irreducible_elemA
    · exact irreducible_elemB
    · exact irreducible_elemC
  · simp only [repFact, Multiset.prod_add, Multiset.prod_replicate]
    have hi : i.val ≤ m - 1 := by omega
    have h1 : elemA ^ (i.val + 1) * elemB ^ i.val = elemA * elemC ^ (2 * i.val) := by
      rw [pow_succ', mul_assoc, ← mul_pow, ← elemC_sq, ← sq, ← pow_mul]
    rw [h1, mul_assoc, ← pow_add]
    congr 2
    omega

end OMA.P_mo_277883

open OMA.P_mo_277883 in
theorem OMA.solution : type_of% @OMA.S_mo_277883.main := by
  intro m hm
  set n := m - 1
  refine ⟨elemA * elemC ^ (2 * n), ?_, ?_, repFact m, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hnorm : (elemA * elemC ^ (2 * n)).norm = 0 := by rw [h0, Zsqrtd.norm_zero]
    rw [Zsqrtd.norm_mul, znorm_pow, norm_elemA, norm_elemC] at hnorm
    have hpos : (0 : ℤ) < 4 * 6 ^ (2 * n) := by positivity
    linarith
  · rw [isUnit_iff_norm_eq_one, Zsqrtd.norm_mul, znorm_pow, norm_elemA, norm_elemC]
    have hpos : (1 : ℤ) ≤ 6 ^ (2 * n) := one_le_pow₀ (by omega)
    nlinarith
  · intro i
    exact repFact_isFact hm i
  · intro F hF
    have hclass : ∀ u ∈ F, Associated u elemA ∨ Associated u elemB ∨ Associated u elemC := by
      intro u hu
      exact classify_irreducible_divisor (hF.1 u hu) (hF.2 ▸ Multiset.dvd_prod hu)
    have hnorms : ∀ u ∈ F, u.norm = 4 ∨ u.norm = 9 ∨ u.norm = 6 := by
      intro u hu
      rcases hclass u hu with ha | hb | hc
      · left; rw [Zsqrtd.norm_eq_of_associated (by omega) ha, norm_elemA]
      · right; left; rw [Zsqrtd.norm_eq_of_associated (by omega) hb, norm_elemB]
      · right; right; rw [Zsqrtd.norm_eq_of_associated (by omega) hc, norm_elemC]
    have hsplit := split_three_filters F hnorms
    set Fa := F.filter (fun u => u.norm = 4)
    set Fb := F.filter (fun u => u.norm = 9)
    set Fc := F.filter (fun u => u.norm = 6)
    have hFa : ∀ u ∈ Fa, Associated u elemA := by
      intro u hu
      rw [Multiset.mem_filter] at hu
      rcases hclass u hu.1 with ha | hb | hc
      · exact ha
      · exfalso; have := Zsqrtd.norm_eq_of_associated (by omega) hb; rw [norm_elemB] at this; omega
      · exfalso; have := Zsqrtd.norm_eq_of_associated (by omega) hc; rw [norm_elemC] at this; omega
    have hFb : ∀ u ∈ Fb, Associated u elemB := by
      intro u hu
      rw [Multiset.mem_filter] at hu
      rcases hclass u hu.1 with ha | hb | hc
      · exfalso; have := Zsqrtd.norm_eq_of_associated (by omega) ha; rw [norm_elemA] at this; omega
      · exact hb
      · exfalso; have := Zsqrtd.norm_eq_of_associated (by omega) hc; rw [norm_elemC] at this; omega
    have hFc : ∀ u ∈ Fc, Associated u elemC := by
      intro u hu
      rw [Multiset.mem_filter] at hu
      rcases hclass u hu.1 with ha | hb | hc
      · exfalso; have := Zsqrtd.norm_eq_of_associated (by omega) ha; rw [norm_elemA] at this; omega
      · exfalso; have := Zsqrtd.norm_eq_of_associated (by omega) hb; rw [norm_elemB] at this; omega
      · exact hc
    have hnormF : F.prod.norm = 4 ^ Fa.card * 9 ^ Fb.card * 6 ^ Fc.card := by
      conv_lhs => rw [hsplit]
      rw [Multiset.prod_add, Multiset.prod_add, Zsqrtd.norm_mul, Zsqrtd.norm_mul]
      rw [norm_prod_eq_pow (fun u hu => (Multiset.mem_filter.mp hu).2),
          norm_prod_eq_pow (fun u hu => (Multiset.mem_filter.mp hu).2),
          norm_prod_eq_pow (fun u hu => (Multiset.mem_filter.mp hu).2)]
    have hnormx : F.prod.norm = 4 * 6 ^ (2 * n) := by
      rw [hF.2, Zsqrtd.norm_mul, znorm_pow, norm_elemA, norm_elemC]
    have heqZ : (2 : ℤ) ^ (2 * Fa.card + Fc.card) * (3 : ℤ) ^ (2 * Fb.card + Fc.card) =
        (2 : ℤ) ^ (2 * n + 2) * (3 : ℤ) ^ (2 * n) := by
      have h1 : (4 : ℤ) ^ Fa.card * 9 ^ Fb.card * 6 ^ Fc.card = 4 * 6 ^ (2 * n) := by
        linarith [hnormF, hnormx]
      have hL : (4 : ℤ) ^ Fa.card * 9 ^ Fb.card * 6 ^ Fc.card =
          (2 : ℤ) ^ (2 * Fa.card + Fc.card) * (3 : ℤ) ^ (2 * Fb.card + Fc.card) := by
        have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
        have h9 : (9 : ℤ) = 3 ^ 2 := by norm_num
        have h6 : (6 : ℤ) = 2 * 3 := by norm_num
        rw [h4, h9, h6, ← pow_mul, ← pow_mul, mul_pow, pow_add, pow_add]
        ring
      have hR : (4 : ℤ) * 6 ^ (2 * n) = (2 : ℤ) ^ (2 * n + 2) * (3 : ℤ) ^ (2 * n) := by
        have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
        have h6 : (6 : ℤ) = 2 * 3 := by norm_num
        rw [h4, h6, mul_pow, pow_add]
        ring
      linarith
    have heqN : 2 ^ (2 * Fa.card + Fc.card) * 3 ^ (2 * Fb.card + Fc.card) =
        2 ^ (2 * n + 2) * 3 ^ (2 * n) := by
      exact_mod_cast heqZ
    obtain ⟨h2eq, h3eq⟩ := pow_two_three_inj heqN
    have hlt : Fb.card < m := by omega
    refine ⟨⟨Fb.card, hlt⟩, ?_⟩
    rw [hsplit]
    unfold repFact
    have hca : Fa.card = Fb.card + 1 := by omega
    have hcc : Fc.card = 2 * (m - 1 - Fb.card) := by omega
    refine Multiset.Rel.add (Multiset.Rel.add ?_ ?_) ?_
    · rw [← hca]; exact rel_replicate_of_forall hFa
    · exact rel_replicate_of_forall hFb
    · rw [← hcc]; exact rel_replicate_of_forall hFc
  · intro i j hij
    have hmap := map_norm_eq_of_rel_associated hij
    have hcnt := congrArg (Multiset.count (9 : ℤ)) hmap
    simp [repFact, norm_elemA, norm_elemB, norm_elemC, Multiset.count_replicate] at hcnt
    exact Fin.ext hcnt
  · intro F G hF hG
    have hlen : ∀ H, IsFact (elemA * elemC ^ (2 * n)) H → H.card = 2 * n + 1 := by
      intro H hH
      have hclass : ∀ u ∈ H, Associated u elemA ∨ Associated u elemB ∨ Associated u elemC :=
        fun u hu => classify_irreducible_divisor (hH.1 u hu) (hH.2 ▸ Multiset.dvd_prod hu)
      have hnorms : ∀ u ∈ H, u.norm = 4 ∨ u.norm = 9 ∨ u.norm = 6 := by
        intro u hu
        rcases hclass u hu with ha | hb | hc
        · left; rw [Zsqrtd.norm_eq_of_associated (by omega) ha, norm_elemA]
        · right; left; rw [Zsqrtd.norm_eq_of_associated (by omega) hb, norm_elemB]
        · right; right; rw [Zsqrtd.norm_eq_of_associated (by omega) hc, norm_elemC]
      have hsplit := split_three_filters H hnorms
      set Ha := H.filter (fun u => u.norm = 4)
      set Hb := H.filter (fun u => u.norm = 9)
      set Hc := H.filter (fun u => u.norm = 6)
      have hnormH : H.prod.norm = 4 ^ Ha.card * 9 ^ Hb.card * 6 ^ Hc.card := by
        conv_lhs => rw [hsplit]
        rw [Multiset.prod_add, Multiset.prod_add, Zsqrtd.norm_mul, Zsqrtd.norm_mul]
        rw [norm_prod_eq_pow (fun u hu => (Multiset.mem_filter.mp hu).2),
            norm_prod_eq_pow (fun u hu => (Multiset.mem_filter.mp hu).2),
            norm_prod_eq_pow (fun u hu => (Multiset.mem_filter.mp hu).2)]
      have hnormx : H.prod.norm = 4 * 6 ^ (2 * n) := by
        rw [hH.2, Zsqrtd.norm_mul, znorm_pow, norm_elemA, norm_elemC]
      have heqZ : (2 : ℤ) ^ (2 * Ha.card + Hc.card) * (3 : ℤ) ^ (2 * Hb.card + Hc.card) =
          (2 : ℤ) ^ (2 * n + 2) * (3 : ℤ) ^ (2 * n) := by
        have h1 : (4 : ℤ) ^ Ha.card * 9 ^ Hb.card * 6 ^ Hc.card = 4 * 6 ^ (2 * n) := by
          linarith [hnormH, hnormx]
        have hL : (4 : ℤ) ^ Ha.card * 9 ^ Hb.card * 6 ^ Hc.card =
            (2 : ℤ) ^ (2 * Ha.card + Hc.card) * (3 : ℤ) ^ (2 * Hb.card + Hc.card) := by
          have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
          have h9 : (9 : ℤ) = 3 ^ 2 := by norm_num
          have h6 : (6 : ℤ) = 2 * 3 := by norm_num
          rw [h4, h9, h6, ← pow_mul, ← pow_mul, mul_pow, pow_add, pow_add]
          ring
        have hR : (4 : ℤ) * 6 ^ (2 * n) = (2 : ℤ) ^ (2 * n + 2) * (3 : ℤ) ^ (2 * n) := by
          have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
          have h6 : (6 : ℤ) = 2 * 3 := by norm_num
          rw [h4, h6, mul_pow, pow_add]
          ring
        linarith
      have heqN : 2 ^ (2 * Ha.card + Hc.card) * 3 ^ (2 * Hb.card + Hc.card) =
          2 ^ (2 * n + 2) * 3 ^ (2 * n) := by
        exact_mod_cast heqZ
      obtain ⟨h2eq, h3eq⟩ := pow_two_three_inj heqN
      have hcard : H.card = Ha.card + Hb.card + Hc.card := by
        conv_lhs => rw [hsplit]
        simp
      omega
    rw [hlen F hF, hlen G hG]
