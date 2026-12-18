import OMAReductions.R_oeis_a340088_R1_H2_R1

/-!
# `oeis-a340088.R1.H2.R1.H1`: at most five infinitary components

Write an odd `n` with at least two prime factors as the product of its infinitary components
`c = p^(2^i)` (one for each set bit `i` of `v_p(n)`). Then `n = ∏ c` and `iphi n = ∏ (c - 1)`.
Assume `∏ (c - 1) ∣ ∏ c - 1` with at most five components.

1. Distinct odd components `≥ b` give `∏ c / ∏ (c-1) ≤ ∏_{k<t} (2k+b)/(2k+b-1)`.
   With `b = 3` and `t ≤ 5` the quotient `m = (n-1)/iphi n` is below `3`; `m ∉ {0,1}`, so `m = 2`.
2. With `b = 5` the ratio is below `2` unless `3` is a component.
3. `3 ∣ n`, so no component is `1 mod 3`. Components divisible by `3` are powers `3^(2^i)`; the
   others are primes `p ≡ 5 (mod 6)`. Mod `3`, the number of `3`-power components is even.
4. The cases `(2,1)`, `(2,2)`, `(2,3)`, `(4,1)` close by linear equations or by factor bounds.
   If `5` is a component, `5 ∤ 3^(2^i) - 1` forces the `3`-power to be `9`.
-/

namespace OMA.A340088H1

open Finset

theorem card_le_of_odd_lt (b a : ℕ) (hb : Odd b) (ha : Odd a) (hba : b ≤ a) (s : Finset ℕ)
    (hs : ∀ x ∈ s, b ≤ x ∧ Odd x ∧ x < a) : 2 * s.card + b ≤ a := by
  have hsub : s ⊆ (range ((a - b) / 2)).image (fun j => b + 2 * j) := by
    intro x hx
    obtain ⟨hbx, hox, hxa⟩ := hs x hx
    rw [mem_image]
    refine ⟨(x - b) / 2, ?_, ?_⟩
    · rw [mem_range]
      obtain ⟨u, rfl⟩ := hb; obtain ⟨w, rfl⟩ := hox; obtain ⟨z, rfl⟩ := ha
      omega
    · obtain ⟨u, rfl⟩ := hb; obtain ⟨w, rfl⟩ := hox
      omega
  have h1 := card_le_card hsub
  have h2 : ((range ((a - b) / 2)).image (fun j => b + 2 * j)).card ≤ (a - b) / 2 := by
    calc _ ≤ (range ((a - b) / 2)).card := card_image_le
      _ = (a - b) / 2 := card_range _
  omega

theorem ratio (b : ℕ) (hb : Odd b) (hb1 : 1 ≤ b) (C : Finset ℕ) (hC : ∀ c ∈ C, b ≤ c ∧ Odd c) :
    (∏ c ∈ C, c) * ∏ k ∈ range C.card, (2 * k + b - 1) ≤
      (∏ c ∈ C, (c - 1)) * ∏ k ∈ range C.card, (2 * k + b) := by
  induction C using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : b ≤ a ∧ Odd a := hC a (mem_insert_self a s)
    have hs : ∀ c ∈ s, b ≤ c ∧ Odd c := fun c hc => hC c (mem_insert_of_mem hc)
    have hnot : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hcard := card_le_of_odd_lt b a hb ha.2 ha.1 s
      (fun x hx => ⟨(hs x hx).1, (hs x hx).2, hlt x hx⟩)
    rw [prod_insert hnot, prod_insert hnot, card_insert_of_notMem hnot, prod_range_succ,
      prod_range_succ]
    have key : a * (2 * s.card + b - 1) ≤ (a - 1) * (2 * s.card + b) := by
      obtain ⟨t, ht⟩ : ∃ t, t = s.card := ⟨_, rfl⟩
      rw [← ht] at hcard ⊢
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, 2 * t + b = d + 1 := ⟨2 * t + b - 1, by omega⟩
      rw [hd, Nat.add_sub_cancel, Nat.add_sub_cancel]
      nlinarith
    have ih' := ih hs
    calc (a * ∏ c ∈ s, c) * ((∏ k ∈ range s.card, (2 * k + b - 1)) * (2 * s.card + b - 1))
        = ((∏ c ∈ s, c) * ∏ k ∈ range s.card, (2 * k + b - 1)) * (a * (2 * s.card + b - 1)) := by
          ring
      _ ≤ ((∏ c ∈ s, (c - 1)) * ∏ k ∈ range s.card, (2 * k + b)) *
          ((a - 1) * (2 * s.card + b)) := Nat.mul_le_mul ih' key
      _ = ((a - 1) * ∏ c ∈ s, (c - 1)) * ((∏ k ∈ range s.card, (2 * k + b)) * (2 * s.card + b)) := by
          ring

theorem gap (C : Finset ℕ) (hC : ∀ c ∈ C, 3 ≤ c) (h2 : 2 ≤ C.card) :
    (∏ x ∈ C, (x - 1)) + 2 ≤ ∏ x ∈ C, x := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < C.card)
  have hbC : b ∈ C.erase a := mem_erase.2 ⟨Ne.symm hab, hb⟩
  have e1 : ∏ x ∈ C, x = a * (b * ∏ x ∈ (C.erase a).erase b, x) := by
    rw [← mul_prod_erase C _ ha, ← mul_prod_erase (C.erase a) _ hbC]
  have e2 : ∏ x ∈ C, (x - 1) = (a - 1) * ((b - 1) * ∏ x ∈ (C.erase a).erase b, (x - 1)) := by
    rw [← mul_prod_erase C _ ha, ← mul_prod_erase (C.erase a) _ hbC]
  have hR : ∏ x ∈ (C.erase a).erase b, (x - 1) ≤ ∏ x ∈ (C.erase a).erase b, x :=
    prod_le_prod' (fun x _ => Nat.sub_le x 1)
  have hR1 : 0 < ∏ x ∈ (C.erase a).erase b, (x - 1) := by
    apply prod_pos
    intro x hx
    have := hC x (mem_of_mem_erase (mem_of_mem_erase hx))
    omega
  rw [e1, e2]
  generalize ∏ x ∈ (C.erase a).erase b, (x - 1) = U at hR hR1 ⊢
  generalize ∏ x ∈ (C.erase a).erase b, x = V at hR ⊢
  have ha3 := hC a ha; have hb3 := hC b hb
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_left ((a' + 1) * (b' + 1)) hR,
    Nat.mul_le_mul (show 2 ≤ a' by omega) (show 1 ≤ U by omega)]

theorem lmod {C : Finset ℕ} (hpos : 0 < ∏ c ∈ C, c)
    (hdvd : (∏ c ∈ C, (c - 1)) ∣ (∏ c ∈ C, c) - 1) {d c : ℕ} (hdP : d ∣ ∏ c ∈ C, c)
    (hc : c ∈ C) (hdc : d ∣ c - 1) : d = 1 := by
  have h1 : d ∣ (∏ c ∈ C, c) - 1 := dvd_trans (dvd_trans hdc (dvd_prod_of_mem (fun x => x - 1) hc)) hdvd
  have h2 : d ∣ ((∏ c ∈ C, c) - 1) + 1 := by rwa [Nat.sub_add_cancel hpos]
  exact Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2)

theorem sort2 (B : Finset ℕ) (h : B.card = 2) : ∃ p r, p < r ∧ B = {p, r} := by
  have hl : B.sort.length = 2 := by rw [length_sort]; exact h
  obtain ⟨p, r, hpr⟩ := List.length_eq_two.1 hl
  have hs := (B.sortedLT_sort).pairwise
  rw [hpr] at hs
  have hB : B = [p, r].toFinset := by rw [← hpr, sort_toFinset]
  refine ⟨p, r, by simpa using hs, ?_⟩
  rw [hB]; simp

theorem sort3 (B : Finset ℕ) (h : B.card = 3) : ∃ p r s, p < r ∧ r < s ∧ B = {p, r, s} := by
  have hl : B.sort.length = 3 := by rw [length_sort]; exact h
  obtain ⟨p, r, s, hprs⟩ := List.length_eq_three.1 hl
  have hs := (B.sortedLT_sort).pairwise
  rw [hprs] at hs
  have hB : B = [p, r, s].toFinset := by rw [← hprs, sort_toFinset]
  simp at hs
  refine ⟨p, r, s, by omega, by omega, ?_⟩
  rw [hB]; simp

theorem prod2 {f : ℕ → ℕ} {p r : ℕ} (h : p < r) : ∏ y ∈ ({p, r} : Finset ℕ), f y = f p * f r := by
  rw [prod_insert (by simp; omega), prod_singleton]

theorem prod3 {f : ℕ → ℕ} {p r s : ℕ} (h1 : p < r) (h2 : r < s) :
    ∏ y ∈ ({p, r, s} : Finset ℕ), f y = f p * (f r * f s) := by
  rw [prod_insert (by simp; omega), prod_insert (by simp; omega), prod_singleton]

theorem mod6 (p : ℕ) (h1 : ¬ 3 ∣ p) (h2 : ¬ 3 ∣ p - 1) (h3 : p % 2 = 1) (h4 : 3 ≤ p) :
    p % 6 = 5 := by
  have e1 : p % 3 ≠ 0 := fun h => h1 (Nat.dvd_of_mod_eq_zero h)
  have e2 : (p - 1) % 3 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have hlt : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rcases (show p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 by omega)
    with h | h | h | h | h | h <;> omega

theorem two_pow_odd_mod (j : ℕ) : 2 ^ (2 * j + 1) % 3 = 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega

/-! ### Closing inequalities (after `v = w + 1`, factor bounds `K (w+1) ≤ (K+1) w`). -/

theorem I1 (x p : ℕ) (hx : 81 ≤ x) (hp : 5 ≤ p)
    (e : 3 * x * p = 2 * (2 * (x - 1) * (p - 1)) + 1) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  have f1 : 80 * (a + 1) ≤ 81 * a := by omega
  have f2 : 4 * (b + 1) ≤ 5 * b := by omega
  nlinarith [Nat.mul_le_mul f1 f2, Nat.zero_le (a * b)]

theorem I2 (x r : ℕ) (hx : 81 ≤ x) (hr : 17 ≤ r)
    (e : 3 * x * (11 * r) = 2 * (2 * (x - 1) * (10 * (r - 1))) + 1) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  have f1 : 80 * (a + 1) ≤ 81 * a := by omega
  have f2 : 16 * (c + 1) ≤ 17 * c := by omega
  nlinarith [Nat.mul_le_mul f1 f2, Nat.zero_le (a * c)]

theorem I3 (x p r : ℕ) (hx : 9 ≤ x) (hp : 17 ≤ p) (hr : 17 ≤ r)
    (e : 3 * x * (p * r) = 2 * (2 * (x - 1) * ((p - 1) * (r - 1))) + 1) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 1 := ⟨p - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  have f1 : 8 * (a + 1) ≤ 9 * a := by omega
  have f2 : 16 * (b + 1) ≤ 17 * b := by omega
  have f3 : 16 * (c + 1) ≤ 17 * c := by omega
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3, Nat.zero_le (a * b * c)]

theorem I4 (x r s : ℕ) (hx : 81 ≤ x) (hr : 17 ≤ r) (hs : 17 ≤ s)
    (e : 3 * x * (11 * (r * s)) = 2 * (2 * (x - 1) * (10 * ((r - 1) * (s - 1)))) + 1) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  have f1 : 80 * (a + 1) ≤ 81 * a := by omega
  have f2 : 16 * (c + 1) ≤ 17 * c := by omega
  have f3 : 16 * (d + 1) ≤ 17 * d := by omega
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3, Nat.zero_le (a * c * d)]

theorem I5 (r s : ℕ) (hr : 29 ≤ r) (hs : 29 ≤ s)
    (e : 3 * 9 * (11 * (r * s)) = 2 * (2 * (9 - 1) * (10 * ((r - 1) * (s - 1)))) + 1) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  have f2 : 28 * (c + 1) ≤ 29 * c := by omega
  have f3 : 28 * (d + 1) ≤ 29 * d := by omega
  nlinarith [Nat.mul_le_mul f2 f3, Nat.zero_le (c * d)]

theorem I6 (x p r s : ℕ) (hx : 9 ≤ x) (hp : 17 ≤ p) (hr : 23 ≤ r) (hs : 29 ≤ s)
    (e : 3 * x * (p * (r * s)) = 2 * (2 * (x - 1) * ((p - 1) * ((r - 1) * (s - 1)))) + 1) :
    False := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, p = b + 1 := ⟨p - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  have f1 : 8 * (a + 1) ≤ 9 * a := by omega
  have f2 : 16 * (b + 1) ≤ 17 * b := by omega
  have f3 : 22 * (c + 1) ≤ 23 * c := by omega
  have f4 : 28 * (d + 1) ≤ 29 * d := by omega
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3) f4,
    Nat.zero_le (a * b * c * d)]

theorem I7 (x y z p : ℕ) (hx : 9 ≤ x) (hy : 81 ≤ y) (hz : 81 ≤ z) (hp : 11 ≤ p)
    (e : 3 * (x * (y * z)) * p = 2 * (2 * ((x - 1) * ((y - 1) * (z - 1))) * (p - 1)) + 1) :
    False := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, z = c + 1 := ⟨z - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, p = d + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  have f1 : 8 * (a + 1) ≤ 9 * a := by omega
  have f2 : 80 * (b + 1) ≤ 81 * b := by omega
  have f3 : 80 * (c + 1) ≤ 81 * c := by omega
  have f4 : 10 * (d + 1) ≤ 11 * d := by omega
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3) f4,
    Nat.zero_le (a * b * c * d)]

theorem I8 (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (e : 3 * 9 * (5 * (r * s)) = 2 * (2 * (9 - 1) * (4 * ((r - 1) * (s - 1)))) + 1) : False := by
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  nlinarith [Nat.zero_le (c * d)]

/-! ### The arithmetic core -/

theorem core (C : Finset ℕ)
    (hC : ∀ c ∈ C, ∃ p i, p.Prime ∧ p ≠ 2 ∧ c = p ^ (2 ^ i))
    (hcard : C.card ≤ 5) (h2 : 2 ≤ C.card) (hnon3 : ∃ c ∈ C, ¬ 3 ∣ c)
    (hdvd : (∏ c ∈ C, (c - 1)) ∣ (∏ c ∈ C, c) - 1) : False := by
  classical
  have hodd : ∀ c ∈ C, 3 ≤ c ∧ Odd c := by
    intro c hc
    obtain ⟨p, i, hp, hp2, rfl⟩ := hC c hc
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact ⟨le_trans hp3 (Nat.le_self_pow (by positivity) p), (hp.odd_of_ne_two hp2).pow⟩
  have hPpos : 0 < ∏ x ∈ C, x := prod_pos (fun c hc => by have := (hodd c hc).1; omega)
  have L : ∀ d c, d ∣ ∏ x ∈ C, x → c ∈ C → d ∣ c - 1 → d = 1 :=
    fun d c h1 h2 h3 => lmod hPpos hdvd h1 h2 h3
  have R3 := ratio 3 ⟨1, rfl⟩ (by norm_num) C hodd
  have hgap := gap C (fun c hc => (hodd c hc).1) h2
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ x ∈ C, x := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ x ∈ C, (x - 1) := ⟨_, rfl⟩
  rw [← hP, ← hQ] at R3 hgap hdvd
  have hlt3 : P < 3 * Q := by
    obtain ⟨t, ht⟩ : ∃ t, t = C.card := ⟨_, rfl⟩
    rw [← ht] at R3
    have : t ≤ 5 := by omega
    have : 2 ≤ t := by omega
    interval_cases t <;> simp [prod_range_succ] at R3 <;> omega
  obtain ⟨m, hm⟩ := hdvd
  have hm3 : m < 3 := by
    by_contra hm3
    have : Q * 3 ≤ Q * m := Nat.mul_le_mul_left Q (by omega)
    omega
  interval_cases m
  · omega
  · omega
  have hPQ : P = 2 * Q + 1 := by omega
  -- `3` is a component
  have h3C : 3 ∈ C := by
    by_contra h3
    have h5 : ∀ c ∈ C, 5 ≤ c ∧ Odd c := by
      intro c hc
      obtain ⟨h1, h2'⟩ := hodd c hc
      refine ⟨?_, h2'⟩
      have hc3 : c ≠ 3 := by rintro rfl; exact h3 hc
      have hc4 : c ≠ 4 := by rintro rfl; exact absurd h2' (by decide)
      omega
    have R5 := ratio 5 ⟨2, rfl⟩ (by norm_num) C h5
    rw [← hP, ← hQ] at R5
    obtain ⟨t, ht⟩ : ∃ t, t = C.card := ⟨_, rfl⟩
    rw [← ht] at R5
    have : t ≤ 5 := by omega
    have : 2 ≤ t := by omega
    interval_cases t <;> simp [prod_range_succ] at R5 <;> omega
  have h3P : 3 ∣ P := by rw [hP]; exact dvd_prod_of_mem (fun x => x) h3C
  have hL3 : ∀ c ∈ C, ¬ 3 ∣ c - 1 := by
    intro c hc h
    have := L 3 c (by rw [← hP]; exact h3P) hc h
    omega
  -- split the components
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = C.filter (fun c => 3 ∣ c) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = C.filter (fun c => ¬ 3 ∣ c) := ⟨_, rfl⟩
  have hAmem : ∀ c, c ∈ A ↔ c ∈ C ∧ 3 ∣ c := by intro c; rw [hA, mem_filter]
  have hBmem : ∀ c, c ∈ B ↔ c ∈ C ∧ ¬ 3 ∣ c := by intro c; rw [hB, mem_filter]
  have hcardAB : A.card + B.card = C.card := by
    rw [hA, hB]; exact card_filter_add_card_filter_not _
  have hPAB : P = (∏ x ∈ A, x) * ∏ x ∈ B, x := by
    rw [hP, hA, hB]; exact (prod_filter_mul_prod_filter_not C _ _).symm
  have hQAB : Q = (∏ x ∈ A, (x - 1)) * ∏ x ∈ B, (x - 1) := by
    rw [hQ, hA, hB]; exact (prod_filter_mul_prod_filter_not C _ _).symm
  have hBp : ∀ c ∈ B, c.Prime ∧ c % 6 = 5 := by
    intro c hc
    obtain ⟨hcC, h3c⟩ := (hBmem c).1 hc
    have hn1 := hL3 c hcC
    have hoc := hodd c hcC
    obtain ⟨p, i, hp, hp2, rfl⟩ := hC _ hcC
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [pow_zero, pow_one] at h3c hn1 hoc ⊢
      refine ⟨hp, ?_⟩
      exact mod6 p h3c hn1 (Nat.odd_iff.1 hoc.2) hoc.1
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hsq : p ^ (2 ^ (j + 1)) = (p ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, pow_succ]
      rw [hsq] at h3c hn1
      have h' : ¬ 3 ∣ p ^ 2 ^ j := fun h => h3c (dvd_pow h two_ne_zero)
      have hm : (p ^ 2 ^ j) ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod]
        have : p ^ 2 ^ j % 3 = 1 ∨ p ^ 2 ^ j % 3 = 2 := by omega
        rcases this with h | h <;> simp [h]
      omega
  have hA3 : 3 ∈ A := (hAmem 3).2 ⟨h3C, dvd_refl 3⟩
  have hAx : ∀ x ∈ A.erase 3, x ∈ C ∧ (x = 9 ∨ (81 ≤ x ∧ 5 ∣ x - 1)) := by
    intro x hx
    obtain ⟨hx3, hxA⟩ := mem_erase.1 hx
    obtain ⟨hxC, h3x⟩ := (hAmem x).1 hxA
    refine ⟨hxC, ?_⟩
    obtain ⟨p, i, hp, hp2, rfl⟩ := hC _ hxC
    have hp3 : p = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow h3x)).symm
    subst hp3
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp at hx3
      · left; norm_num
    · right
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have e : 3 ^ 2 ^ (j + 2) = 81 ^ 2 ^ j := by
        rw [show 2 ^ (j + 2) = 4 * 2 ^ j by ring, pow_mul]; norm_num
      rw [e]
      have h81 : 81 ≤ 81 ^ 2 ^ j := Nat.le_self_pow (by positivity) 81
      have h5 : 81 ^ 2 ^ j % 5 = 1 := by rw [Nat.pow_mod]; norm_num
      exact ⟨h81, by omega⟩
  have h5C : 5 ∈ C → ∀ x ∈ A.erase 3, x = 9 := by
    intro h5C x hx
    obtain ⟨hxC, h | ⟨_, h5x⟩⟩ := hAx x hx
    · exact h
    · exfalso
      have := L 5 x (dvd_prod_of_mem (fun x => x) h5C) hxC h5x
      omega
  -- parity of the number of `3`-power components
  have hQmod : Q % 3 = 1 := by omega
  have hBmod : (∏ x ∈ B, (x - 1)) % 3 = 1 := by
    have : ∏ x ∈ B, (x - 1) % 3 = ∏ x ∈ B, 1 :=
      prod_congr rfl (fun x hx => by have := (hBp x hx).2; omega)
    rw [prod_nat_mod, this]; simp
  have hAmod : (∏ x ∈ A, (x - 1)) % 3 = 2 ^ A.card % 3 := by
    have : ∏ x ∈ A, (x - 1) % 3 = ∏ x ∈ A, 2 := prod_congr rfl (fun x hx => by
      obtain ⟨hxC, h3x⟩ := (hAmem x).1 hx
      have := (hodd x hxC).1
      omega)
    rw [prod_nat_mod, this, prod_const]
  have h2A : 2 ^ A.card % 3 = 1 := by
    have h := hQmod
    rw [hQAB, Nat.mul_mod, hAmod, hBmod] at h
    omega
  have hAeven : Even A.card := by
    rcases Nat.even_or_odd A.card with h | ⟨j, hj⟩
    · exact h
    · exfalso; rw [hj, two_pow_odd_mod] at h2A; omega
  have hBne : 1 ≤ B.card := by
    obtain ⟨c, hc, h3⟩ := hnon3
    exact card_pos.2 ⟨c, (hBmem c).2 ⟨hc, h3⟩⟩
  have hA1 : 1 ≤ A.card := card_pos.2 ⟨3, hA3⟩
  have hAc : A.card = 2 ∨ A.card = 4 := by obtain ⟨j, hj⟩ := hAeven; omega
  have hcardE : (A.erase 3).card = A.card - 1 := card_erase_of_mem hA3
  have hPA : ∏ x ∈ A, x = 3 * ∏ x ∈ A.erase 3, x := (mul_prod_erase A _ hA3).symm
  have hQA : ∏ x ∈ A, (x - 1) = (3 - 1) * ∏ x ∈ A.erase 3, (x - 1) :=
    (mul_prod_erase A (fun x => x - 1) hA3).symm
  have hBC : ∀ c ∈ B, c ∈ C := fun c hc => ((hBmem c).1 hc).1
  rcases hAc with hA2 | hA4
  · -- two `3`-power components: `3` and `x`
    obtain ⟨x, hx⟩ := card_eq_one.1 (show (A.erase 3).card = 1 by omega)
    obtain ⟨hxC, hx9⟩ := hAx x (by rw [hx]; exact mem_singleton_self x)
    have hPA' : ∏ x ∈ A, x = 3 * x := by rw [hPA, hx, prod_singleton]
    have hQA' : ∏ x ∈ A, (x - 1) = (3 - 1) * (x - 1) := by rw [hQA, hx, prod_singleton]
    have hB3 : B.card ≤ 3 := by omega
    rcases (show B.card = 1 ∨ B.card = 2 ∨ B.card = 3 by omega) with hB1 | hB2 | hB3'
    · obtain ⟨p, hpB⟩ := card_eq_one.1 hB1
      have hp := (hBp p (by rw [hpB]; exact mem_singleton_self p)).2
      have e : 3 * x * p = 2 * (2 * (x - 1) * (p - 1)) + 1 := by
        rw [hPAB, hQAB, hPA', hQA', hpB, prod_singleton, prod_singleton] at hPQ; exact hPQ
      rcases hx9 with rfl | ⟨h81, -⟩
      · omega
      · exact I1 x p h81 (by omega) e
    · obtain ⟨p, r, hpr, hpB⟩ := sort2 B hB2
      have hp := (hBp p (by rw [hpB]; simp)).2
      have hr := (hBp r (by rw [hpB]; simp)).2
      have e : 3 * x * (p * r) = 2 * (2 * (x - 1) * ((p - 1) * (r - 1))) + 1 := by
        rw [hPAB, hQAB, hPA', hQA', hpB, prod2 hpr, prod2 hpr] at hPQ; exact hPQ
      rcases (show p = 5 ∨ p = 11 ∨ 17 ≤ p by omega) with rfl | rfl | hp17
      · have hx' : x = 9 := h5C (hBC 5 (by rw [hpB]; simp)) x (by rw [hx]; simp)
        subst hx'; omega
      · rcases hx9 with rfl | ⟨h81, -⟩
        · omega
        · exact I2 x r h81 (by omega) e
      · exact I3 x p r (by rcases hx9 with rfl | ⟨h, -⟩ <;> omega) hp17 (by omega) e
    · obtain ⟨p, r, s, hpr, hrs, hpB⟩ := sort3 B hB3'
      have hp := (hBp p (by rw [hpB]; simp)).2
      have hr := (hBp r (by rw [hpB]; simp)).2
      have hs := (hBp s (by rw [hpB]; simp)).2
      have e : 3 * x * (p * (r * s)) =
          2 * (2 * (x - 1) * ((p - 1) * ((r - 1) * (s - 1)))) + 1 := by
        rw [hPAB, hQAB, hPA', hQA', hpB, prod3 hpr hrs, prod3 hpr hrs] at hPQ; exact hPQ
      rcases (show p = 5 ∨ p = 11 ∨ 17 ≤ p by omega) with rfl | rfl | hp17
      · have hx' : x = 9 := h5C (hBC 5 (by rw [hpB]; simp)) x (by rw [hx]; simp)
        subst hx'
        exact I8 r s (by omega) (by omega) e
      · rcases hx9 with rfl | ⟨h81, -⟩
        · rcases (show r = 17 ∨ r = 23 ∨ 29 ≤ r by omega) with rfl | rfl | hr29
          · omega
          · omega
          · exact I5 r s hr29 (by omega) e
        · exact I4 x r s h81 (by omega) (by omega) e
      · exact I6 x p r s (by rcases hx9 with rfl | ⟨h, -⟩ <;> omega) hp17 (by omega) (by omega) e
  · -- four `3`-power components and one prime
    obtain ⟨x, y, z, hxy, hyz, hxE⟩ := sort3 (A.erase 3) (by omega)
    obtain ⟨hxC, hx9⟩ := hAx x (by rw [hxE]; simp)
    obtain ⟨hyC, hy9⟩ := hAx y (by rw [hxE]; simp)
    obtain ⟨hzC, hz9⟩ := hAx z (by rw [hxE]; simp)
    obtain ⟨p, hpB⟩ := card_eq_one.1 (show B.card = 1 by omega)
    have hp := (hBp p (by rw [hpB]; exact mem_singleton_self p)).2
    have e : 3 * (x * (y * z)) * p = 2 * (2 * ((x - 1) * ((y - 1) * (z - 1))) * (p - 1)) + 1 := by
      rw [hPAB, hQAB, hPA, hQA, hxE, prod3 hxy hyz, prod3 hxy hyz, hpB, prod_singleton,
        prod_singleton] at hPQ
      exact hPQ
    rcases (show p = 5 ∨ 11 ≤ p by omega) with rfl | hp11
    · have h1 := h5C (hBC 5 (by rw [hpB]; simp)) x (by rw [hxE]; simp)
      have h2 := h5C (hBC 5 (by rw [hpB]; simp)) y (by rw [hxE]; simp)
      omega
    · have hy81 : 81 ≤ y := by rcases hx9 with h | ⟨h, -⟩ <;> rcases hy9 with h' | ⟨h', -⟩ <;> omega
      have hz81 : 81 ≤ z := by omega
      exact I7 x y z p (by rcases hx9 with h | ⟨h, -⟩ <;> omega) hy81 hz81 hp11 e

/-! ### From `n` to its infinitary components -/

theorem bits_eq (e : ℕ) :
    (range (e + 1)).filter (fun i => e.testBit i) = e.bitIndices.toFinset := by
  ext i
  simp only [mem_filter, mem_range, List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 := Nat.ge_two_pow_of_testBit h
    have h2 := Nat.lt_two_pow_self (n := i)
    omega

theorem bits_sum (e : ℕ) : ∑ i ∈ (range (e + 1)).filter (fun i => e.testBit i), 2 ^ i = e := by
  rw [bits_eq]
  first
    | exact Finset.Nat.sum_toFinset_bitIndices_two_pow e
    | exact Finset.Nat.twoPowSum_toFinset_bitIndices e
    | (rw [List.sum_toFinset _ Nat.bitIndices_nodup]; exact Nat.sum_map_two_pow_bitIndices e)

theorem bits_card (e : ℕ) :
    ((range (e + 1)).filter (fun i => e.testBit i)).card = e.bitIndices.length := by
  rw [bits_eq, List.toFinset_card_of_nodup Nat.bitIndices_nodup]

theorem main : OMA.R_oeis_a340088_R1_H2_R1.H1 := by
  classical
  intro n hn hcard hbits ha
  have hdvd := OMA.R_oeis_a340088_R1.iphi_dvd_of_a n ha
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Σ _ : ℕ, ℕ), S = n.primeFactors.sigma
      (fun p => (range (n.factorization p + 1)).filter (fun i => (n.factorization p).testBit i)) :=
    ⟨_, rfl⟩
  have hF1 : OMA.S_oeis_a340088.iphi n = ∏ s ∈ S, (s.1 ^ (2 ^ s.2) - 1) := by
    rw [hS, prod_sigma, OMA.S_oeis_a340088.iphi]
    refine prod_congr rfl (fun p _ => ?_)
    dsimp only
    rw [prod_filter]
  have hF2 : n = ∏ s ∈ S, s.1 ^ (2 ^ s.2) := by
    rw [hS, prod_sigma]
    refine (Nat.prod_primeFactors_pow_factorization hn0).trans (prod_congr rfl (fun p _ => ?_))
    dsimp only
    rw [prod_pow_eq_pow_sum, bits_sum]
  have hF3 : S.card = ∑ p ∈ n.primeFactors, (n.factorization p).bitIndices.length := by
    rw [hS, card_sigma]
    exact sum_congr rfl (fun p _ => bits_card _)
  have hinj : Set.InjOn (fun s : (Σ _ : ℕ, ℕ) => s.1 ^ (2 ^ s.2)) S := by
    rintro ⟨p, i⟩ hs ⟨q, j⟩ ht h
    rw [mem_coe, hS, mem_sigma] at hs ht
    have hp := Nat.prime_of_mem_primeFactors hs.1
    have hq := Nat.prime_of_mem_primeFactors ht.1
    simp only at h hp hq
    obtain ⟨rfl, hij⟩ := Nat.Prime.pow_inj' hp hq (by positivity) (by positivity) h
    have : i = j := Nat.pow_right_injective (le_refl 2) hij
    subst this; rfl
  have hbit : ∀ p ∈ n.primeFactors, ∃ i, i ∈ (range (n.factorization p + 1)).filter
      (fun i => (n.factorization p).testBit i) := by
    intro p hp
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.pos_iff_ne_zero.1 hpos)
    refine ⟨i, ?_⟩
    rw [bits_eq]; simpa using hi
  refine core (S.image (fun s => s.1 ^ (2 ^ s.2))) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨⟨p, i⟩, hs, rfl⟩ := mem_image.1 hc
    rw [hS, mem_sigma] at hs
    have hp := Nat.prime_of_mem_primeFactors hs.1
    have hpn := Nat.dvd_of_mem_primeFactors hs.1
    refine ⟨p, i, hp, ?_, rfl⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 hpn)
  · rw [card_image_of_injOn hinj, hF3]; exact hbits
  · rw [card_image_of_injOn hinj, hS, card_sigma]
    calc 2 ≤ n.primeFactors.card := hcard
      _ = ∑ p ∈ n.primeFactors, 1 := card_eq_sum_ones _
      _ ≤ _ := sum_le_sum (fun p hp => by
          obtain ⟨i, hi⟩ := hbit p hp
          exact card_pos.2 ⟨i, hi⟩)
  · obtain ⟨p, hp, hp3⟩ := exists_mem_ne (by omega : 1 < n.primeFactors.card) 3
    obtain ⟨i, hi⟩ := hbit p hp
    refine ⟨p ^ (2 ^ i), mem_image.2 ⟨⟨p, i⟩, by rw [hS, mem_sigma]; exact ⟨hp, hi⟩, rfl⟩, ?_⟩
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).1
      (Nat.prime_three.dvd_of_dvd_pow h3)
    exact hp3 this.symm
  · rw [prod_image hinj, prod_image hinj, ← hF1, ← hF2]
    exact hdvd

end OMA.A340088H1

theorem OMA.solution : OMA.R_oeis_a340088_R1_H2_R1.H1 := OMA.A340088H1.main
