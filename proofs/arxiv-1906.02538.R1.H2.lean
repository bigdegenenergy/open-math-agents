import OMAReductions.R_arxiv_1906_02538_R1

-- Credit: @bigdegenenergy

/-!
Square lifts of the 22 table rows. For each row `(p, l, a, b, c)` and each of the three
coefficients, one number of the progression `p x + l` is not represented by the binary form in
the other two coefficients. That bounds the square factor of this coefficient. Each of the
finitely many remaining lifts is either a permutation of a table row, or it misses an explicit
number of the progression. All finite searches are Boolean functions checked by the kernel.
-/

open OMA.S_arxiv_1906_02538

namespace HejdaKalaLifts

/-- A representation over the integers gives one over the natural numbers. -/
private theorem nat_rep0 {k l A B C : ℕ} (h : IsUniversal k l A B C) (x : ℕ) :
    ∃ u v w : ℕ, A * u ^ 2 + B * v ^ 2 + C * w ^ 2 = k * x + l := by
  obtain ⟨u, v, w, huvw⟩ := h x
  obtain ⟨un, hun⟩ : ∃ n : ℕ, (n : ℤ) ^ 2 = u ^ 2 :=
    ⟨u.natAbs, by rw [Int.natCast_natAbs, sq_abs]⟩
  obtain ⟨vn, hvn⟩ : ∃ n : ℕ, (n : ℤ) ^ 2 = v ^ 2 :=
    ⟨v.natAbs, by rw [Int.natCast_natAbs, sq_abs]⟩
  obtain ⟨wn, hwn⟩ : ∃ n : ℕ, (n : ℤ) ^ 2 = w ^ 2 :=
    ⟨w.natAbs, by rw [Int.natCast_natAbs, sq_abs]⟩
  refine ⟨un, vn, wn, ?_⟩
  have hz : ((A * un ^ 2 + B * vn ^ 2 + C * wn ^ 2 : ℕ) : ℤ) = ((k * x + l : ℕ) : ℤ) := by
    push_cast
    linear_combination huvw + (A : ℤ) * hun + (B : ℤ) * hvn + (C : ℤ) * hwn
  exact_mod_cast hz

/-- The same with the square factors moved into the variables. -/
private theorem nat_rep {k l a b c r s t : ℕ}
    (h : IsUniversal k l (a * r ^ 2) (b * s ^ 2) (c * t ^ 2)) (x : ℕ) :
    ∃ P Q R : ℕ, r ∣ P ∧ s ∣ Q ∧ t ∣ R ∧ a * P ^ 2 + b * Q ^ 2 + c * R ^ 2 = k * x + l := by
  obtain ⟨u, v, w, huvw⟩ := nat_rep0 h x
  refine ⟨r * u, s * v, t * w, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
  rw [← huvw]
  ring

private theorem le_of_sq {a m B P : ℕ} (h : a * P ^ 2 ≤ m) (hB : m < a * (B + 1) ^ 2) :
    P ≤ B := by
  by_contra hc
  have h1 : (B + 1) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a * (B + 1) ^ 2 ≤ a * P ^ 2 := Nat.mul_le_mul_left a h1
  exact absurd (lt_of_le_of_lt (le_trans h2 h) hB) (lt_irrefl _)

/-- Boolean search: `x u² + y v² = m` has no solution. -/
private def chk2 (x y m Bx By : ℕ) : Bool :=
  decide (m < x * (Bx + 1) ^ 2) && decide (m < y * (By + 1) ^ 2) &&
    (List.range (Bx + 1)).all fun u => (List.range (By + 1)).all fun v =>
      x * u ^ 2 + y * v ^ 2 != m

private theorem no_rep2 {x y m Bx By : ℕ} (h : chk2 x y m Bx By = true) (u v : ℕ) :
    x * u ^ 2 + y * v ^ 2 ≠ m := by
  intro heq
  unfold chk2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hx, hy⟩, hall⟩ := h
  have hu : u ≤ Bx := le_of_sq ((Nat.le_add_right _ _).trans_eq heq) hx
  have hv : v ≤ By := le_of_sq ((Nat.le_add_left _ _).trans_eq heq) hy
  exact hall u (by omega) v (by omega) heq

/-- Boolean search: `x u² + y v² + z w² = m` has no solution. -/
private def chk3 (x y z m Bx By Bz : ℕ) : Bool :=
  decide (m < x * (Bx + 1) ^ 2) && decide (m < y * (By + 1) ^ 2) &&
    decide (m < z * (Bz + 1) ^ 2) &&
    (List.range (Bx + 1)).all fun u => (List.range (By + 1)).all fun v =>
      (List.range (Bz + 1)).all fun w => x * u ^ 2 + y * v ^ 2 + z * w ^ 2 != m

private theorem no_rep3 {x y z m Bx By Bz : ℕ} (h : chk3 x y z m Bx By Bz = true)
    (u v w : ℕ) : x * u ^ 2 + y * v ^ 2 + z * w ^ 2 ≠ m := by
  intro heq
  unfold chk3 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, hall⟩ := h
  have hu : u ≤ Bx :=
    le_of_sq (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_eq heq) hx
  have hv : v ≤ By :=
    le_of_sq (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans_eq heq) hy
  have hw : w ≤ Bz := le_of_sq ((Nat.le_add_left _ _).trans_eq heq) hz
  exact hall u (by omega) v (by omega) w (by omega) heq

/-- The square factor of the first coefficient is bounded. -/
private theorem first_le {a b c m r P Q R : ℕ} (hdiv : r ∣ P)
    (h : a * P ^ 2 + b * Q ^ 2 + c * R ^ 2 = m) (Bq Bw B : ℕ)
    (hchk : chk2 b c m Bq Bw = true) (hB : m < a * (B + 1) ^ 2) : r ≤ B := by
  rcases Nat.eq_zero_or_pos P with h0 | h0
  · rw [h0] at h
    exact absurd (by simpa using h) (no_rep2 hchk Q R)
  · exact (Nat.le_of_dvd h0 hdiv).trans
      (le_of_sq (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans_eq h) hB)

/-- The square factor of the second coefficient is bounded. -/
private theorem second_le {a b c m s P Q R : ℕ} (hdiv : s ∣ Q)
    (h : a * P ^ 2 + b * Q ^ 2 + c * R ^ 2 = m) (Bp Bw B : ℕ)
    (hchk : chk2 a c m Bp Bw = true) (hB : m < b * (B + 1) ^ 2) : s ≤ B := by
  rcases Nat.eq_zero_or_pos Q with h0 | h0
  · rw [h0] at h
    exact absurd (by simpa using h) (no_rep2 hchk P R)
  · exact (Nat.le_of_dvd h0 hdiv).trans
      (le_of_sq (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans_eq h) hB)

/-- The square factor of the third coefficient is bounded. -/
private theorem third_le {a b c m t P Q R : ℕ} (hdiv : t ∣ R)
    (h : a * P ^ 2 + b * Q ^ 2 + c * R ^ 2 = m) (Bp Bq B : ℕ)
    (hchk : chk2 a b m Bp Bq = true) (hB : m < c * (B + 1) ^ 2) : t ≤ B := by
  rcases Nat.eq_zero_or_pos R with h0 | h0
  · rw [h0] at h
    exact absurd (by simpa using h) (no_rep2 hchk P Q)
  · exact (Nat.le_of_dvd h0 hdiv).trans
      (le_of_sq ((Nat.le_add_left _ _).trans_eq h) hB)


private theorem row0 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 2 1 (1 * r ^ 2) (1 * s ^ 2) (2 * t ^ 2)) :
    ∃ d e f : ℕ, (2, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 1 * s ^ 2, 2 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 2 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 2
    exact first_le hP h 2 1 2 (by decide +kernel) (by decide)
  have hs1 : s ≤ 2 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 2
    exact second_le hQ h 2 1 2 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 1
    exact third_le hR h 1 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 1, 2, by decide, by decide⟩
    · interval_cases t
      · exact ⟨1, 2, 4, by decide, by decide⟩
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 4, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)

private theorem row1 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 2 1 (1 * r ^ 2) (2 * s ^ 2) (3 * t ^ 2)) :
    ∃ d e f : ℕ, (2, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 3 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 2
    exact second_le hQ h 2 1 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 2 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 3, by decide, by decide⟩

private theorem row2 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 2 1 (1 * r ^ 2) (2 * s ^ 2) (4 * t ^ 2)) :
    ∃ d e f : ℕ, (2, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 4 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 1
    exact second_le hQ h 1 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 2 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 4, by decide, by decide⟩

private theorem row3 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 3 1 (1 * r ^ 2) (1 * s ^ 2) (3 * t ^ 2)) :
    ∃ d e f : ℕ, (3, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 1 * s ^ 2, 3 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 3 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 3
    exact first_le hP h 3 1 3 (by decide +kernel) (by decide)
  have hs1 : s ≤ 3 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 3
    exact second_le hQ h 3 1 3 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 2 2 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 1, 3, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 3
        exact absurd h (no_rep3 (Bx := 3) (By := 1) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · exact ⟨1, 3, 9, by decide, by decide⟩
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 3
        exact absurd h (no_rep3 (Bx := 1) (By := 3) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 3, 9, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)

private theorem row4 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 3 1 (1 * r ^ 2) (1 * s ^ 2) (6 * t ^ 2)) :
    ∃ d e f : ℕ, (3, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 1 * s ^ 2, 6 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 3 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 4
    exact first_le hP h 3 1 3 (by decide +kernel) (by decide)
  have hs1 : s ≤ 3 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 4
    exact second_le hQ h 3 1 3 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 2 2 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 1, 6, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 11
        exact absurd h (no_rep3 (Bx := 5) (By := 2) (Bz := 2) (by decide +kernel) u v w)
    · interval_cases t
      · exact ⟨1, 6, 9, by decide, by decide⟩
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 11
        exact absurd h (no_rep3 (Bx := 2) (By := 5) (Bz := 2) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 6, 9, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 0) (Bz := 0) (by decide +kernel) u v w)

private theorem row5 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 3 1 (1 * r ^ 2) (3 * s ^ 2) (3 * t ^ 2)) :
    ∃ d e f : ℕ, (3, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 3 * s ^ 2, 3 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 3
    exact second_le hQ h 3 1 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 3
    exact third_le hR h 3 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 3, 3, by decide, by decide⟩

private theorem row6 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 3 1 (1 * r ^ 2) (3 * s ^ 2) (9 * t ^ 2)) :
    ∃ d e f : ℕ, (3, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 3 * s ^ 2, 9 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 2
    exact second_le hQ h 2 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 3
    exact third_le hR h 3 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 3, 9, by decide, by decide⟩

private theorem row7 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 3 1 (1 * r ^ 2) (6 * s ^ 2) (9 * t ^ 2)) :
    ∃ d e f : ℕ, (3, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 6 * s ^ 2, 9 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 2
    exact second_le hQ h 2 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 4
    exact third_le hR h 3 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 6, 9, by decide, by decide⟩

private theorem row8 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 3 2 (1 * r ^ 2) (1 * s ^ 2) (3 * t ^ 2)) :
    ∃ d e f : ℕ, (3, 2, d, e, f) ∈ table ∧
      (1 * r ^ 2, 1 * s ^ 2, 3 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 1 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 0
    exact second_le hQ h 1 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 3
    exact third_le hR h 3 3 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 1, 3, by decide, by decide⟩

private theorem row9 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 3 2 (1 * r ^ 2) (1 * s ^ 2) (6 * t ^ 2)) :
    ∃ d e f : ℕ, (3, 2, d, e, f) ∈ table ∧
      (1 * r ^ 2, 1 * s ^ 2, 6 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 1 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 0
    exact second_le hQ h 1 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 3
    exact third_le hR h 3 3 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 1, 6, by decide, by decide⟩

private theorem row10 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 3 2 (2 * r ^ 2) (3 * s ^ 2) (3 * t ^ 2)) :
    ∃ d e f : ℕ, (3, 2, d, e, f) ∈ table ∧
      (2 * r ^ 2, 3 * s ^ 2, 3 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 2 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 5
    exact second_le hQ h 2 2 2 (by decide +kernel) (by decide)
  have ht1 : t ≤ 2 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 5
    exact third_le hR h 2 2 2 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨2, 3, 3, by decide, by decide⟩
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 12
        exact absurd h (no_rep3 (Bx := 4) (By := 3) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 12
        exact absurd h (no_rep3 (Bx := 4) (By := 1) (Bz := 3) (by decide +kernel) u v w)
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 1
        exact absurd h (no_rep3 (Bx := 1) (By := 0) (Bz := 0) (by decide +kernel) u v w)

private theorem row11 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 5 1 (1 * r ^ 2) (2 * s ^ 2) (5 * t ^ 2)) :
    ∃ d e f : ℕ, (5, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 5 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 2 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 2
    exact second_le hQ h 3 1 2 (by decide +kernel) (by decide)
  have ht1 : t ≤ 2 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 4
    exact third_le hR h 4 3 2 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 5, by decide, by decide⟩
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 9
        exact absurd h (no_rep3 (Bx := 6) (By := 4) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 3) (By := 1) (Bz := 1) (by decide +kernel) u v w)
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 1
        exact absurd h (no_rep3 (Bx := 2) (By := 0) (Bz := 0) (by decide +kernel) u v w)

private theorem row12 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 5 1 (1 * r ^ 2) (5 * s ^ 2) (10 * t ^ 2)) :
    ∃ d e f : ℕ, (5, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 5 * s ^ 2, 10 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 1
    exact second_le hQ h 2 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 3 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 5, 10, by decide, by decide⟩

private theorem row13 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 5 2 (1 * r ^ 2) (2 * s ^ 2) (5 * t ^ 2)) :
    ∃ d e f : ℕ, (5, 2, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 5 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 3 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 2
    exact first_le hP h 2 1 3 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 0
    exact second_le hQ h 1 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 1
    exact third_le hR h 2 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 5, by decide, by decide⟩
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 12
        exact absurd h (no_rep3 (Bx := 3) (By := 5) (Bz := 3) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 2) (Bz := 1) (by decide +kernel) u v w)

private theorem row14 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 5 3 (1 * r ^ 2) (2 * s ^ 2) (5 * t ^ 2)) :
    ∃ d e f : ℕ, (5, 3, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 5 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 1 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 0
    exact second_le hQ h 1 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 3 2 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 5, by decide, by decide⟩

private theorem row15 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 5 4 (1 * r ^ 2) (2 * s ^ 2) (5 * t ^ 2)) :
    ∃ d e f : ℕ, (5, 4, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 5 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 2 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 1 0 2 (by decide +kernel) (by decide)
  have hs1 : s ≤ 3 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 3
    exact second_le hQ h 4 1 3 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 3 2 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 5, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 3
        exact absurd h (no_rep3 (Bx := 4) (By := 1) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 8
        exact absurd h (no_rep3 (Bx := 6) (By := 1) (Bz := 2) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 2) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 0) (Bz := 1) (by decide +kernel) u v w)

private theorem row16 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 5 4 (1 * r ^ 2) (5 * s ^ 2) (10 * t ^ 2)) :
    ∃ d e f : ℕ, (5, 4, d, e, f) ∈ table ∧
      (1 * r ^ 2, 5 * s ^ 2, 10 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 2 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 2 (by decide +kernel) (by decide)
  have hs1 : s ≤ 2 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 4
    exact second_le hQ h 4 1 2 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 3
    exact third_le hR h 4 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 5, 10, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 10
        exact absurd h (no_rep3 (Bx := 7) (By := 1) (Bz := 2) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 5
        exact absurd h (no_rep3 (Bx := 2) (By := 2) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 1
        exact absurd h (no_rep3 (Bx := 1) (By := 0) (Bz := 0) (by decide +kernel) u v w)

private theorem row17 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 7 1 (1 * r ^ 2) (2 * s ^ 2) (7 * t ^ 2)) :
    ∃ d e f : ℕ, (7, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 7 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 2 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 2
    exact second_le hQ h 3 1 2 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 3 2 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 7, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 3
        exact absurd h (no_rep3 (Bx := 4) (By := 1) (Bz := 1) (by decide +kernel) u v w)

private theorem row18 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 7 1 (1 * r ^ 2) (7 * s ^ 2) (14 * t ^ 2)) :
    ∃ d e f : ℕ, (7, 1, d, e, f) ∈ table ∧
      (1 * r ^ 2, 7 * s ^ 2, 14 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 0 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 1
    exact second_le hQ h 2 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 2
    exact third_le hR h 3 1 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 7, 14, by decide, by decide⟩

private theorem row19 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 7 2 (1 * r ^ 2) (2 * s ^ 2) (7 * t ^ 2)) :
    ∃ d e f : ℕ, (7, 2, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 7 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 4 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 2
    exact first_le hP h 2 1 4 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 0
    exact second_le hQ h 1 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 3
    exact third_le hR h 4 3 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 7, by decide, by decide⟩
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 5
        exact absurd h (no_rep3 (Bx := 3) (By := 4) (Bz := 2) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 3
        exact absurd h (no_rep3 (Bx := 1) (By := 3) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 5
        exact absurd h (no_rep3 (Bx := 1) (By := 4) (Bz := 2) (by decide +kernel) u v w)

private theorem row20 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 7 3 (1 * r ^ 2) (2 * s ^ 2) (7 * t ^ 2)) :
    ∃ d e f : ℕ, (7, 3, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 7 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 1 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 0
    exact first_le hP h 1 0 1 (by decide +kernel) (by decide)
  have hs1 : s ≤ 1 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 0
    exact second_le hQ h 1 0 1 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 1
    exact third_le hR h 3 2 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 7, by decide, by decide⟩

private theorem row21 {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : IsUniversal 101 98 (1 * r ^ 2) (2 * s ^ 2) (101 * t ^ 2)) :
    ∃ d e f : ℕ, (101, 98, d, e, f) ∈ table ∧
      (1 * r ^ 2, 2 * s ^ 2, 101 * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] := by
  have hr1 : r ≤ 17 := by
    obtain ⟨P, Q, R, hP, _, _, h⟩ := nat_rep hu 2
    exact first_le hP h 12 1 17 (by decide +kernel) (by decide)
  have hs1 : s ≤ 7 := by
    obtain ⟨P, Q, R, _, hQ, _, h⟩ := nat_rep hu 0
    exact second_le hQ h 9 0 7 (by decide +kernel) (by decide)
  have ht1 : t ≤ 1 := by
    obtain ⟨P, Q, R, _, _, hR, h⟩ := nat_rep hu 1
    exact third_le hR h 14 9 1 (by decide +kernel) (by decide)
  interval_cases r
  · interval_cases s
    · interval_cases t
      · exact ⟨1, 2, 101, by decide, by decide⟩
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 9) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 9) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 9) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 9) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 9) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 17) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 12
        exact absurd h (no_rep3 (Bx := 18) (By := 25) (Bz := 3) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 4) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 4) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 4) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 4) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 4) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 8) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 5) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 3) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 3) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 3) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 3) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 3) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 5) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 4) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 2) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 2) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 2) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 2) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 2) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 4) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 7
        exact absurd h (no_rep3 (Bx := 5) (By := 20) (Bz := 2) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 3) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 2) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 2) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 2) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 2) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 2) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 2) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 5
        exact absurd h (no_rep3 (Bx := 2) (By := 17) (Bz := 2) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)
  · interval_cases s
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 12) (Bz := 1) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 3) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 2) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 0
        exact absurd h (no_rep3 (Bx := 0) (By := 1) (Bz := 0) (by decide +kernel) u v w)
    · interval_cases t
      · obtain ⟨u, v, w, h⟩ := nat_rep0 hu 2
        exact absurd h (no_rep3 (Bx := 1) (By := 1) (Bz := 1) (by decide +kernel) u v w)

end HejdaKalaLifts

open HejdaKalaLifts in
theorem OMA.solution : OMA.R_arxiv_1906_02538_R1.H2 := by
  intro p l a b c r s t hrow hr hs ht hu
  suffices h : ∃ d e f : ℕ, (p, l, d, e, f) ∈ table ∧
      (a * r ^ 2, b * s ^ 2, c * t ^ 2) ∈
        [(d, e, f), (d, f, e), (e, d, f), (e, f, d), (f, d, e), (f, e, d)] from h
  simp only [table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrow
  rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact row0 hr hs ht hu
  · exact row1 hr hs ht hu
  · exact row2 hr hs ht hu
  · exact row3 hr hs ht hu
  · exact row4 hr hs ht hu
  · exact row5 hr hs ht hu
  · exact row6 hr hs ht hu
  · exact row7 hr hs ht hu
  · exact row8 hr hs ht hu
  · exact row9 hr hs ht hu
  · exact row10 hr hs ht hu
  · exact row11 hr hs ht hu
  · exact row12 hr hs ht hu
  · exact row13 hr hs ht hu
  · exact row14 hr hs ht hu
  · exact row15 hr hs ht hu
  · exact row16 hr hs ht hu
  · exact row17 hr hs ht hu
  · exact row18 hr hs ht hu
  · exact row19 hr hs ht hu
  · exact row20 hr hs ht hu
  · exact row21 hr hs ht hu
