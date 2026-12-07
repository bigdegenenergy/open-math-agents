import OMAStatements.S_mo_288210

open OMA.S_mo_288210

namespace OMA.P_mo_288210

def f (m : ℕ) : ℤ × ℤ := applyWord (bits m).tail (1, 1)

lemma bits_pos (m : ℕ) (hm : 1 ≤ m) : bits m = bits (m / 2) ++ [(m % 2 == 1)] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [bits]

lemma bits_ne (m : ℕ) (hm : 1 ≤ m) : bits m ≠ [] := by
  rw [bits_pos m hm]; simp

lemma applyWord_append (l1 l2 : List Bool) (p : ℤ × ℤ) :
    applyWord (l1 ++ l2) p = applyWord l2 (applyWord l1 p) := by
  induction l1 generalizing p with
  | nil => rfl
  | cons b bs ih => exact ih _

lemma f_two_mul (m : ℕ) (hm : 1 ≤ m) : f (2 * m) = step false (f m) := by
  have h1 : bits (2 * m) = bits m ++ [false] := by
    rw [bits_pos (2 * m) (by omega)]
    have h2 : 2 * m / 2 = m := by omega
    have h3 : 2 * m % 2 = 0 := by omega
    rw [h2, h3]; rfl
  unfold f
  rw [h1, List.tail_append_singleton_of_ne_nil (bits_ne m hm), applyWord_append]
  rfl

lemma f_two_mul_add_one (m : ℕ) (hm : 1 ≤ m) : f (2 * m + 1) = step true (f m) := by
  have h1 : bits (2 * m + 1) = bits m ++ [true] := by
    rw [bits_pos (2 * m + 1) (by omega)]
    have h2 : (2 * m + 1) / 2 = m := by omega
    have h3 : (2 * m + 1) % 2 = 1 := by omega
    rw [h2, h3]; rfl
  unfold f
  rw [h1, List.tail_append_singleton_of_ne_nil (bits_ne m hm), applyWord_append]
  rfl

lemma f_one : f 1 = (1, 1) := by
  have h0 : bits 0 = [] := by rw [bits]
  unfold f
  rw [bits_pos 1 le_rfl, show (1 : ℕ) / 2 = 0 from rfl, h0]
  rfl

lemma mirror (m : ℕ) (hm : 1 ≤ m) :
    ∃ m', 1 ≤ m' ∧ m' < 2 * m ∧ (2 ≤ m → m' ≠ m) ∧ f m' = (f m).swap := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
    · subst hk
      have hk1 : 1 ≤ k := by omega
      obtain ⟨k', h1, h2, _, h4⟩ := ih k (by omega) hk1
      refine ⟨2 * k' + 1, by omega, by omega, fun _ => by omega, ?_⟩
      rw [f_two_mul_add_one k' h1, f_two_mul k hk1, h4]
      simp only [step, Prod.swap, Bool.false_eq_true, ↓reduceIte]
      ext <;> simp [add_comm]
    · subst hk
      rcases Nat.eq_zero_or_pos k with h0 | hk1
      · subst h0
        exact ⟨1, le_rfl, by omega, fun h => by omega, by rw [f_one]; rfl⟩
      · obtain ⟨k', h1, h2, _, h4⟩ := ih k (by omega) hk1
        refine ⟨2 * k', by omega, by omega, fun _ => by omega, ?_⟩
        rw [f_two_mul k' h1, f_two_mul_add_one k hk1, h4]
        simp only [step, Prod.swap, Bool.false_eq_true, ↓reduceIte]
        ext <;> simp [add_comm]

lemma key (k N : ℕ) (h : k + 1 = N) : cw k = f N := by
  subst h; rfl

lemma f2 : f 2 = (1, 2) := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, f_two_mul 1 le_rfl, f_one]; rfl

lemma f3 : f 3 = (2, 1) := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, f_two_mul_add_one 1 le_rfl, f_one]; rfl

lemma f4 : f 4 = (1, 3) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, f_two_mul 2 (by omega), f2]; rfl

lemma f5 : f 5 = (3, 2) := by
  rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, f_two_mul_add_one 2 (by omega), f2]; rfl

lemma f6 : f 6 = (2, 3) := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, f_two_mul 3 (by omega), f3]; rfl

end OMA.P_mo_288210

open OMA.P_mo_288210 in
theorem OMA.solution : type_of% @OMA.S_mo_288210.main := by
  intro n
  have hcw : ∀ k, cw k = f (k + 1) := fun k => rfl
  constructor
  · rintro ⟨i, j, hij, hjn, hcol⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · omega
    · omega
    · interval_cases j <;> interval_cases i <;>
        norm_num [hcw, f_one, f2, f3, f4, f5, f6, Col] at hcol
    · interval_cases j <;> interval_cases i <;>
        norm_num [hcw, f_one, f2, f3, f4, f5, f6, Col] at hcol
    · interval_cases j <;> interval_cases i <;>
        norm_num [hcw, f_one, f2, f3, f4, f5, f6, Col] at hcol
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨h0, h1, h2, h4, h5⟩ := hn
    have hr : (n + 1) % 4 < 4 := Nat.mod_lt _ (by omega)
    set m := (n + 1) / 4 with hm
    have hdiv : n + 1 = 4 * m + (n + 1) % 4 := by omega
    interval_cases hmod : (n + 1) % 4
    · -- n + 1 = 4 m
      have hm1 : 1 ≤ m := by omega
      refine ⟨m - 1, 2 * m - 1, by omega, by omega, ?_⟩
      rw [key (m - 1) m (by omega), key (2 * m - 1) (2 * m) (by omega),
        key n (2 * (2 * m)) (by omega), f_two_mul (2 * m) (by omega), f_two_mul m hm1]
      simp only [Col, step, Bool.false_eq_true, ↓reduceIte]
      ring
    · -- n + 1 = 4 m + 1
      have hm2 : 2 ≤ m := by omega
      obtain ⟨m', g1, g2, g3, g4⟩ := mirror m (by omega)
      have hne := g3 hm2
      have hC : cw n = step true (step false (f m)) := by
        rw [key n (2 * (2 * m) + 1) (by omega), f_two_mul_add_one (2 * m) (by omega),
          f_two_mul m (by omega)]
      have hA : f (2 * m) = step false (f m) := f_two_mul m (by omega)
      have hB : f (2 * m') = step false (f m).swap := by rw [f_two_mul m' g1, g4]
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨2 * m' - 1, 2 * m - 1, by omega, by omega, ?_⟩
        rw [key (2 * m' - 1) (2 * m') (by omega), key (2 * m - 1) (2 * m) (by omega), hC, hA, hB]
        simp only [Col, step, Prod.swap, Bool.false_eq_true,
          ↓reduceIte]
        ring
      · refine ⟨2 * m - 1, 2 * m' - 1, by omega, by omega, ?_⟩
        rw [key (2 * m' - 1) (2 * m') (by omega), key (2 * m - 1) (2 * m) (by omega), hC, hA, hB]
        simp only [Col, step, Prod.swap, Bool.false_eq_true,
          ↓reduceIte]
        ring
    · -- n + 1 = 4 m + 2
      have hm2 : 2 ≤ m := by omega
      obtain ⟨m', g1, g2, g3, g4⟩ := mirror m (by omega)
      have hne := g3 hm2
      have hC : cw n = step false (step true (f m)) := by
        rw [key n (2 * (2 * m + 1)) (by omega), f_two_mul (2 * m + 1) (by omega),
          f_two_mul_add_one m (by omega)]
      have hA : f (2 * m + 1) = step true (f m) := f_two_mul_add_one m (by omega)
      have hB : f (2 * m' + 1) = step true (f m).swap := by rw [f_two_mul_add_one m' g1, g4]
      rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨2 * m', 2 * m, by omega, by omega, ?_⟩
        rw [key (2 * m') (2 * m' + 1) (by omega), key (2 * m) (2 * m + 1) (by omega), hC, hA, hB]
        simp only [Col, step, Prod.swap, Bool.false_eq_true,
          ↓reduceIte]
        ring
      · refine ⟨2 * m, 2 * m', by omega, by omega, ?_⟩
        rw [key (2 * m') (2 * m' + 1) (by omega), key (2 * m) (2 * m + 1) (by omega), hC, hA, hB]
        simp only [Col, step, Prod.swap, Bool.false_eq_true,
          ↓reduceIte]
        ring
    · -- n + 1 = 4 m + 3
      have hm1 : 1 ≤ m := by omega
      refine ⟨m - 1, 2 * m, by omega, by omega, ?_⟩
      rw [key (m - 1) m (by omega), key (2 * m) (2 * m + 1) (by omega),
        key n (2 * (2 * m + 1) + 1) (by omega), f_two_mul_add_one (2 * m + 1) (by omega),
        f_two_mul_add_one m hm1]
      simp only [Col, step, ↓reduceIte]
      ring
