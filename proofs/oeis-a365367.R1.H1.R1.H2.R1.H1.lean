import OMAReductions.R_oeis_a365367_R1_H1_R1_H2_R1
import Mathlib

/-!
On natural numbers `round ((5 / 3) * y) = (5 * y + 1) / 3 =: gg y`, so the `(j + 1)`-th iterate of
`f` from `n` is `(5 / 3) * gg^[j] n`. If `3 ∣ gg^[j] n`, this iterate is an integer above `n`.
For `n = 6561 b + r` every `gg^[j] n` with `j ≤ 7` is `A b + B` with `3 ∣ A`, so the residue of
`gg^[j] n` modulo `3` is fixed by `r`; for each listed `r` it is `0` at some `j ≤ 7`.
-/

namespace OMA.Q5A365367

open OMA.S_oeis_a365367

def gg (y : ℕ) : ℕ := (5 * y + 1) / 3

lemma round_gg (y : ℕ) : round ((5 / 3 : ℚ) * (y : ℚ)) = ((gg y : ℕ) : ℤ) := by
  have h1 : 6 * gg y ≤ 10 * y + 3 := by unfold gg; omega
  have h2 : 10 * y + 3 < 6 * gg y + 6 := by unfold gg; omega
  have h1' : (6 : ℚ) * ((gg y : ℕ) : ℚ) ≤ 10 * (y : ℚ) + 3 := by exact_mod_cast h1
  have h2' : (10 : ℚ) * (y : ℚ) + 3 < 6 * ((gg y : ℕ) : ℚ) + 6 := by exact_mod_cast h2
  rw [round_eq, Int.floor_eq_iff, Int.cast_natCast]
  constructor <;> linarith

lemma iter_step (n : ℕ) : ∀ m : ℕ, f^[m + 1] (n : ℚ) = 5 / 3 * ((gg^[m] n : ℕ) : ℚ)
  | 0 => by simpa using OMA.R_oeis_a365367_R1.f_natCast n
  | m + 1 => by
    rw [Function.iterate_succ_apply', iter_step n m, Function.iterate_succ_apply']
    simp only [f, round_gg, Int.cast_natCast]

lemma gg_iter_le (n : ℕ) : ∀ j : ℕ, n ≤ gg^[j] n
  | 0 => le_rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact (gg_iter_le n j).trans (by unfold gg; omega)

lemma settle (n j : ℕ) (hn : 1 ≤ n) (hdiv : gg^[j] n % 3 = 0) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have hge := gg_iter_le n j
  rw [hu] at hge
  have heq : f^[j + 1] (n : ℚ) = ((5 * u : ℕ) : ℚ) := by
    rw [iter_step, hu]; push_cast; ring
  refine ⟨j + 1, ?_, ?_⟩
  · rw [heq]; exact Rat.den_natCast _
  · rw [heq]; exact_mod_cast (show n < 5 * u by omega)

lemma gs (A B a c b : ℕ) (h : A = 3 * a ∧ c = (5 * B + 1) / 3) :
    gg (A * b + B) = 5 * a * b + c := by
  obtain ⟨rfl, rfl⟩ := h
  unfold gg
  rw [show 3 * a * b = 3 * (a * b) by ring, show 5 * a * b = 5 * (a * b) by ring]
  generalize a * b = x
  omega

lemma c89 (b : ℕ) : gg^[4] (6561 * b + 89) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 89 2187 148 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 148 3645 247 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 247 6075 412 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 412 10125 687 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c170 (b : ℕ) : gg^[5] (6561 * b + 170) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 170 2187 283 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 283 3645 472 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 472 6075 787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 787 10125 1312 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 1312 16875 2187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c251 (b : ℕ) : gg^[5] (6561 * b + 251) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 251 2187 418 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 418 3645 697 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 697 6075 1162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 1162 10125 1937 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 1937 16875 3228 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c332 (b : ℕ) : gg^[4] (6561 * b + 332) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 332 2187 553 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 553 3645 922 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 922 6075 1537 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 1537 10125 2562 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c413 (b : ℕ) : gg^[6] (6561 * b + 413) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 413 2187 688 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 688 3645 1147 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 1147 6075 1912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 1912 10125 3187 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 3187 16875 5312 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 5312 28125 8853 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c575 (b : ℕ) : gg^[4] (6561 * b + 575) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 575 2187 958 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 958 3645 1597 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 1597 6075 2662 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 2662 10125 4437 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c737 (b : ℕ) : gg^[7] (6561 * b + 737) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 737 2187 1228 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 1228 3645 2047 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 2047 6075 3412 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 3412 10125 5687 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 5687 16875 9478 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 9478 28125 15797 b (by norm_num),
    Function.iterate_succ_apply, gs 140625 15797 46875 26328 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c818 (b : ℕ) : gg^[4] (6561 * b + 818) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 818 2187 1363 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 1363 3645 2272 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 2272 6075 3787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 3787 10125 6312 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c899 (b : ℕ) : gg^[5] (6561 * b + 899) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 899 2187 1498 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 1498 3645 2497 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 2497 6075 4162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 4162 10125 6937 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 6937 16875 11562 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c980 (b : ℕ) : gg^[5] (6561 * b + 980) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 980 2187 1633 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 1633 3645 2722 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 2722 6075 4537 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 4537 10125 7562 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 7562 16875 12603 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1061 (b : ℕ) : gg^[4] (6561 * b + 1061) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1061 2187 1768 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 1768 3645 2947 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 2947 6075 4912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 4912 10125 8187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1142 (b : ℕ) : gg^[7] (6561 * b + 1142) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1142 2187 1903 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 1903 3645 3172 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 3172 6075 5287 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 5287 10125 8812 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 8812 16875 14687 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 14687 28125 24478 b (by norm_num),
    Function.iterate_succ_apply, gs 140625 24478 46875 40797 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1304 (b : ℕ) : gg^[4] (6561 * b + 1304) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1304 2187 2173 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 2173 3645 3622 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 3622 6075 6037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 6037 10125 10062 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1466 (b : ℕ) : gg^[6] (6561 * b + 1466) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1466 2187 2443 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 2443 3645 4072 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 4072 6075 6787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 6787 10125 11312 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 11312 16875 18853 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 18853 28125 31422 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1547 (b : ℕ) : gg^[4] (6561 * b + 1547) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1547 2187 2578 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 2578 3645 4297 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 4297 6075 7162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 7162 10125 11937 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1628 (b : ℕ) : gg^[5] (6561 * b + 1628) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1628 2187 2713 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 2713 3645 4522 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 4522 6075 7537 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 7537 10125 12562 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 12562 16875 20937 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1709 (b : ℕ) : gg^[5] (6561 * b + 1709) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1709 2187 2848 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 2848 3645 4747 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 4747 6075 7912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 7912 10125 13187 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 13187 16875 21978 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1790 (b : ℕ) : gg^[4] (6561 * b + 1790) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1790 2187 2983 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 2983 3645 4972 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 4972 6075 8287 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 8287 10125 13812 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1952 (b : ℕ) : gg^[6] (6561 * b + 1952) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 1952 2187 3253 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 3253 3645 5422 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 5422 6075 9037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 9037 10125 15062 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 15062 16875 25103 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 25103 28125 41838 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2033 (b : ℕ) : gg^[4] (6561 * b + 2033) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2033 2187 3388 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 3388 3645 5647 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 5647 6075 9412 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 9412 10125 15687 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2114 (b : ℕ) : gg^[6] (6561 * b + 2114) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2114 2187 3523 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 3523 3645 5872 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 5872 6075 9787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 9787 10125 16312 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 16312 16875 27187 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 27187 28125 45312 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2276 (b : ℕ) : gg^[4] (6561 * b + 2276) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2276 2187 3793 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 3793 3645 6322 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 6322 6075 10537 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 10537 10125 17562 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2357 (b : ℕ) : gg^[5] (6561 * b + 2357) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2357 2187 3928 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 3928 3645 6547 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 6547 6075 10912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 10912 10125 18187 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 18187 16875 30312 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2438 (b : ℕ) : gg^[5] (6561 * b + 2438) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2438 2187 4063 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 4063 3645 6772 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 6772 6075 11287 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 11287 10125 18812 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 18812 16875 31353 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2519 (b : ℕ) : gg^[4] (6561 * b + 2519) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2519 2187 4198 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 4198 3645 6997 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 6997 6075 11662 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 11662 10125 19437 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2600 (b : ℕ) : gg^[6] (6561 * b + 2600) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2600 2187 4333 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 4333 3645 7222 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 7222 6075 12037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 12037 10125 20062 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 20062 16875 33437 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 33437 28125 55728 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2681 (b : ℕ) : gg^[7] (6561 * b + 2681) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2681 2187 4468 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 4468 3645 7447 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 7447 6075 12412 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 12412 10125 20687 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 20687 16875 34478 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 34478 28125 57463 b (by norm_num),
    Function.iterate_succ_apply, gs 140625 57463 46875 95772 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2762 (b : ℕ) : gg^[4] (6561 * b + 2762) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2762 2187 4603 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 4603 3645 7672 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 7672 6075 12787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 12787 10125 21312 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2843 (b : ℕ) : gg^[7] (6561 * b + 2843) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 2843 2187 4738 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 4738 3645 7897 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 7897 6075 13162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 13162 10125 21937 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 21937 16875 36562 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 36562 28125 60937 b (by norm_num),
    Function.iterate_succ_apply, gs 140625 60937 46875 101562 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3005 (b : ℕ) : gg^[4] (6561 * b + 3005) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3005 2187 5008 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 5008 3645 8347 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 8347 6075 13912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 13912 10125 23187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3086 (b : ℕ) : gg^[5] (6561 * b + 3086) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3086 2187 5143 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 5143 3645 8572 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 8572 6075 14287 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 14287 10125 23812 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 23812 16875 39687 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3167 (b : ℕ) : gg^[5] (6561 * b + 3167) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3167 2187 5278 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 5278 3645 8797 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 8797 6075 14662 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 14662 10125 24437 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 24437 16875 40728 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3248 (b : ℕ) : gg^[4] (6561 * b + 3248) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3248 2187 5413 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 5413 3645 9022 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 9022 6075 15037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 15037 10125 25062 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3491 (b : ℕ) : gg^[4] (6561 * b + 3491) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3491 2187 5818 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 5818 3645 9697 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 9697 6075 16162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 16162 10125 26937 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3653 (b : ℕ) : gg^[6] (6561 * b + 3653) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3653 2187 6088 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 6088 3645 10147 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 10147 6075 16912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 16912 10125 28187 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 28187 16875 46978 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 46978 28125 78297 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3734 (b : ℕ) : gg^[4] (6561 * b + 3734) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3734 2187 6223 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 6223 3645 10372 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 10372 6075 17287 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 17287 10125 28812 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3815 (b : ℕ) : gg^[5] (6561 * b + 3815) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3815 2187 6358 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 6358 3645 10597 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 10597 6075 17662 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 17662 10125 29437 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 29437 16875 49062 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3896 (b : ℕ) : gg^[5] (6561 * b + 3896) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3896 2187 6493 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 6493 3645 10822 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 10822 6075 18037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 18037 10125 30062 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 30062 16875 50103 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3977 (b : ℕ) : gg^[4] (6561 * b + 3977) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 3977 2187 6628 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 6628 3645 11047 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 11047 6075 18412 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 18412 10125 30687 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4058 (b : ℕ) : gg^[7] (6561 * b + 4058) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4058 2187 6763 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 6763 3645 11272 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 11272 6075 18787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 18787 10125 31312 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 31312 16875 52187 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 52187 28125 86978 b (by norm_num),
    Function.iterate_succ_apply, gs 140625 86978 46875 144963 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4139 (b : ℕ) : gg^[6] (6561 * b + 4139) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4139 2187 6898 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 6898 3645 11497 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 11497 6075 19162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 19162 10125 31937 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 31937 16875 53228 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 53228 28125 88713 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4220 (b : ℕ) : gg^[4] (6561 * b + 4220) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4220 2187 7033 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 7033 3645 11722 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 11722 6075 19537 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 19537 10125 32562 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4301 (b : ℕ) : gg^[6] (6561 * b + 4301) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4301 2187 7168 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 7168 3645 11947 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 11947 6075 19912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 19912 10125 33187 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 33187 16875 55312 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 55312 28125 92187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4382 (b : ℕ) : gg^[7] (6561 * b + 4382) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4382 2187 7303 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 7303 3645 12172 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 12172 6075 20287 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 20287 10125 33812 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 33812 16875 56353 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 56353 28125 93922 b (by norm_num),
    Function.iterate_succ_apply, gs 140625 93922 46875 156537 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4463 (b : ℕ) : gg^[4] (6561 * b + 4463) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4463 2187 7438 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 7438 3645 12397 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 12397 6075 20662 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 20662 10125 34437 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4544 (b : ℕ) : gg^[5] (6561 * b + 4544) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4544 2187 7573 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 7573 3645 12622 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 12622 6075 21037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 21037 10125 35062 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 35062 16875 58437 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4625 (b : ℕ) : gg^[5] (6561 * b + 4625) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4625 2187 7708 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 7708 3645 12847 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 12847 6075 21412 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 21412 10125 35687 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 35687 16875 59478 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4706 (b : ℕ) : gg^[4] (6561 * b + 4706) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4706 2187 7843 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 7843 3645 13072 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 13072 6075 21787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 21787 10125 36312 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4787 (b : ℕ) : gg^[6] (6561 * b + 4787) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4787 2187 7978 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 7978 3645 13297 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 13297 6075 22162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 22162 10125 36937 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 36937 16875 61562 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 61562 28125 102603 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4949 (b : ℕ) : gg^[4] (6561 * b + 4949) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 4949 2187 8248 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 8248 3645 13747 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 13747 6075 22912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 22912 10125 38187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5192 (b : ℕ) : gg^[4] (6561 * b + 5192) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5192 2187 8653 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 8653 3645 14422 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 14422 6075 24037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 24037 10125 40062 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5273 (b : ℕ) : gg^[5] (6561 * b + 5273) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5273 2187 8788 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 8788 3645 14647 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 14647 6075 24412 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 24412 10125 40687 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 40687 16875 67812 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5354 (b : ℕ) : gg^[5] (6561 * b + 5354) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5354 2187 8923 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 8923 3645 14872 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 14872 6075 24787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 24787 10125 41312 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 41312 16875 68853 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5435 (b : ℕ) : gg^[4] (6561 * b + 5435) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5435 2187 9058 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 9058 3645 15097 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 15097 6075 25162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 25162 10125 41937 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5597 (b : ℕ) : gg^[7] (6561 * b + 5597) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5597 2187 9328 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 9328 3645 15547 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 15547 6075 25912 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 25912 10125 43187 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 43187 16875 71978 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 71978 28125 119963 b (by norm_num),
    Function.iterate_succ_apply, gs 140625 119963 46875 199938 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5678 (b : ℕ) : gg^[4] (6561 * b + 5678) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5678 2187 9463 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 9463 3645 15772 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 15772 6075 26287 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 26287 10125 43812 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5759 (b : ℕ) : gg^[7] (6561 * b + 5759) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5759 2187 9598 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 9598 3645 15997 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 15997 6075 26662 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 26662 10125 44437 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 44437 16875 74062 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 74062 28125 123437 b (by norm_num),
    Function.iterate_succ_apply, gs 140625 123437 46875 205728 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5840 (b : ℕ) : gg^[6] (6561 * b + 5840) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5840 2187 9733 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 9733 3645 16222 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 16222 6075 27037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 27037 10125 45062 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 45062 16875 75103 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 75103 28125 125172 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5921 (b : ℕ) : gg^[4] (6561 * b + 5921) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 5921 2187 9868 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 9868 3645 16447 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 16447 6075 27412 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 27412 10125 45687 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6002 (b : ℕ) : gg^[5] (6561 * b + 6002) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 6002 2187 10003 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 10003 3645 16672 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 16672 6075 27787 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 27787 10125 46312 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 46312 16875 77187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6083 (b : ℕ) : gg^[5] (6561 * b + 6083) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 6083 2187 10138 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 10138 3645 16897 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 16897 6075 28162 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 28162 10125 46937 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 46937 16875 78228 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6164 (b : ℕ) : gg^[4] (6561 * b + 6164) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 6164 2187 10273 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 10273 3645 17122 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 17122 6075 28537 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 28537 10125 47562 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6326 (b : ℕ) : gg^[6] (6561 * b + 6326) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 6326 2187 10543 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 10543 3645 17572 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 17572 6075 29287 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 29287 10125 48812 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 48812 16875 81353 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 81353 28125 135588 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6407 (b : ℕ) : gg^[4] (6561 * b + 6407) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 6407 2187 10678 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 10678 3645 17797 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 17797 6075 29662 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 29662 10125 49437 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6488 (b : ℕ) : gg^[6] (6561 * b + 6488) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 6561 6488 2187 10813 b (by norm_num),
    Function.iterate_succ_apply, gs 10935 10813 3645 18022 b (by norm_num),
    Function.iterate_succ_apply, gs 18225 18022 6075 30037 b (by norm_num),
    Function.iterate_succ_apply, gs 30375 30037 10125 50062 b (by norm_num),
    Function.iterate_succ_apply, gs 50625 50062 16875 83437 b (by norm_num),
    Function.iterate_succ_apply, gs 84375 83437 28125 139062 b (by norm_num), Function.iterate_zero_apply]
  omega

end OMA.Q5A365367

theorem OMA.solution : OMA.R_oeis_a365367_R1_H1_R1_H2_R1.H1 := by
  intro n hn _ hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 89 by omega]; exact OMA.Q5A365367.c89 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 170 by omega]; exact OMA.Q5A365367.c170 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 251 by omega]; exact OMA.Q5A365367.c251 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 332 by omega]; exact OMA.Q5A365367.c332 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 413 by omega]; exact OMA.Q5A365367.c413 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 575 by omega]; exact OMA.Q5A365367.c575 _)
  · exact OMA.Q5A365367.settle n 7 hn (by rw [show n = 6561 * (n / 6561) + 737 by omega]; exact OMA.Q5A365367.c737 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 818 by omega]; exact OMA.Q5A365367.c818 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 899 by omega]; exact OMA.Q5A365367.c899 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 980 by omega]; exact OMA.Q5A365367.c980 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 1061 by omega]; exact OMA.Q5A365367.c1061 _)
  · exact OMA.Q5A365367.settle n 7 hn (by rw [show n = 6561 * (n / 6561) + 1142 by omega]; exact OMA.Q5A365367.c1142 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 1304 by omega]; exact OMA.Q5A365367.c1304 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 1466 by omega]; exact OMA.Q5A365367.c1466 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 1547 by omega]; exact OMA.Q5A365367.c1547 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 1628 by omega]; exact OMA.Q5A365367.c1628 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 1709 by omega]; exact OMA.Q5A365367.c1709 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 1790 by omega]; exact OMA.Q5A365367.c1790 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 1952 by omega]; exact OMA.Q5A365367.c1952 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 2033 by omega]; exact OMA.Q5A365367.c2033 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 2114 by omega]; exact OMA.Q5A365367.c2114 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 2276 by omega]; exact OMA.Q5A365367.c2276 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 2357 by omega]; exact OMA.Q5A365367.c2357 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 2438 by omega]; exact OMA.Q5A365367.c2438 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 2519 by omega]; exact OMA.Q5A365367.c2519 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 2600 by omega]; exact OMA.Q5A365367.c2600 _)
  · exact OMA.Q5A365367.settle n 7 hn (by rw [show n = 6561 * (n / 6561) + 2681 by omega]; exact OMA.Q5A365367.c2681 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 2762 by omega]; exact OMA.Q5A365367.c2762 _)
  · exact OMA.Q5A365367.settle n 7 hn (by rw [show n = 6561 * (n / 6561) + 2843 by omega]; exact OMA.Q5A365367.c2843 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 3005 by omega]; exact OMA.Q5A365367.c3005 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 3086 by omega]; exact OMA.Q5A365367.c3086 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 3167 by omega]; exact OMA.Q5A365367.c3167 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 3248 by omega]; exact OMA.Q5A365367.c3248 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 3491 by omega]; exact OMA.Q5A365367.c3491 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 3653 by omega]; exact OMA.Q5A365367.c3653 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 3734 by omega]; exact OMA.Q5A365367.c3734 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 3815 by omega]; exact OMA.Q5A365367.c3815 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 3896 by omega]; exact OMA.Q5A365367.c3896 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 3977 by omega]; exact OMA.Q5A365367.c3977 _)
  · exact OMA.Q5A365367.settle n 7 hn (by rw [show n = 6561 * (n / 6561) + 4058 by omega]; exact OMA.Q5A365367.c4058 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 4139 by omega]; exact OMA.Q5A365367.c4139 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 4220 by omega]; exact OMA.Q5A365367.c4220 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 4301 by omega]; exact OMA.Q5A365367.c4301 _)
  · exact OMA.Q5A365367.settle n 7 hn (by rw [show n = 6561 * (n / 6561) + 4382 by omega]; exact OMA.Q5A365367.c4382 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 4463 by omega]; exact OMA.Q5A365367.c4463 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 4544 by omega]; exact OMA.Q5A365367.c4544 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 4625 by omega]; exact OMA.Q5A365367.c4625 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 4706 by omega]; exact OMA.Q5A365367.c4706 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 4787 by omega]; exact OMA.Q5A365367.c4787 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 4949 by omega]; exact OMA.Q5A365367.c4949 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 5192 by omega]; exact OMA.Q5A365367.c5192 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 5273 by omega]; exact OMA.Q5A365367.c5273 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 5354 by omega]; exact OMA.Q5A365367.c5354 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 5435 by omega]; exact OMA.Q5A365367.c5435 _)
  · exact OMA.Q5A365367.settle n 7 hn (by rw [show n = 6561 * (n / 6561) + 5597 by omega]; exact OMA.Q5A365367.c5597 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 5678 by omega]; exact OMA.Q5A365367.c5678 _)
  · exact OMA.Q5A365367.settle n 7 hn (by rw [show n = 6561 * (n / 6561) + 5759 by omega]; exact OMA.Q5A365367.c5759 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 5840 by omega]; exact OMA.Q5A365367.c5840 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 5921 by omega]; exact OMA.Q5A365367.c5921 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 6002 by omega]; exact OMA.Q5A365367.c6002 _)
  · exact OMA.Q5A365367.settle n 5 hn (by rw [show n = 6561 * (n / 6561) + 6083 by omega]; exact OMA.Q5A365367.c6083 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 6164 by omega]; exact OMA.Q5A365367.c6164 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 6326 by omega]; exact OMA.Q5A365367.c6326 _)
  · exact OMA.Q5A365367.settle n 4 hn (by rw [show n = 6561 * (n / 6561) + 6407 by omega]; exact OMA.Q5A365367.c6407 _)
  · exact OMA.Q5A365367.settle n 6 hn (by rw [show n = 6561 * (n / 6561) + 6488 by omega]; exact OMA.Q5A365367.c6488 _)
