import OMAStatements.S_mo_194510
import Mathlib.Tactic

open OMA.S_mo_194510

namespace OMA.P_mo_194510

def score (x y : ℕ) : ℤ :=
  (x : ℤ) - (y : ℤ) - if y < x then 1 else 0

lemma score_step (i x y : ℕ) (h : x ≠ y) :
    score (simple i x) (simple i y) ≤ score x y + 1 := by
  simp only [score, simple, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma eval_cons (i : ℕ) (w : List ℕ) :
    evaluate (i :: w) = simple i * evaluate w := rfl

lemma score_bound (w : List ℕ) (x y : ℕ) (h : x ≠ y) :
    score (evaluate w x) (evaluate w y) ≤ score x y + (w.length : ℤ) := by
  induction w with
  | nil =>
    simp [evaluate, Equiv.Perm.one_apply]
  | cons i w ih =>
    have hs := score_step i (evaluate w x) (evaluate w y) (fun e => h ((evaluate w).injective e))
    rw [eval_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [List.length_cons, Nat.cast_succ]
    omega

lemma mem_word (n i : ℕ) (h : i ∈ word n) : i ≤ n := by
  induction n with
  | zero => simpa [word] using h
  | succ n ih =>
    rw [word, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · omega
    · have hh := ih h
      omega
    · simp at h
      omega

lemma eval_word (n : ℕ) : evaluate (word n) = Equiv.swap 0 (n + 1) := by
  induction n with
  | zero => simp [evaluate, word, simple]
  | succ n ih =>
    rw [word, eval_cons]
    have he : evaluate (word n ++ [n + 1]) = evaluate (word n) * simple (n + 1) := by
      simp [evaluate, List.prod_append]
    rw [he, ih, ← mul_assoc]
    unfold simple
    rw [Equiv.swap_mul_swap_mul_swap (by omega : (0 : ℕ) ≠ n + 1)
      (by omega : (0 : ℕ) ≠ n + 1 + 1), Equiv.swap_comm]

lemma len_word (n : ℕ) : (word n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [word, List.length_cons, List.length_append, List.length_nil, ih]
    omega

lemma count_zero (n : ℕ) : (word n).count 0 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : n + 1 ≠ 0 := by omega
    simp [word, List.count_cons_of_ne h, ih, h]

lemma count_top (n : ℕ) (h : 0 < n) : (word n).count n = 2 := by
  cases n with
  | zero => omega
  | succ n =>
    have hm : n + 1 ∉ word n := fun hm => by
      have := mem_word n (n + 1) hm
      omega
    simp [word, List.count_eq_zero_of_not_mem hm]

end OMA.P_mo_194510

open OMA.P_mo_194510

theorem OMA.solution : type_of% @OMA.S_mo_194510.main := by
  intro n
  refine ⟨mem_word n, eval_word n, len_word n, ?_, fun h => ⟨count_zero n, count_top n h⟩⟩
  intro w _ hw
  have hb := score_bound w 0 (n + 1) (by omega)
  rw [hw, Equiv.swap_apply_left, Equiv.swap_apply_right] at hb
  have hn : 0 < n + 1 := by omega
  simp [score, hn] at hb
  rw [len_word]
  omega
