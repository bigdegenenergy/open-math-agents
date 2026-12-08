import OMAStatements.S_mo_425056

open OMA.S_mo_425056
open Finset

namespace OMA.P_mo_425056

def cum (m j : ℕ) : ℂ := ∑ k ∈ range (j+1), (m.choose k : ℂ)

lemma cum_step (m j : ℕ) :
    cum (m+1) (j+1) = 2 * cum m j + (m.choose (j+1) : ℂ) := by
  unfold cum
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_succ_succ', Nat.cast_add, sum_add_distrib]
  have hs := (sum_range_succ' (fun k : ℕ => (m.choose k : ℂ)) (j+1)).symm
  simp only [Nat.choose_zero_right, Nat.cast_one] at hs
  rw [add_assoc, hs]
  rw [sum_range_succ (fun k : ℕ => (m.choose k : ℂ)) (j+1)]
  ring

def row (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ range (m+1), f k * (m.choose k : ℂ)

def rhs (f : ℕ → ℂ) (K : ℕ) : ℂ :=
  ∑ n ∈ range (K+1), f n * cum (K+1) (K-n)

lemma rhs_step (f : ℕ → ℂ) (K : ℕ) :
    rhs f (K+1) = 2 * rhs f K + row f (K+1) := by
  unfold rhs row
  rw [sum_range_succ, sum_range_succ (fun k => f k * (((K+1).choose k : ℕ) : ℂ))]
  have h : ∀ n ∈ range (K+1),
      f n * cum (K+1+1) (K+1-n) =
        2 * (f n * cum (K+1) (K-n)) + f n * (((K+1).choose n : ℕ) : ℂ) := by
    intro n hn
    have hn' : n ≤ K := by simpa using hn
    have he : K+1-n = K-n+1 := by omega
    have hs := Nat.choose_symm (n := K+1) (k := n) (by omega)
    rw [he, cum_step, ← he, hs]
    ring
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum]
  have hc : cum (K+1+1) 0 = 1 := by simp [cum]
  simp only [Nat.sub_self, hc, Nat.choose_self, Nat.cast_one]
  ring

lemma identity (f : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ range (K+1), (1 / (2:ℂ)^(n+1)) * row f n =
    (1 / (2:ℂ)^(K+1)) * rhs f K := by
  induction K with
  | zero => simp [row, rhs, cum]
  | succ K ih =>
    rw [sum_range_succ, ih, rhs_step, pow_succ (2:ℂ) (K+1)]
    have hn : (2:ℂ)^(K+1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    <;> ring

end OMA.P_mo_425056

open OMA.P_mo_425056

theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro s K
  congr 1
  let f : ℕ → ℂ := fun n => (-1)^n / ((n:ℂ)+1)^s
  calc
    _ = ∑ n ∈ range (K+1), (1 / (2:ℂ)^(n+1)) * row f n := by
      apply sum_congr rfl
      intro n hn
      congr 1
      unfold row
      apply sum_congr rfl
      intro k hk
      dsimp [f]
      rw [mul_div_assoc, mul_comm (n.choose k : ℂ)]
    _ = (1 / (2:ℂ)^(K+1)) * rhs f K := identity f K
    _ = _ := by
      congr 1
      unfold rhs
      apply sum_congr rfl
      intro n hn
      congr 1
      unfold cum
      symm
      simpa only [Nat.add_sub_cancel] using
        (sum_range_reflect (fun k : ℕ => ((K+1).choose k : ℂ)) (K-n+1))
