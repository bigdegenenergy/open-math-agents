import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1
import Mathlib

/-! Parity window for `Erdos1135.erdos_1135.R2.H1.R3.H2.R1.H1`.

If `n ≡ m [MOD 2 ^ (j + 1)]` then `T n ≡ T m [MOD 2 ^ j]`, so the parities of
`T^[i] n` for `i < 12` depend only on `n % 4096`. A kernel-evaluated checker finds, for each
of the 78 listed residues `r`, a `k ≤ 12` with `27 * #(odd steps before k) ≤ 17 * k`. -/

namespace OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1

def T (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

def L : List ℕ := [231, 287, 347, 367, 383, 423, 463, 507, 575, 583, 615, 735, 815, 879, 923,
  935, 975, 999, 1019, 1087, 1231, 1311, 1371, 1391, 1435, 1447, 1531, 1599, 1607, 1647, 1703,
  1759, 1787, 1823, 1839, 1855, 1947, 1999, 2023, 2031, 2203, 2239, 2335, 2351, 2395, 2415,
  2471, 2555, 2587, 2591, 2623, 2631, 2783, 2863, 2907, 2971, 2975, 3023, 3047, 3119, 3143,
  3295, 3359, 3419, 3439, 3495, 3559, 3579, 3647, 3655, 3675, 3807, 3887, 3911, 3995, 4047,
  4063, 4071]

def cnt (n k : ℕ) : ℕ := ((Finset.range k).filter fun i => T^[i] n % 2 = 1).card

def chk : Bool :=
  L.all fun r => (List.range 13).any fun k => decide (1 ≤ k) && decide (27 * cnt r k ≤ 17 * k)

theorem chk_true : chk = true := by decide +kernel

theorem T_even (a : ℕ) : T (2 * a) = a := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem T_odd (a : ℕ) : T (2 * a + 1) = 3 * a + 2 := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem T_modEq {j n m : ℕ} (h : n ≡ m [MOD 2 ^ (j + 1)]) : T n ≡ T m [MOD 2 ^ j] := by
  rw [pow_succ'] at h
  have h2 : n ≡ m [MOD 2] := Nat.ModEq.of_mul_right _ h
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [T_even, T_even]
    exact Nat.ModEq.mul_left_cancel' two_ne_zero h
  · exfalso
    unfold Nat.ModEq at h2
    omega
  · exfalso
    unfold Nat.ModEq at h2
    omega
  · rw [T_odd, T_odd]
    have h' : 2 * a ≡ 2 * b [MOD 2 * 2 ^ j] := Nat.ModEq.add_right_cancel' 1 h
    have hab := Nat.ModEq.mul_left_cancel' two_ne_zero h'
    exact (hab.mul_left 3).add_right 2

theorem iter_modEq : ∀ i j n m : ℕ, n ≡ m [MOD 2 ^ (i + j)] → T^[i] n ≡ T^[i] m [MOD 2 ^ j] := by
  intro i
  induction i with
  | zero => intro j n m h; simpa using h
  | succ i ih =>
    intro j n m h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    apply T_modEq
    rwa [show i + j + 1 = i + 1 + j by omega]

theorem par (n i : ℕ) (hi : i < 12) : T^[i] n % 2 = T^[i] (n % 4096) % 2 := by
  have h : n ≡ n % 4096 [MOD 2 ^ (i + (12 - i))] := by
    rw [show i + (12 - i) = 12 by omega, show (2 : ℕ) ^ 12 = 4096 by norm_num]
    exact (Nat.mod_modEq n 4096).symm
  have h2 := iter_modEq i (12 - i) n (n % 4096) h
  have hd : (2 : ℕ) ∣ 2 ^ (12 - i) := dvd_pow_self 2 (by omega)
  exact Nat.ModEq.of_dvd hd h2

theorem cnt_eq (n k : ℕ) (hk : k ≤ 12) : cnt n k = cnt (n % 4096) k := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  rw [par n i (by omega)]

end OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R3_H2_R1.H1 := by
  intro n hn
  have hc := OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1.chk_true
  simp only [OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1.chk, List.all_eq_true] at hc
  have hr := hc (n % 4096) hn
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨k, hk13, hk1, hkc⟩ := hr
  refine ⟨k, hk1, by omega, ?_⟩
  show 27 * OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1.cnt n k ≤ 17 * k
  rw [OMA.P_Erdos1135_erdos_1135_R2_H1_R3_H2_R1_H1.cnt_eq n k (by omega)]
  exact hkc
