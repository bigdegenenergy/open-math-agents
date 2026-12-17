import OMAReductions.R_oeis_a182134_R1

/-!
# Upper endpoints of the A182134 windows increase from index 16

Write `q = prime(n)`, `r = prime(n+1)` and `N = n(n+2)`, so `(n+1)^2 = N + 1`.

* `r ≥ q + 2`, because `q` is odd and `q + 1` is even.
* Bernoulli: `2 q^j ≤ (q+2)^j` for `j = (q+1)/2`, so `2^K q^N ≤ (q+2)^N`
  with `K = N / j`.  Hence `q ≤ 2^K` is enough for `q^(N+1) ≤ r^N`.
* Chebyshev, in integers: `2^m ≤ (m+1) lcm(1..m) ≤ (m+1) m^π(m)`.  So
  `(m+1) m^(n-1) < 2^m` gives `π(m) ≥ n`, that is `prime(n) ≤ m`.
* For `n ≥ 128` take `t = log₂ n` and `m = 2n(t+1)`; both conditions follow
  from `2(t+1)^2 ≤ 2^t ≤ n`.
* For `16 ≤ n < 128` a table of `m` values is checked by the kernel
  (`m = prime(n)` by prime counting for `n < 35`, the Chebyshev test above
  for `35 ≤ n < 128`).
-/

namespace OMA.Sol_oeis_a182134_R1_H1
open OMA.S_oeis_a182134

lemma bern (q j : ℕ) : q ^ j * (q + 2 * j) ≤ (q + 2) ^ j * q := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc q ^ (j + 1) * (q + 2 * (j + 1)) = q ^ j * (q * (q + 2 * j + 2)) := by ring
      _ ≤ q ^ j * ((q + 2 * j) * (q + 2)) := by
          apply Nat.mul_le_mul_left
          nlinarith
      _ = (q ^ j * (q + 2 * j)) * (q + 2) := by ring
      _ ≤ ((q + 2) ^ j * q) * (q + 2) := Nat.mul_le_mul_right _ ih
      _ = (q + 2) ^ (j + 1) * q := by ring

lemma two_pow_half (q : ℕ) (hq : 0 < q) : 2 * q ^ ((q + 1) / 2) ≤ (q + 2) ^ ((q + 1) / 2) := by
  have h := bern q ((q + 1) / 2)
  have h2 : 2 * q ≤ q + 2 * ((q + 1) / 2) := by omega
  have key : (2 * q ^ ((q + 1) / 2)) * q ≤ (q + 2) ^ ((q + 1) / 2) * q := by
    calc (2 * q ^ ((q + 1) / 2)) * q = q ^ ((q + 1) / 2) * (2 * q) := by ring
      _ ≤ q ^ ((q + 1) / 2) * (q + 2 * ((q + 1) / 2)) := Nat.mul_le_mul_left _ h2
      _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_right key hq

lemma core (q r N m : ℕ) (hq : 3 ≤ q) (hr : q + 2 ≤ r) (hqm : q ≤ m)
    (hB : m ≤ 2 ^ (N / ((m + 1) / 2))) : q ^ (N + 1) ≤ r ^ N := by
  have hj0 : 0 < (q + 1) / 2 := by omega
  have hjm : (q + 1) / 2 ≤ (m + 1) / 2 := by omega
  have hK : N / ((m + 1) / 2) ≤ N / ((q + 1) / 2) := Nat.div_le_div_left hjm hj0
  have hqK : q ≤ 2 ^ (N / ((q + 1) / 2)) :=
    hqm.trans (hB.trans (Nat.pow_le_pow_right (by norm_num) hK))
  have hjK : (q + 1) / 2 * (N / ((q + 1) / 2)) ≤ N := Nat.mul_div_le N _
  have hbase := two_pow_half q (by omega)
  have hpow : 2 ^ (N / ((q + 1) / 2)) * q ^ ((q + 1) / 2 * (N / ((q + 1) / 2))) ≤
      (q + 2) ^ ((q + 1) / 2 * (N / ((q + 1) / 2))) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hbase _
  have hrest : q ^ (N - (q + 1) / 2 * (N / ((q + 1) / 2))) ≤
      (q + 2) ^ (N - (q + 1) / 2 * (N / ((q + 1) / 2))) := Nat.pow_le_pow_left (by omega) _
  calc q ^ (N + 1)
      = q * q ^ ((q + 1) / 2 * (N / ((q + 1) / 2))) *
          q ^ (N - (q + 1) / 2 * (N / ((q + 1) / 2))) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hjK, pow_succ']
    _ ≤ 2 ^ (N / ((q + 1) / 2)) * q ^ ((q + 1) / 2 * (N / ((q + 1) / 2))) *
          q ^ (N - (q + 1) / 2 * (N / ((q + 1) / 2))) := by gcongr
    _ ≤ (q + 2) ^ ((q + 1) / 2 * (N / ((q + 1) / 2))) *
          (q + 2) ^ (N - (q + 1) / 2 * (N / ((q + 1) / 2))) := Nat.mul_le_mul hpow hrest
    _ = (q + 2) ^ N := by rw [← pow_add, Nat.add_sub_cancel' hjK]
    _ ≤ r ^ N := Nat.pow_le_pow_left hr N

lemma cheb (n m : ℕ) (_hn : 1 ≤ n) (hm : 1 ≤ m) (hA : (m + 1) * m ^ (n - 1) < 2 ^ m) :
    nthPrime n ≤ m := by
  have hcount : n - 1 < Nat.count Nat.Prime (m + 1) := by
    by_contra hc'
    have hc := not_lt.mp hc'
    have hpi : Nat.primeCounting m ≤ n - 1 := hc
    have hl : Nat.lcmUpto m ≤ m ^ Nat.primeCounting m := by
      rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
      exact Finset.prod_le_pow_card _ _ _ (fun p _ => Nat.pow_log_le_self p (by omega))
    have h2 := Chebyshev.two_pow_le_mul_lcmUpto m
    have h3 : (m + 1) * Nat.lcmUpto m ≤ (m + 1) * m ^ (n - 1) :=
      Nat.mul_le_mul_left _ (hl.trans (Nat.pow_le_pow_right hm hpi))
    omega
  have := Nat.nth_lt_of_lt_count hcount
  unfold nthPrime
  omega

lemma t_bound (t : ℕ) (ht : 7 ≤ t) : 2 * (t + 1) ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t _ ih =>
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [h2]
    nlinarith

lemma large (n : ℕ) (hn : 128 ≤ n) :
    (2 * (n * (Nat.log 2 n + 1)) + 1) * (2 * (n * (Nat.log 2 n + 1))) ^ (n - 1) <
        2 ^ (2 * (n * (Nat.log 2 n + 1))) ∧
      2 * (n * (Nat.log 2 n + 1)) ≤
        2 ^ ((n + 2) * n / ((2 * (n * (Nat.log 2 n + 1)) + 1) / 2)) := by
  set t := Nat.log 2 n with ht
  set m := 2 * (n * (t + 1)) with hmdef
  have hlo : 2 ^ t ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have ht7 : 7 ≤ t := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have htb := t_bound t ht7
  set X := 2 ^ t with hX
  have hhi' : n < 2 * X := by rw [pow_succ] at hhi; omega
  have htX : t + 1 ≤ X := by nlinarith
  have hsq : 2 ^ (2 * t + 2) = 4 * X * X := by
    rw [show 2 * t + 2 = t + t + 2 by ring, pow_add, pow_add]; ring
  have hm1 : m + 1 ≤ 2 ^ (2 * t + 2) := by
    rw [hsq, hmdef]
    nlinarith
  refine ⟨?_, ?_⟩
  · have hlt : m ^ (n - 1) < (m + 1) ^ (n - 1) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
    calc (m + 1) * m ^ (n - 1) < (m + 1) * (m + 1) ^ (n - 1) :=
          Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ = (m + 1) ^ n := by rw [← pow_succ']; congr 1; omega
      _ ≤ (2 ^ (2 * t + 2)) ^ n := Nat.pow_le_pow_left hm1 n
      _ = 2 ^ m := by rw [← pow_mul, hmdef]; congr 1; ring
  · have hh : (m + 1) / 2 = (t + 1) * n := by rw [hmdef]; rw [Nat.mul_comm (t + 1) n]; omega
    rw [hh, Nat.mul_div_mul_right _ _ (by omega : 0 < n)]
    have hdiv : 2 * t + 2 ≤ (n + 2) / (t + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    calc m ≤ m + 1 := Nat.le_succ m
      _ ≤ 2 ^ (2 * t + 2) := hm1
      _ ≤ 2 ^ ((n + 2) / (t + 1)) := Nat.pow_le_pow_right (by norm_num) hdiv

def tab : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,286,296,306,316,326,336,346,356,367,377,387,398,408,418,429,439,450,460,471,482,492,503,514,524,535,546,557,568,579,589,600,611,622,633,644,655,666,678,689,700,711,722,733,745,756,767,778,790,801,812,824,835,847,858,869,881,892,904,915,927,938,950,962,973,985,997,1008,1020,1032,1043,1055,1067,1078,1090,1102,1114,1126,1137,1149,1161,1173,1185,1197,1209,1221,1233,1244,1256,1268,1280,1292,1304,1316]

def T (n : ℕ) : ℕ := tab.getD n 0

set_option maxRecDepth 100000 in
lemma finite_check : ∀ n < 128, 16 ≤ n →
    ((T n + 1) * T n ^ (n - 1) < 2 ^ T n ∨ n ≤ Nat.count Nat.Prime (T n + 1)) ∧
      53 ≤ T n ∧ T n ≤ 2 ^ ((n + 2) * n / ((T n + 1) / 2)) := by
  decide +kernel

theorem upper_mono : OMA.R_oeis_a182134_R1.H1 := by
  intro n hn
  have hpq : (nthPrime n).Prime := Nat.prime_nth_prime _
  have hpr : (nthPrime (n + 1)).Prime := Nat.prime_nth_prime _
  have hq3 : 3 ≤ nthPrime n := by
    have h0 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n - 1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at h0
    unfold nthPrime
    omega
  have hr : nthPrime n + 2 ≤ nthPrime (n + 1) := by
    have hlt := OMA.R_oeis_a182134_R1.nthPrime_gap (n := n) (by omega)
    have hodd := hpq.odd_of_ne_two (by omega)
    by_contra hc
    have heq : nthPrime (n + 1) = nthPrime n + 1 := by omega
    have hev : Even (nthPrime (n + 1)) := by rw [heq]; exact hodd.add_one
    have := hpr.even_iff.mp hev
    omega
  obtain ⟨m, hqm, hB⟩ : ∃ m, nthPrime n ≤ m ∧ m ≤ 2 ^ ((n + 2) * n / ((m + 1) / 2)) := by
    by_cases hbig : 128 ≤ n
    · obtain ⟨hA, hB⟩ := large n hbig
      exact ⟨_, cheb n _ (by omega) (by nlinarith) hA, hB⟩
    · obtain ⟨hAC, h53, hB⟩ := finite_check n (by omega) hn
      refine ⟨T n, ?_, hB⟩
      rcases hAC with hA | hC
      · exact cheb n _ (by omega) (by omega) hA
      · have := Nat.nth_lt_of_lt_count (show n - 1 < Nat.count Nat.Prime (T n + 1) by omega)
        unfold nthPrime
        omega
  have h := core (nthPrime n) (nthPrime (n + 1)) ((n + 2) * n) m hq3 hr hqm hB
  rwa [show (n + 1) * (n + 1) = (n + 2) * n + 1 by ring]

end OMA.Sol_oeis_a182134_R1_H1

theorem OMA.solution : OMA.R_oeis_a182134_R1.H1 :=
  OMA.Sol_oeis_a182134_R1_H1.upper_mono

