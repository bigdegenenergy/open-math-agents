import OMAStatements.S_mo_233457

open OMA.S_mo_233457

namespace OMA.P_mo_233457

def step (q n : ℕ) : ℕ := q ^ n * (q ^ (n + 1) - 1)

def denom (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => denom q n * step q n

theorem step_bound {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : n + 1 ≤ step q n := by
  have hq' : 1 < q := by omega
  have hn : n < q ^ n := Nat.lt_pow_self hq'
  have hn' : n + 1 < q ^ (n + 1) := Nat.lt_pow_self hq'
  exact (Nat.succ_le_of_lt hn).trans (by
    unfold step
    simpa using Nat.mul_le_mul_left (q ^ n) (show 1 ≤ q ^ (n + 1) - 1 by omega))

theorem denom_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < denom q n := by
  induction n with
  | zero => simp [denom]
  | succ n ih =>
    exact Nat.mul_pos ih (lt_of_lt_of_le (Nat.zero_lt_succ n) (step_bound hq n))

theorem denom_dvd (q : ℕ) {i n : ℕ} (h : i ≤ n) : denom q i ∣ denom q n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n _ ih => exact ih.trans (dvd_mul_right _ _)

theorem cast_denom {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (denom q n : ℝ) = ∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k) := by
  induction n with
  | zero => simp [denom]
  | succ n ih =>
    have h : 1 ≤ q ^ (n + 1) := by
      have := Nat.lt_pow_self (n := n + 1) (show 1 < q by omega)
      omega
    rw [denom, step, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_one,
      Nat.cast_pow, Nat.cast_pow, Finset.prod_range_succ']
    have he (k : ℕ) : (q : ℝ) ^ (n + 1) - (q : ℝ) ^ (k + 1) =
        ((q : ℝ) ^ n - (q : ℝ) ^ k) * (q : ℝ) := by
      rw [pow_succ, pow_succ, sub_mul]
    simp_rw [he]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← ih, pow_zero, mul_assoc]

noncomputable def term (q n : ℕ) : ℝ := 1 / (denom q n : ℝ)

theorem term_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < term q n :=
  one_div_pos.mpr (by exact_mod_cast denom_pos hq n)

theorem term_step (q n : ℕ) : term q (n + 1) = term q n / (step q n : ℝ) := by
  simp only [term, denom, Nat.cast_mul, div_div]

theorem tail_bound {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    term q (k + m) ≤ term q m * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : (2 : ℝ) ≤ (step q (k + m) : ℝ) := by
      exact_mod_cast (show 2 ≤ step q (k + m) from (by omega : 2 ≤ k + m + 1).trans
        (step_bound hq (k + m)))
    have hr : term q (k + m) / (step q (k + m) : ℝ) ≤ term q (k + m) / 2 :=
      div_le_div_of_nonneg_left (term_pos hq _).le (by norm_num) hb
    rw [show k + 1 + m = k + m + 1 by omega, term_step, pow_succ, ← mul_assoc]
    exact hr.trans (by rw [← div_eq_mul_one_div]; gcongr)

end OMA.P_mo_233457

open OMA.P_mo_233457

theorem OMA.solution : type_of% @OMA.S_mo_233457.main := by
  intro q hq
  simp_rw [← cast_denom hq]
  change Irrational (∑' n : ℕ, term q n)
  rintro ⟨p, hp⟩
  let b := p.den
  let N := 2 * b + 1
  have hb : (0 : ℝ) < b := by exact_mod_cast p.den_pos
  have hD : (0 : ℝ) < denom q N := by exact_mod_cast denom_pos hq N
  have geo := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have summ (m : ℕ) (hm : 1 ≤ m) : Summable (fun k => term q (k + m)) :=
    (geo.mul_left (term q m)).of_nonneg_of_le (fun k => (term_pos hq _).le) (tail_bound hq m hm)
  have all : Summable (term q) := (summable_nat_add_iff 1).mp (summ 1 le_rfl)
  let K := N + 1
  let T := ∑' k : ℕ, term q (k + K)
  have hK : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le N)
  have tpos : 0 < T :=
    (summ K hK).tsum_pos (fun k => (term_pos hq _).le) 0 (term_pos hq _)
  have tle : T ≤ term q K * 2 := by
    calc
      _ ≤ ∑' k : ℕ, term q K * (1 / 2 : ℝ) ^ k :=
        (summ K hK).tsum_le_tsum (tail_bound hq K hK) (geo.mul_left _)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hstep : (2 : ℝ) * b < step q N := by
    exact_mod_cast (show 2 * b < step q N from
      (show 2 * b < N + 1 by dsimp [N]; omega).trans_le (step_bound hq N))
  let M : ℝ := (b : ℝ) * (denom q N : ℝ)
  have hM : 0 < M := mul_pos hb hD
  have tsmall : M * T < 1 := by
    calc
      _ ≤ M * (term q K * 2) := mul_le_mul_of_nonneg_left tle hM.le
      _ = 2 * (b : ℝ) / (step q N : ℝ) := by
        change M * (term q (N + 1) * 2) = _
        rw [term_step]
        unfold M term
        field_simp [hD.ne']
      _ < 1 := (div_lt_one (by linarith)).mpr hstep
  let C := ∑ i ∈ Finset.range K, denom q N / denom q i
  have hC : (denom q N : ℝ) * (∑ i ∈ Finset.range K, term q i) = (C : ℝ) := by
    rw [Finset.mul_sum]
    unfold C
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hd : (0 : ℝ) < denom q i := by exact_mod_cast denom_pos hq i
    have he : ((denom q N / denom q i : ℕ) : ℝ) * (denom q i : ℝ) = denom q N := by
      exact_mod_cast Nat.div_mul_cancel (denom_dvd q (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    rw [term, mul_one_div]
    exact (div_eq_iff hd.ne').mpr he.symm
  have hp' : (p.num : ℝ) / b = ∑' n : ℕ, term q n := by
    simpa only [Rat.cast_def] using hp
  have heq : (p.num : ℝ) / b = (∑ i ∈ Finset.range K, term q i) + T :=
    hp'.trans (all.sum_add_tsum_nat_add K).symm
  have scaled : (p.num : ℝ) * (denom q N : ℝ) = b * (C : ℝ) + M * T := by
    have he := congrArg (fun x : ℝ => M * x) heq
    rw [mul_add] at he
    have hleft : M * ((p.num : ℝ) / b) = (p.num : ℝ) * (denom q N : ℝ) := by
      unfold M
      field_simp [hb.ne']
    rwa [hleft, show M = (b : ℝ) * (denom q N : ℝ) from rfl, mul_assoc, hC] at he
  let z : ℤ := p.num * (denom q N : ℤ) - (b : ℤ) * (C : ℤ)
  have hz : (z : ℝ) = M * T := by
    dsimp only [z]
    push_cast
    linarith only [scaled]
  have hzpos : 0 < z := by exact_mod_cast (hz.symm ▸ mul_pos hM tpos)
  have hzsmall : z < 1 := by exact_mod_cast (hz.symm ▸ tsmall)
  omega
