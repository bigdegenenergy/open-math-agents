import OMAReductions.R_OeisA212496_conjecture_5_R2

-- Credit: @bigdegenenergy.

namespace OMA.A212496Finite

open scoped ArithmeticFunction.Omega

private def scale : ℤ := 1000000

/-- Round down each summand of `-scale * b n`. -/
private def term (k : ℕ) : ℤ :=
  (if (k + k.primeFactorsList.length) % 2 = 0 then -scale else scale) / (k : ℤ)

private def acc : ℕ → ℤ
  | 0 => 0
  | k + 1 => acc k + term (k + 1)

private def good (k : ℕ) (v : ℤ) : Prop :=
  0 < v ∧ scale ^ 2 < (k : ℤ) * v ^ 2

private def scan : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | t + 1, k, v =>
      let w := v + term (k + 1)
      decide (0 < w ∧ scale ^ 2 < ((k + 1 : ℕ) : ℤ) * w ^ 2) && scan t (k + 1) w

private theorem scan_sound (t k : ℕ) (h : scan t k (acc k) = true) :
    ∀ n, k < n → n ≤ k + t → good n (acc n) := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n hn hm
    by_cases e : n = k + 1
    · subst n
      exact h.1
    · exact ih (k + 1) h.2 n (by omega) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certificate : scan 999 1 (acc 1) = true := by
  decide +kernel

private theorem term_bound {k : ℕ} (hk : 0 < k) :
    (term k : ℚ) ≤ -(scale : ℚ) *
      ((if (k + Ω k) % 2 = 0 then (1 : ℚ) else -1) / (k : ℚ)) := by
  rw [term, ArithmeticFunction.cardFactors_apply]
  have hq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hz : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  split_ifs <;>
    first
    | have h := Int.ediv_mul_le (-scale) hz
      have h' : (((-scale) / (k : ℤ) : ℤ) : ℚ) * (k : ℚ) ≤ -(scale : ℚ) := by
        exact_mod_cast h
      calc
        _ ≤ -(scale : ℚ) / (k : ℚ) := (le_div_iff₀ hq).2 h'
        _ = _ := by ring
    | have h := Int.ediv_mul_le scale hz
      have h' : ((scale / (k : ℤ) : ℤ) : ℚ) * (k : ℚ) ≤ (scale : ℚ) := by
        exact_mod_cast h
      calc
        _ ≤ (scale : ℚ) / (k : ℚ) := (le_div_iff₀ hq).2 h'
        _ = _ := by ring

private theorem acc_eq_sum (n : ℕ) : acc n = ∑ k ∈ Finset.Icc 1 n, term k := by
  induction n with
  | zero => simp [acc]
  | succ k ih =>
    rw [acc, ih, ← Finset.insert_Icc_right_eq_Icc_add_one (a := 1) (b := k) (by omega),
      Finset.sum_insert (by simp)]
    exact add_comm _ _

private theorem acc_bound (n : ℕ) : (acc n : ℚ) ≤ -(scale : ℚ) * OeisA212496.b n := by
  rw [acc_eq_sum, Int.cast_sum, OeisA212496.b, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk => term_bound (Finset.mem_Icc.mp hk).1

private theorem bounds (n : ℕ) (h : good n (acc n)) :
    OeisA212496.b n < 0 ∧ 1 < (n : ℚ) * OeisA212496.b n ^ 2 := by
  obtain ⟨hpos, hsq⟩ := h
  have hv : (0 : ℚ) < (acc n : ℚ) := by exact_mod_cast hpos
  have hs : (0 : ℚ) < (scale : ℚ) := by norm_num [scale]
  have hle : (acc n : ℚ) ≤ (scale : ℚ) * (-OeisA212496.b n) := by
    simpa only [neg_mul, mul_neg] using acc_bound n
  have hb : 0 < -OeisA212496.b n := pos_of_mul_pos_right (hv.trans_le hle) hs.le
  refine ⟨neg_pos.mp hb, ?_⟩
  have hq : (scale : ℚ) ^ 2 < (n : ℚ) * (acc n : ℚ) ^ 2 := by exact_mod_cast hsq
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hle 2)
    (Nat.cast_nonneg n : (0 : ℚ) ≤ (n : ℚ))
  have ht := hq.trans_le hm
  rw [mul_pow, neg_sq, mul_left_comm] at ht
  exact (lt_mul_iff_one_lt_right (sq_pos_of_pos hs)).mp ht

end OMA.A212496Finite

open OMA.A212496Finite in
theorem OMA.solution : OMA.R_OeisA212496_conjecture_5_R2.H1 := by
  intro n hlo hhi
  exact bounds n (scan_sound 999 1 certificate n (by omega) (by omega))
