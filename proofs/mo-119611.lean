import OMAStatements.S_mo_119611

open OMA.S_mo_119611
open scoped ArithmeticFunction.sigma

namespace OMA.P_mo_119611

def divisorTerm (n d : ℕ) : ℕ :=
  if 0 < d ∧ n % d = 0 then d else 0

def sumTerms (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTerms n k + divisorTerm n k

theorem sumTerms_eq (n k : ℕ) :
    sumTerms n k = ∑ d ∈ Finset.range k, divisorTerm n d := by
  induction k with
  | zero => simp [sumTerms]
  | succ k ih => rw [sumTerms, Finset.sum_range_succ, ih]

def divisorSum (n : ℕ) : ℕ :=
  if n = 0 then 0 else sumTerms n (n + 1)

theorem divisorSum_eq (n : ℕ) : divisorSum n = σ 1 n := by
  by_cases hn : n = 0
  · simp [hn, divisorSum]
  have hdiv : n.divisors =
      (Finset.range (n + 1)).filter (fun d => 0 < d ∧ n % d = 0) := by
    ext d
    simp only [Nat.divisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range,
      Nat.dvd_iff_mod_eq_zero]
    omega
  rw [divisorSum, if_neg hn, sumTerms_eq, ArithmeticFunction.sigma_apply, hdiv,
    Finset.sum_filter]
  simp only [divisorTerm, pow_one]

def check (n : ℕ) : Bool :=
  decide (0 < n →
    (divisorSum (divisorSum n - n) = n ↔ (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked : (List.range 301).all check = true := by
  decide +kernel

end OMA.P_mo_119611

open OMA.P_mo_119611

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hpos hn
  have hc := List.all_eq_true.mp checked n (List.mem_range.mpr (by omega))
  rw [check] at hc
  simpa only [divisorSum_eq] using (of_decide_eq_true hc) hpos
