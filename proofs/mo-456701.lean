import OMAStatements.S_mo_456701

open OMA.S_mo_456701

namespace OMA.P_mo_456701

def rangeSum (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i total => total + f i)

theorem rangeSum_eq (f : ℕ → ℕ) (n : ℕ) :
    rangeSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

def fastBell (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun n k => if n = 0 ∧ k = 0 then 1 else 0)
    (fun _ ih n k =>
      if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else rangeSum (fun i =>
        ((n - 1).descFactorial i / i.factorial) * x (i + 1) *
          ih (n - 1 - i) (k - 1)) n) fuel

theorem fastBell_eq (fuel : ℕ) : fastBell fuel = bellAux fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext n k
    show (if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else rangeSum (fun i =>
        ((n - 1).descFactorial i / i.factorial) * x (i + 1) *
          fastBell fuel (n - 1 - i) (k - 1)) n) =
      (if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else ∑ i ∈ Finset.range n, (n - 1).choose i * x (i + 1) *
        bellAux fuel (n - 1 - i) (k - 1))
    simp only [ih, rangeSum_eq, Nat.choose_eq_descFactorial_div_factorial]

end OMA.P_mo_456701

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_456701.main := by
  intro ℓ hℓ m hm
  have hlo := (Finset.mem_Icc.mp hℓ).1
  have hhi := (Finset.mem_Icc.mp hℓ).2
  have hm' := Finset.mem_range.mp hm
  simp only [B, ← OMA.P_mo_456701.fastBell_eq]
  interval_cases ℓ <;> interval_cases m <;> decide +kernel
