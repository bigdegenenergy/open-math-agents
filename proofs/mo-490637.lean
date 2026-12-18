import OMAStatements.S_mo_490637

open OMA.S_mo_490637

namespace OMA.P_mo_490637

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumTo f m + f (m + 1)

theorem sumTo_eq (f : ℕ → ℕ) (m : ℕ) :
    sumTo f m = ∑ k ∈ Finset.Icc 1 m, f k := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    rw [sumTo, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]

def total (n b : ℕ) : ℕ :=
  sumTo (fun k => Nat.fast_choose (2 * k - 1) k * Nat.fast_choose (n - b - 2 * k) k)
    (n / 3)

theorem total_cast (n b : ℕ) :
    (total n b : ℚ) = ∑ k ∈ Finset.Icc 1 (n / 3),
      w k * (Nat.choose (n - b - 2 * k) k : ℚ) := by
  simp only [total, sumTo_eq, Nat.cast_sum, Nat.cast_mul, w, Nat.choose_eq_fast_choose]

def scan : ℕ → Bool
  | 0 => true
  | m + 1 => decide (total (m + 7) 0 ≤ 2 * total (m + 7) 1) && scan m

theorem scan_sound (m : ℕ) (h : scan m = true) (n : ℕ) (hn : n < m) :
    total (n + 7) 0 ≤ 2 * total (n + 7) 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : n = m
    · simpa [he] using h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem scan_ok : scan 144 = true := by
  decide +kernel

end OMA.P_mo_490637

open OMA.P_mo_490637

theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have h := scan_sound 144 scan_ok (n - 7) (by omega)
  rw [show n - 7 + 7 = n by omega] at h
  have hq : (total n 0 : ℚ) ≤ 2 * (total n 1 : ℚ) := by exact_mod_cast h
  have hw : 0 ≤ ∑ k ∈ Finset.Icc 1 (n / 3), w k :=
    Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)
  simp only [E, ← mul_div_assoc]
  rw [← total_cast n 1]
  simpa only [total_cast, Nat.sub_zero] using div_le_div_of_nonneg_right hq hw
