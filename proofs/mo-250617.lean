import OMAStatements.S_mo_250617

open OMA.S_mo_250617

namespace OMA.P_mo_250617

def distribution (k : ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin k))).val.map cyc

set_option maxHeartbeats 0 in
theorem distribution1 : distribution 1 =
    Multiset.replicate 1 1 := by
  first | decide +kernel | decide_cbv

set_option maxHeartbeats 0 in
theorem distribution2 : distribution 2 =
    Multiset.replicate 1 1 + Multiset.replicate 1 2 := by
  first | decide +kernel | decide_cbv

set_option maxHeartbeats 0 in
theorem distribution3 : distribution 3 =
    Multiset.replicate 2 1 + Multiset.replicate 3 2 + Multiset.replicate 1 3 := by
  first | decide +kernel | decide_cbv

set_option maxHeartbeats 0 in
theorem distribution4 : distribution 4 =
    Multiset.replicate 6 1 + Multiset.replicate 11 2 + Multiset.replicate 6 3 + Multiset.replicate 1 4 := by
  first | decide +kernel | decide_cbv

set_option maxHeartbeats 0 in
theorem distribution5 : distribution 5 =
    Multiset.replicate 24 1 + Multiset.replicate 50 2 + Multiset.replicate 35 3 + Multiset.replicate 10 4 + Multiset.replicate 1 5 := by
  first | decide +kernel | decide_cbv

theorem sum_distribution (k n : ℕ) :
    (∑ π : Equiv.Perm (Fin k), n ^ cyc π) =
      ((distribution k).map fun c => n ^ c).sum := by
  unfold distribution
  rw [Multiset.map_map]
  rfl

end OMA.P_mo_250617

open OMA.P_mo_250617

theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k hlo hhi n
  rw [← Nat.ascFactorial_eq_factorial_mul_choose', sum_distribution]
  interval_cases k <;>
    simp only [distribution1, distribution2, distribution3, distribution4, distribution5,
      Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
      Nat.ascFactorial_succ, Nat.ascFactorial_zero, nsmul_eq_mul] <;> ring
