import OMAStatements.S_mo_348907

open OMA.S_mo_348907

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_348907.main := by
  constructor
  · intro n hn k hk
    rw [Finset.mem_Icc] at hn
    obtain ⟨hnmin, hnmax⟩ := hn
    rw [Finset.mem_range] at hk
    interval_cases n <;> norm_num at hk <;> interval_cases k <;> decide +kernel
  · intro n hn k hk
    rw [Finset.mem_Icc] at hn
    have heq : n = 2 := le_antisymm hn.2 hn.1
    subst n
    rw [Finset.mem_range] at hk
    norm_num at hk
    interval_cases k <;> decide +kernel
