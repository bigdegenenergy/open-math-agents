import OMAStatements.S_mo_357473

open OMA.S_mo_357473

namespace OMA.P_mo_357473

instance (r n : ℕ) : Decidable (OddSqfreeProd r n) := by
  unfold OddSqfreeProd
  infer_instance

lemma least_of_checks (r b : ℕ) (hb : OddSqfreeProd r b)
    (hmiss : ∀ i : Fin (b + 1), i.val + Nat.totient i.val ≠ b)
    (hsmall : ∀ i : Fin b, OddSqfreeProd r i.val →
      ∃ j : Fin b, j.val + Nat.totient j.val = i.val) :
    IsLeast {N | OddSqfreeProd r N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} b := by
  constructor
  · refine ⟨hb, fun n he => ?_⟩
    exact hmiss ⟨n, by omega⟩ he
  · intro n hn
    by_contra! hlt
    obtain ⟨j, hj⟩ := hsmall ⟨n, hlt⟩ hn.1
    exact hn.2 j.val hj

end OMA.P_mo_357473

open OMA.P_mo_357473

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_357473.main := by
  exact ⟨least_of_checks 1 7 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    least_of_checks 2 35 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    least_of_checks 3 195 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
