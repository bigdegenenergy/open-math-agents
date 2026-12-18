import OMAStatements.S_mo_70307

open OMA.S_mo_70307

namespace OMA.P_mo_70307

lemma coprime_of_congr {x y n : ℕ} (h : x ≡ y [MOD n]) (hy : Nat.Coprime y n) :
    Nat.Coprime x n := by
  change Nat.gcd x n = 1
  rw [h.gcd_eq]
  exact hy

lemma jac_nonempty (n : ℕ) (hn : 0 < n) :
    {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧
      Nat.Coprime (a + i) n}.Nonempty := by
  refine ⟨n + 1, by omega, ?_⟩
  intro a
  have hm := Nat.mod_lt a hn
  have hd := Nat.mod_add_div a n
  refine ⟨n - a % n + 1, by omega, by omega, ?_⟩
  have heq : a + (n - a % n + 1) = 1 + n * (a / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left n

lemma jac_six_upper (a : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 6 ∧ Nat.Coprime (a + i) 42 := by
  have table : ∀ r : Fin 42, ∃ j : Fin 6, Nat.Coprime (r.val + (j.val + 1)) 42 := by
    decide +kernel
  obtain ⟨j, hj⟩ := table ⟨a % 42, Nat.mod_lt _ (by decide)⟩
  have hjlt := j.isLt
  have hr : a ≡ a % 42 [MOD 42] := by simp [Nat.ModEq]
  exact ⟨j.val + 1, by omega, by omega, coprime_of_congr (hr.add rfl) hj⟩

lemma jacSq_four_upper (s : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ Nat.Coprime (s ^ 2 + i) 42 := by
  have table : ∀ r : Fin 42, ∃ j : Fin 4, Nat.Coprime (r.val ^ 2 + (j.val + 1)) 42 := by
    decide +kernel
  obtain ⟨j, hj⟩ := table ⟨s % 42, Nat.mod_lt _ (by decide)⟩
  have hjlt := j.isLt
  have hr : s ≡ s % 42 [MOD 42] := by simp [Nat.ModEq]
  exact ⟨j.val + 1, by omega, by omega, coprime_of_congr ((hr.pow 2).add rfl) hj⟩

end OMA.P_mo_70307

open OMA.P_mo_70307

theorem OMA.solution : type_of% @OMA.S_mo_70307.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have h := csInf_mem (jac_nonempty n hn)
    exact csInf_le' ⟨h.1, fun s => h.2 (s ^ 2)⟩
  · unfold jac
    apply IsLeast.csInf_eq
    refine ⟨⟨by decide, jac_six_upper⟩, ?_⟩
    intro m hm
    obtain ⟨i, hi, him, hc⟩ := hm.2 5
    by_contra! h
    have hi' : i ≤ 5 := by omega
    have hnc : ¬ Nat.Coprime (5 + i) 42 := by
      interval_cases i <;> decide
    exact hnc hc
  · unfold jacSq
    apply IsLeast.csInf_eq
    refine ⟨⟨by decide, jacSq_four_upper⟩, ?_⟩
    intro m hm
    obtain ⟨i, hi, him, hc⟩ := hm.2 1
    by_contra! h
    have hi' : i ≤ 3 := by omega
    have hnc : ¬ Nat.Coprime (1 ^ 2 + i) 42 := by
      interval_cases i <;> decide
    exact hnc hc
