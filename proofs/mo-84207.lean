import OMAStatements.S_mo_84207

open OMA.S_mo_84207

namespace OMA.P_mo_84207

private theorem upperMultiple (n d : ℕ) :
    ∀ a : ℕ, 1 ≤ a → a ≤ n → n - a = d →
      ∃ k : ℕ, n / 2 + 1 ≤ a * 2 ^ k ∧ a * 2 ^ k ≤ n := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha han hd
    by_cases ht : n / 2 + 1 ≤ a
    · exact ⟨0, by simpa using ht, by simpa using han⟩
    · have hb : a * 2 ≤ n := by omega
      obtain ⟨k, hlo, hhi⟩ := ih (n - a * 2) (by omega) (a * 2) (by omega) hb rfl
      refine ⟨k + 1, ?_, ?_⟩
      · simpa only [pow_succ', ← mul_assoc] using hlo
      · simpa only [pow_succ', ← mul_assoc] using hhi

private theorem dvdOfEqual (a b i j : ℕ) (hij : i ≤ j)
    (h : a * 2 ^ j = b * 2 ^ i) : a ∣ b := by
  refine ⟨2 ^ (j - i), ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0))
  rw [mul_assoc, pow_sub_mul_pow 2 hij, h]

end OMA.P_mo_84207

open OMA.P_mo_84207

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  classical
  intro n S hS hcard
  have hex (a : ℕ) : ∃ k : ℕ, a ∈ S →
      n / 2 + 1 ≤ a * 2 ^ k ∧ a * 2 ^ k ≤ n := by
    by_cases ha : a ∈ S
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hS ha)
      obtain ⟨k, hk⟩ := upperMultiple n (n - a) a hlo hhi rfl
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose k hk using hex
  by_contra h
  apply (not_le_of_gt hcard)
  calc
    S.card ≤ (Finset.Icc (n / 2 + 1) n).card := by
      apply Finset.card_le_card_of_injOn (fun a => a * 2 ^ k a)
      · intro a ha
        exact Finset.mem_Icc.mpr (hk a ha)
      · intro a ha b hb hab
        by_contra hne
        rcases le_total (k a) (k b) with hle | hle
        · exact h ⟨b, hb, a, ha, Ne.symm hne, dvdOfEqual b a (k a) (k b) hle hab.symm⟩
        · exact h ⟨a, ha, b, hb, hne, dvdOfEqual a b (k b) (k a) hle hab⟩
    _ = (n + 1) / 2 := by rw [Nat.card_Icc]; omega
