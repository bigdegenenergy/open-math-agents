import OMAStatements.S_mo_136580
import Mathlib.Tactic.Ring

open OMA.S_mo_136580

namespace OMA.P_mo_136580

theorem total_add (a b : ℤ →₀ ℕ) :
    totalChips (a + b) = totalChips a + totalChips b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem total_single (y : ℤ) (k : ℕ) :
    totalChips (Finsupp.single y k) = k :=
  Finsupp.sum_single_index rfl

theorem moment_add (a b : ℤ →₀ ℕ) :
    secondMoment (a + b) = secondMoment a + secondMoment b := by
  unfold secondMoment
  exact Finsupp.sum_add_index' (fun y => by simp)
    (fun y m n => by rw [Nat.cast_add, add_mul])

theorem moment_single (y : ℤ) (k : ℕ) :
    secondMoment (Finsupp.single y k) = (k : ℤ) * y ^ 2 :=
  Finsupp.sum_single_index (by simp)

end OMA.P_mo_136580

open OMA.P_mo_136580

theorem OMA.solution : type_of% @OMA.S_mo_136580.main := by
  intro c x hx
  let d := c - Finsupp.single x 2
  have hd : d + Finsupp.single x 2 = c :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx)
  have ht : totalChips d + 2 = totalChips c := by
    simpa only [total_add, total_single] using congrArg totalChips hd
  have hm : secondMoment d + 2 * x ^ 2 = secondMoment c := by
    simpa only [moment_add, moment_single, Nat.cast_ofNat] using congrArg secondMoment hd
  have changeMoment (s₁ s₂ : ℤ) (h₁ : s₁ = -1 ∨ s₁ = 1) (h₂ : s₂ = -1 ∨ s₂ = 1) :
      secondMoment (fire c x s₁ s₂) =
        secondMoment c + 2 + 2 * (s₁ + s₂) * x := by
    change secondMoment (d + Finsupp.single (x + s₁) 1 + Finsupp.single (x + s₂) 1) = _
    rw [← hm]
    simp only [moment_add, moment_single, Nat.cast_one, one_mul]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> ring
  constructor
  · intro s₁ s₂ h₁ h₂
    refine ⟨?_, changeMoment s₁ s₂ h₁ h₂⟩
    change totalChips (d + Finsupp.single (x + s₁) 1 + Finsupp.single (x + s₂) 1) = _
    simpa only [total_add, total_single, Nat.add_assoc] using ht
  · rw [changeMoment (-1) (-1) (Or.inl rfl) (Or.inl rfl),
      changeMoment (-1) 1 (Or.inl rfl) (Or.inr rfl),
      changeMoment 1 (-1) (Or.inr rfl) (Or.inl rfl),
      changeMoment 1 1 (Or.inr rfl) (Or.inr rfl)]
    ring
