import OMAStatements.S_mo_118156
import Mathlib.Tactic

open OMA.S_mo_118156

namespace OMA.P_mo_118156

private def eisensteinNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

private theorem even_coordinates {a b z : ℤ} (h : eisensteinNorm a b = 2 * z) :
    ∃ x y : ℤ, a = 2 * x ∧ b = 2 * y := by
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  have hb : b = 2 * (b / 2) + b % 2 := by omega
  have he : eisensteinNorm a b =
      2 * (2 * eisensteinNorm (a / 2) (b / 2) +
        (2 * (a % 2) - b % 2) * (a / 2) +
        (2 * (b % 2) - a % 2) * (b / 2)) +
      eisensteinNorm (a % 2) (b % 2) := by
    calc
      eisensteinNorm a b = eisensteinNorm (2 * (a / 2) + a % 2) (2 * (b / 2) + b % 2) :=
        congrArg₂ eisensteinNorm ha hb
      _ = _ := by unfold eisensteinNorm; ring
  rw [h] at he
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hs : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hz : a % 2 = 0 ∧ b % 2 = 0 := by
    rcases hr with hr | hr <;> rcases hs with hs | hs <;>
      norm_num [eisensteinNorm, hr, hs] at he ⊢ <;> omega
  exact ⟨a / 2, b / 2, by omega, by omega⟩

private theorem norm_double (a b : ℤ) : eisensteinNorm (2 * a) (2 * b) =
    4 * eisensteinNorm a b := by
  unfold eisensteinNorm
  ring

private theorem descent (n : ℕ) : ∀ a b c d : ℤ,
    a.natAbs + b.natAbs + c.natAbs + d.natAbs = n →
    eisensteinNorm a b = 2 * eisensteinNorm c d →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c d hn h
    by_cases hn0 : n = 0
    · have ha : a.natAbs = 0 := by omega
      have hb : b.natAbs = 0 := by omega
      have hc : c.natAbs = 0 := by omega
      have hd : d.natAbs = 0 := by omega
      simpa only [Int.natAbs_eq_zero] using And.intro ha (And.intro hb (And.intro hc hd))
    obtain ⟨x, y, ha, hb⟩ := even_coordinates h
    rw [ha, hb, norm_double] at h
    have hc' : eisensteinNorm c d = 2 * eisensteinNorm x y := by omega
    obtain ⟨u, v, hc, hd⟩ := even_coordinates hc'
    rw [hc, hd, norm_double] at hc'
    have hsmall : eisensteinNorm x y = 2 * eisensteinNorm u v := by omega
    have hn' : 2 * x.natAbs + 2 * y.natAbs + 2 * u.natAbs + 2 * v.natAbs = n := by
      simpa [ha, hb, hc, hd, Int.natAbs_mul] using hn
    have hlt : x.natAbs + y.natAbs + u.natAbs + v.natAbs < n := by omega
    obtain ⟨hx, hy, hu, hv⟩ := ih _ hlt x y u v rfl hsmall
    simp [ha, hb, hc, hd, hx, hy, hu, hv]

end OMA.P_mo_118156

theorem OMA.solution : type_of% @OMA.S_mo_118156.main := by
  intro a b c d h
  exact OMA.P_mo_118156.descent _ a b c d rfl h
