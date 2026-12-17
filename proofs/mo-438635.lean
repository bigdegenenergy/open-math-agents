import OMAStatements.S_mo_438635
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic

open OMA.S_mo_438635

theorem OMA.solution : type_of% @OMA.S_mo_438635.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    have hx : x * x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hy : y * y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    exact ⟨(mul_eq_zero.mp hx).elim id id, (mul_eq_zero.mp hy).elim id id,
      (mul_eq_zero.mp hz).elim id id⟩
  · intro K _ i x y z hi h hn
    constructor
    · by_contra! hxy
      have hz : z * z = 0 := by grind
      have hz0 := (Lean.Grind.Field.of_mul_eq_zero hz).elim id id
      exact hn.elim (fun hx => hx hxy.1) (fun h' => h'.elim (fun hy => hy hxy.2) (fun hz' => hz' hz0))
    · grind
  · intro K _ u v w h hn
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        have hw : w * w = 0 := by simpa [hu, Lean.Grind.Semiring.zero_mul] using h.symm
        have hw0 := (Lean.Grind.Field.of_mul_eq_zero hw).elim id id
        exact hn.elim (fun h' => h' hu) (fun h' => h'.elim (fun hv' => hv' hv) (fun hw' => hw' hw0))
      exact Or.inr ⟨hv, by
        rw [← h, Lean.Grind.CommSemiring.mul_comm v u, Lean.Grind.CommSemiring.mul_comm v w]⟩
    · exact Or.inl ⟨hu, by rw [h]⟩
  · intro G Bk BX BY mul d cx cy pull hadd hbound hexact hpull b
    suffices hz : ∀ g, d b g = 0 by
      obtain ⟨a, ha⟩ := hexact b hz
      exact ⟨cy a, (hpull a).trans ha⟩
    intro g
    obtain ⟨hi, lo, hb⟩ := hbound b
    let P (z : Int) := ∃ k, d b k = z
    have hne : ∃ z, P z := ⟨d b g, g, rfl⟩
    have hhi : ∃ ub, ∀ z, P z → z ≤ ub :=
      ⟨hi, fun z ⟨k, hk⟩ => hk ▸ (hb k).2⟩
    have hlo : ∃ lb, ∀ z, P z → lb ≤ z :=
      ⟨lo, fun z ⟨k, hk⟩ => hk ▸ (hb k).1⟩
    obtain ⟨top, ⟨k, hk⟩, htop⟩ := Int.exists_greatest_of_bdd hhi hne
    obtain ⟨bot, ⟨l, hl⟩, hbot⟩ := Int.exists_least_of_bdd hlo hne
    have h₁ := htop (d b (mul k g)) ⟨mul k g, rfl⟩
    have h₂ := hbot (d b (mul l g)) ⟨mul l g, rfl⟩
    rw [hadd, hk] at h₁
    rw [hadd, hl] at h₂
    omega
