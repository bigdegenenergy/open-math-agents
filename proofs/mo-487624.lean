import OMAStatements.S_mo_487624

open OMA.S_mo_487624

namespace OMA.P_mo_487624

def mono (p q : Nat) : Poly2 := fun i j => if i = p ∧ j = q then 1 else 0

def E7w : Poly2 := fun i j => if (i = 1 ∧ j = 2) ∨ (i = 6 ∧ j = 0) then 1 else 0

theorem part1 (f : Poly2) : IsSingularAtOrigin f ↔ VanishesOrder f 2 := by
  constructor
  · rintro ⟨h0, h1, h2⟩ i j hij
    simp only [dx, dy] at h1 h2
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    all_goals first
      | exact h0
      | (simpa using h1)
      | (simpa using h2)
      | omega
  · intro h
    refine ⟨h 0 0 (by omega), ?_, ?_⟩
    · simp only [dx]; rw [h 1 0 (by omega)]; simp
    · simp only [dy]; rw [h 0 1 (by omega)]; simp

theorem mult (k : Nat) (hk : 1 ≤ k) : HasMultiplicity (polyAk k) 2 := by
  refine ⟨?_, 0, 2, rfl, ?_⟩
  · intro i j h
    unfold polyAk
    rw [if_neg (by omega), if_neg (by omega)]
  · simp [polyAk]

theorem blow (k : Nat) (hk : 3 ≤ k) : blowupChartX (polyAk k) 2 = polyAk (k - 2) := by
  funext a b
  unfold blowupChartX polyAk
  repeat' split
  all_goals omega

theorem resolve : ∀ m k : Nat, 1 ≤ k → (k + 1) / 2 = m + 1 →
    ¬ IsSingularAtOrigin (iterBlowupX2 (m + 1) (polyAk k)) := by
  intro m
  induction m with
  | zero =>
    intro k hk hm
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> (unfold IsSingularAtOrigin dx dy; decide)
  | succ m ih =>
    intro k hk hm
    have h3 : 3 ≤ k := by omega
    show ¬ IsSingularAtOrigin (iterBlowupX2 (m + 1) (blowupChartX (polyAk k) 2))
    rw [blow k h3]
    exact ih (k - 2) (by omega) (by omega)

theorem monoMult (p q m : Nat) (h : p + q = m) : HasMultiplicity (mono p q) m := by
  refine ⟨?_, p, q, h, ?_⟩
  · intro i j hij
    unfold mono
    rw [if_neg (by omega)]
  · simp [mono]

end OMA.P_mo_487624

open OMA.P_mo_487624 in
theorem OMA.solution : type_of% @OMA.S_mo_487624.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro k hk
    refine ⟨mult k hk, blow k, ?_⟩
    have := resolve ((k + 1) / 2 - 1) k hk (by omega)
    have e : (k + 1) / 2 - 1 + 1 = (k + 1) / 2 := by omega
    rw [e] at this
    exact this
  · refine ⟨mono 3 0, mono 3 0, E7w, mono 1 2, mono 4 0, mono 0 3, ?_⟩
    refine ⟨monoMult 3 0 3 rfl, by unfold IsSingularAtOrigin dx dy; decide, monoMult 3 0 3 rfl,
      by unfold IsSingularAtOrigin dx dy; decide, ?_, ?_, by unfold IsSingularAtOrigin dx dy; decide,
      monoMult 1 2 3 rfl, ?_, by unfold IsSingularAtOrigin dx dy; decide, monoMult 4 0 4 rfl, monoMult 0 3 3 rfl, ?_⟩
    · refine ⟨?_, 1, 2, rfl, by decide⟩
      intro i j hij
      unfold E7w
      rw [if_neg (by omega)]
    · refine ⟨?_, 0, 2, rfl, by decide⟩
      intro i j hij
      unfold E7w blowupChartX
      split
      · dsimp only; rw [if_neg (by omega)]
      · rfl
    · refine ⟨?_, 0, 2, rfl, by decide⟩
      intro i j hij
      unfold mono blowupChartX
      split
      · dsimp only; rw [if_neg (by omega)]
      · rfl
    · refine ⟨?_, 0, 3, rfl, by decide⟩
      intro i j hij
      unfold mono blowupChartX
      split
      · dsimp only; rw [if_neg (by omega)]
      · rfl
