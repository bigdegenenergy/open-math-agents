import OMAStatements.S_mo_415382
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open OMA.S_mo_415382

namespace OMA.P_mo_415382

private theorem spherical {n : Nat} [NeZero n] {Q : (Fin n → Int) → Int}
    (w : Fin n → Int) (positive : ∀ i, 0 < w i) (null : Q w = 0)
    (kernel : ∀ x, Q x ≤ 0 → ∀ i, w 0 * x i = w i * x 0)
    (T : Fin n → Bool) : IsSpherical Q T ↔ IsProperSubset T := by
  constructor
  · intro hs
    by_contra hn
    have support : ∀ i, T i = false → w i = 0 := by
      intro i hi
      exact (hn ⟨i, hi⟩).elim
    have h := hs w support ⟨0, ne_of_gt (positive 0)⟩
    omega
  · rintro ⟨i, hi⟩ x support ⟨j, hj⟩
    by_contra! hq
    have h := kernel x hq i
    rw [support i hi, mul_zero] at h
    have h0 := (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (positive i))
    have h' := kernel x hq j
    rw [h0, mul_zero] at h'
    exact hj ((mul_eq_zero.mp h').resolve_left (ne_of_gt (positive 0)))

private theorem card_lt {n : Nat} {T : Fin n → Bool} :
    IsProperSubset T → subsetCard T < n := by
  rintro ⟨i, hi⟩
  have h : (List.finRange n).countP T < (List.finRange n).length :=
    List.countP_lt_length_iff.mpr ⟨i, by simp, hi⟩
  simpa only [subsetCard, List.length_finRange] using h

private def w6 : Fin 7 → Int := ![3, 2, 1, 2, 1, 2, 1]

private theorem sphere6 (T : Fin 7 → Bool) :
    IsSpherical cartanE6Aff T ↔ IsProperSubset T := by
  apply spherical w6 (by intro i; fin_cases i <;> decide) (by decide +kernel) _ T
  intro x hq i
  have form : 6 * cartanE6Aff x =
      1 * (2 * x 0 - 3 * x 1)^2 + 3 * (1 * x 1 - 2 * x 2)^2 +
      1 * (2 * x 0 - 3 * x 3)^2 + 3 * (1 * x 3 - 2 * x 4)^2 +
      1 * (2 * x 0 - 3 * x 5)^2 + 3 * (1 * x 5 - 2 * x 6)^2 := by
    unfold cartanE6Aff
    ring
  have s0 := sq_nonneg (2 * x 0 - 3 * x 1)
  have s1 := sq_nonneg (1 * x 1 - 2 * x 2)
  have s2 := sq_nonneg (2 * x 0 - 3 * x 3)
  have s3 := sq_nonneg (1 * x 3 - 2 * x 4)
  have s4 := sq_nonneg (2 * x 0 - 3 * x 5)
  have s5 := sq_nonneg (1 * x 5 - 2 * x 6)
  have vanish : ∀ a : Int, 0 ≤ a^2 → a^2 ≤ 0 → a = 0 := by
    intro a _ ha
    by_contra h
    exact (not_lt_of_ge ha) (sq_pos_of_ne_zero h)
  have e0 : 2 * x 0 - 3 * x 1 = 0 :=
    vanish _ s0 (by linarith only [form, hq, s1, s2, s3, s4, s5])
  have e1 : 1 * x 1 - 2 * x 2 = 0 :=
    vanish _ s1 (by linarith only [form, hq, s0, s2, s3, s4, s5])
  have e2 : 2 * x 0 - 3 * x 3 = 0 :=
    vanish _ s2 (by linarith only [form, hq, s0, s1, s3, s4, s5])
  have e3 : 1 * x 3 - 2 * x 4 = 0 :=
    vanish _ s3 (by linarith only [form, hq, s0, s1, s2, s4, s5])
  have e4 : 2 * x 0 - 3 * x 5 = 0 :=
    vanish _ s4 (by linarith only [form, hq, s0, s1, s2, s3, s5])
  have e5 : 1 * x 5 - 2 * x 6 = 0 :=
    vanish _ s5 (by linarith only [form, hq, s0, s1, s2, s3, s4])
  fin_cases i
  · change 3 * x 0 = 3 * x 0
    rfl
  · change 3 * x 1 = 2 * x 0
    linarith only [e0, e1, e2, e3, e4, e5]
  · change 3 * x 2 = 1 * x 0
    linarith only [e0, e1, e2, e3, e4, e5]
  · change 3 * x 3 = 2 * x 0
    linarith only [e0, e1, e2, e3, e4, e5]
  · change 3 * x 4 = 1 * x 0
    linarith only [e0, e1, e2, e3, e4, e5]
  · change 3 * x 5 = 2 * x 0
    linarith only [e0, e1, e2, e3, e4, e5]
  · change 3 * x 6 = 1 * x 0
    linarith only [e0, e1, e2, e3, e4, e5]

private def w7 : Fin 8 → Int := ![4, 3, 2, 1, 3, 2, 1, 2]

private theorem sphere7 (T : Fin 8 → Bool) :
    IsSpherical cartanE7Aff T ↔ IsProperSubset T := by
  apply spherical w7 (by intro i; fin_cases i <;> decide) (by decide +kernel) _ T
  intro x hq i
  have form : 24 * cartanE7Aff x =
      2 * (3 * x 0 - 4 * x 1)^2 + 4 * (2 * x 1 - 3 * x 2)^2 +
      12 * (1 * x 2 - 2 * x 3)^2 + 2 * (3 * x 0 - 4 * x 4)^2 +
      4 * (2 * x 4 - 3 * x 5)^2 + 12 * (1 * x 5 - 2 * x 6)^2 +
      3 * (2 * x 0 - 4 * x 7)^2 := by
    unfold cartanE7Aff
    ring
  have s0 := sq_nonneg (3 * x 0 - 4 * x 1)
  have s1 := sq_nonneg (2 * x 1 - 3 * x 2)
  have s2 := sq_nonneg (1 * x 2 - 2 * x 3)
  have s3 := sq_nonneg (3 * x 0 - 4 * x 4)
  have s4 := sq_nonneg (2 * x 4 - 3 * x 5)
  have s5 := sq_nonneg (1 * x 5 - 2 * x 6)
  have s6 := sq_nonneg (2 * x 0 - 4 * x 7)
  have vanish : ∀ a : Int, 0 ≤ a^2 → a^2 ≤ 0 → a = 0 := by
    intro a _ ha
    by_contra h
    exact (not_lt_of_ge ha) (sq_pos_of_ne_zero h)
  have e0 : 3 * x 0 - 4 * x 1 = 0 :=
    vanish _ s0 (by linarith only [form, hq, s1, s2, s3, s4, s5, s6])
  have e1 : 2 * x 1 - 3 * x 2 = 0 :=
    vanish _ s1 (by linarith only [form, hq, s0, s2, s3, s4, s5, s6])
  have e2 : 1 * x 2 - 2 * x 3 = 0 :=
    vanish _ s2 (by linarith only [form, hq, s0, s1, s3, s4, s5, s6])
  have e3 : 3 * x 0 - 4 * x 4 = 0 :=
    vanish _ s3 (by linarith only [form, hq, s0, s1, s2, s4, s5, s6])
  have e4 : 2 * x 4 - 3 * x 5 = 0 :=
    vanish _ s4 (by linarith only [form, hq, s0, s1, s2, s3, s5, s6])
  have e5 : 1 * x 5 - 2 * x 6 = 0 :=
    vanish _ s5 (by linarith only [form, hq, s0, s1, s2, s3, s4, s6])
  have e6 : 2 * x 0 - 4 * x 7 = 0 :=
    vanish _ s6 (by linarith only [form, hq, s0, s1, s2, s3, s4, s5])
  fin_cases i
  · change 4 * x 0 = 4 * x 0
    rfl
  · change 4 * x 1 = 3 * x 0
    linarith only [e0, e1, e2, e3, e4, e5, e6]
  · change 4 * x 2 = 2 * x 0
    linarith only [e0, e1, e2, e3, e4, e5, e6]
  · change 4 * x 3 = 1 * x 0
    linarith only [e0, e1, e2, e3, e4, e5, e6]
  · change 4 * x 4 = 3 * x 0
    linarith only [e0, e1, e2, e3, e4, e5, e6]
  · change 4 * x 5 = 2 * x 0
    linarith only [e0, e1, e2, e3, e4, e5, e6]
  · change 4 * x 6 = 1 * x 0
    linarith only [e0, e1, e2, e3, e4, e5, e6]
  · change 4 * x 7 = 2 * x 0
    linarith only [e0, e1, e2, e3, e4, e5, e6]

end OMA.P_mo_415382

open OMA.P_mo_415382

theorem OMA.solution : type_of% @OMA.S_mo_415382.main := by
  refine ⟨⟨sphere6, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨sphere7, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
  · intro T h
    exact Nat.le_of_lt_succ (card_lt ((sphere6 T).mp h))
  · let T : Fin 7 → Bool := fun i => decide (i ≠ 0)
    exact ⟨T, (sphere6 T).mpr ⟨0, by decide⟩, by decide +kernel⟩
  · intro T h
    exact Nat.le_of_lt_succ (card_lt ((sphere7 T).mp h))
  · let T : Fin 8 → Bool := fun i => decide (i ≠ 0)
    exact ⟨T, (sphere7 T).mpr ⟨0, by decide⟩, by decide +kernel⟩
