import OMAStatements.S_mo_181272
import Mathlib.Tactic

open OMA.S_mo_181272

theorem OMA.solution : type_of% @OMA.S_mo_181272.main := by
  let g (q : (ℂ × ℂ) × (ℂ × ℂ)) : (ℂ × ℂ) × (ℂ × ℂ) :=
    (((q.1.1 - Complex.I * q.1.2) / 2, (-q.2.1 - Complex.I * q.2.2) / 2),
      ((q.2.1 - Complex.I * q.2.2) / 2, (q.1.1 + Complex.I * q.1.2) / 2))
  have hl (p : (ℂ × ℂ) × (ℂ × ℂ)) : g (clemens p) = p := by
    rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [g, clemens, ← mul_assoc, Complex.I_mul_I, neg_one_mul] <;> ring
  have hr (q : (ℂ × ℂ) × (ℂ × ℂ)) : clemens (g q) = q := by
    rcases q with ⟨⟨w,x⟩,⟨y,z⟩⟩
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [g, clemens]
    · ring
    · linear_combination -x * Complex.I_sq
    · ring
    · linear_combination -z * Complex.I_sq
  have hquad (p : (ℂ × ℂ) × (ℂ × ℂ)) :
      (clemens p).1.1 ^ 2 + (clemens p).1.2 ^ 2 +
        (clemens p).2.1 ^ 2 + (clemens p).2.2 ^ 2 =
        4 * (p.1.1 * p.2.2 - p.2.1 * p.1.2) := by
    simp only [clemens, mul_pow, Complex.I_sq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    change p.1.1 * p.2.2 - p.2.1 * p.1.2 = 0 at hp
    change (clemens p).1.1 ^ 2 + (clemens p).1.2 ^ 2 +
      (clemens p).2.1 ^ 2 + (clemens p).2.2 ^ 2 = 0
    rw [hquad, hp, mul_zero]
  · intro p _ r _ he
    rw [← hl p, ← hl r, he]
  · intro q hq
    refine ⟨g q, ?_, hr q⟩
    change q.1.1 ^ 2 + q.1.2 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 0 at hq
    change (g q).1.1 * (g q).2.2 - (g q).2.1 * (g q).1.2 = 0
    have h := hquad (g q)
    rw [hr, hq] at h
    linear_combination -1 / 4 * h
