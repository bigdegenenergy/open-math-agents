import OMAReductions.R_Green14_W_3_15_R3

-- Credit: @bigdegenenergy
open Set

open OMA.R_Green14_W_3_15_R3 (progression)

theorem OMA.solution : OMA.R_Green14_W_3_15_R3.H1 := by
  classical
  rintro c ⟨p, hp, hp72, hperiod⟩
  by_cases hz : ∃ x, c x = 0
  · left
    -- Move a point of color zero back into the first period.
    have small (n : ℕ) : ∀ hn : n ∈ Icc (1 : ℕ) 218,
        c ⟨n, hn⟩ = 0 → ∃ a, a.val ≤ p ∧ c a = 0 := by
      induction n using Nat.strong_induction_on
      rename_i n ih
      intro hn hc
      by_cases hnp : n ≤ p
      · exact ⟨⟨n, hn⟩, hnp, hc⟩
      · have hm : n - p ∈ Icc (1 : ℕ) 218 :=
          ⟨by omega, le_trans (Nat.sub_le n p) hn.2⟩
        have he : c ⟨n, hn⟩ = c ⟨n - p, hm⟩ :=
          hperiod ⟨n - p, hm⟩ ⟨n, hn⟩ (by change n = n - p + p; omega)
        exact ih (n - p) (by omega) hm (he.symm.trans hc)
    obtain ⟨x, hx⟩ := hz
    obtain ⟨a, hap, ha⟩ := small x.val x.property hx
    -- Three copies of the first period fit in the interval.
    let f (i : Fin 3) : Icc (1 : ℕ) 218 :=
      ⟨a.val + i.val * p, by
        refine ⟨le_trans a.property.1 (Nat.le_add_right _ _), ?_⟩
        have hi : i.val ≤ 2 := by have := i.isLt; omega
        have hmul := Nat.mul_le_mul_right p hi
        omega⟩
    refine progression hp f (fun _ => rfl) ?_
    have hf0 : c (f 0) = 0 := by
      rw [show f 0 = a from Subtype.ext (by change a.val + 0 * p = a.val; simp)]
      exact ha
    have hf1 : c (f 1) = 0 :=
      (hperiod (f 0) (f 1) (by change a.val + 1 * p = a.val + 0 * p + p; simp)).trans hf0
    have hf2 : c (f 2) = 0 :=
      (hperiod (f 1) (f 2) (by change a.val + 2 * p = a.val + 1 * p + p; omega)).trans hf1
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  · right
    -- With no point of color zero, the first fifteen points have color one.
    let f (i : Fin 15) : Icc (1 : ℕ) 218 :=
      ⟨1 + i.val * 1, by have := i.isLt; exact ⟨by omega, by omega⟩⟩
    refine progression (d := 1) (a := 1) (by decide) f (fun _ => rfl) ?_
    intro i
    have hne : c (f i) ≠ 0 := fun h => hz ⟨f i, h⟩
    omega
