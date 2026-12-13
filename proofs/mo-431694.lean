import OMAStatements.S_mo_431694
import Mathlib

open OMA.S_mo_431694

namespace OMA.P_mo_431694

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

lemma mul_entry (A B : Mat) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + (A i 1 * B 1 j +
      (A i 2 * B 2 j + A i 3 * B 3 j)) := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma entry_two {α : Type*} (a b c d : α) : ![a, b, c, d] (2 : Fin 4) = c := rfl

lemma entry_three {α : Type*} (a b c d : α) : ![a, b, c, d] (3 : Fin 4) = d := rfl

lemma fin4_values (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

lemma skew_bases :
    J₁.transpose = -J₁ ∧ J₂.transpose = -J₂ ∧ J₃.transpose = -J₃ ∧
    Jbar₁.transpose = -Jbar₁ ∧ Jbar₂.transpose = -Jbar₂ ∧ Jbar₃.transpose = -Jbar₃ := by
  repeat' apply And.intro
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃, Matrix.transpose_apply]

set_option maxHeartbeats 2000000 in
lemma basis_products :
    (J₁ * J₁ = -1 ∧ J₂ * J₂ = -1 ∧ J₃ * J₃ = -1 ∧
     J₁ * J₂ = J₃ ∧ J₂ * J₃ = J₁ ∧ J₃ * J₁ = J₂) ∧
    (Jbar₁ * Jbar₁ = -1 ∧ Jbar₂ * Jbar₂ = -1 ∧ Jbar₃ * Jbar₃ = -1 ∧
     Jbar₁ * Jbar₂ = Jbar₃ ∧ Jbar₂ * Jbar₃ = Jbar₁ ∧ Jbar₃ * Jbar₁ = Jbar₂) ∧
    (OMA.S_mo_431694.comm J₁ Jbar₁ = 0 ∧ OMA.S_mo_431694.comm J₁ Jbar₂ = 0 ∧ OMA.S_mo_431694.comm J₁ Jbar₃ = 0 ∧
     OMA.S_mo_431694.comm J₂ Jbar₁ = 0 ∧ OMA.S_mo_431694.comm J₂ Jbar₂ = 0 ∧ OMA.S_mo_431694.comm J₂ Jbar₃ = 0 ∧
     OMA.S_mo_431694.comm J₃ Jbar₁ = 0 ∧ OMA.S_mo_431694.comm J₃ Jbar₂ = 0 ∧ OMA.S_mo_431694.comm J₃ Jbar₃ = 0) := by
  repeat' apply And.intro
  all_goals
    apply Matrix.ext
    intro i j
    rcases fin4_values i with hi | hi | hi | hi <;>
      rcases fin4_values j with hj | hj | hj | hj <;>
      rw [hi, hj] <;>
      simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, mul_entry] <;>
      simp only [J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, entry_two, entry_three] <;>
      norm_num [Matrix.one_apply, Fin.ext_iff]

set_option maxHeartbeats 2000000 in
lemma differential (p a b c : ℝ) :
    let ω := (p / 2) • J₁ - (a / 2) • Jbar₁ - (b / 2) • Jbar₂ - (c / 2) • Jbar₃
    ω.transpose = -ω ∧
    OMA.S_mo_431694.comm ω J₁ = 0 ∧
    OMA.S_mo_431694.comm ω J₂ = p • J₃ ∧
    OMA.S_mo_431694.comm ω J₃ = (-p) • J₂ ∧
    OMA.S_mo_431694.comm ω Jbar₁ = b • Jbar₃ - c • Jbar₂ ∧
    OMA.S_mo_431694.comm ω Jbar₂ = c • Jbar₁ - a • Jbar₃ ∧
    OMA.S_mo_431694.comm ω Jbar₃ = a • Jbar₂ - b • Jbar₁ := by
  dsimp only
  repeat' apply And.intro
  all_goals
    apply Matrix.ext
    intro i j
    rcases fin4_values i with hi | hi | hi | hi <;>
      rcases fin4_values j with hj | hj | hj | hj <;>
      rw [hi, hj] <;>
      (try simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, mul_entry]) <;>
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.sub_apply,
        Matrix.smul_apply, J₁, J₂, J₃, Jbar₁, Jbar₂, Jbar₃, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, entry_two, entry_three, smul_eq_mul] <;>
      ring

lemma centralizer (ω : Mat) (h : ω.transpose = -ω) :
    OMA.S_mo_431694.comm ω J₁ = 0 ↔ ∃ p a b c : ℝ, ω = (p / 2) • J₁ - (a / 2) • Jbar₁ - (b / 2) • Jbar₂ - (c / 2) • Jbar₃ := by
  constructor
  · intro hc
    have skew (i j : Fin 4) : ω j i = -ω i j :=
      congrArg (fun M : Mat => M i j) h
    have h02 := congrArg (fun M : Mat => M 0 2) hc
    have h03 := congrArg (fun M : Mat => M 0 3) hc
    simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, mul_entry, Matrix.zero_apply] at h02 h03
    simp only [J₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      entry_two, entry_three] at h02 h03
    simp at h02 h03
    have h00 := skew 0 0
    have h01 := skew 1 0
    have h20 := skew 0 2
    have h30 := skew 0 3
    have h11 := skew 1 1
    have h21 := skew 1 2
    have h31 := skew 1 3
    have h22 := skew 2 2
    have h23 := skew 3 2
    have h33 := skew 3 3
    refine ⟨ω 1 0 + ω 3 2, ω 1 0 - ω 3 2, 2 * ω 2 0, 2 * ω 3 0, ?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [J₁, Jbar₁, Jbar₂, Jbar₃, smul_eq_mul] <;> linarith
  · rintro ⟨p, a, b, c, rfl⟩
    exact (differential p a b c).2.1

lemma unique_parameters (p a b c p' a' b' c' : ℝ)
    (h : (p' / 2) • J₁ - (a' / 2) • Jbar₁ - (b' / 2) • Jbar₂ - (c' / 2) • Jbar₃ =
      (p / 2) • J₁ - (a / 2) • Jbar₁ - (b / 2) • Jbar₂ - (c / 2) • Jbar₃) :
    p' = p ∧ a' = a ∧ b' = b ∧ c' = c := by
  have h10 := congrArg (fun M : Mat => M 1 0) h
  have h20 := congrArg (fun M : Mat => M 2 0) h
  have h30 := congrArg (fun M : Mat => M 3 0) h
  have h32 := congrArg (fun M : Mat => M 3 2) h
  simp [J₁, Jbar₁, Jbar₂, Jbar₃, smul_eq_mul] at h10 h20 h30 h32
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end OMA.P_mo_431694

open OMA.P_mo_431694

theorem OMA.solution : type_of% @OMA.S_mo_431694.main := by
  refine ⟨skew_bases, basis_products.1, basis_products.2.1, basis_products.2.2,
    centralizer, ?_⟩
  intro p a b c
  rcases differential p a b c with ⟨hs, h1, h2, h3, hb1, hb2, hb3⟩
  exact ⟨hs, h1, h2, h3, hb1, hb2, hb3, unique_parameters p a b c⟩
