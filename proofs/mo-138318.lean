import OMAStatements.S_mo_138318
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_138318

theorem OMA.solution : type_of% @OMA.S_mo_138318.main := by
  intro A _ _ _ _ x y hx hy
  let T : A := x + Complex.I • y
  change x = ((2 : ℂ)⁻¹) • (T + star T) ∧
    y = (-(Complex.I / 2)) • (T - star T) ∧
    StarAlgebra.adjoin ℂ ({x, y} : Set A) = StarAlgebra.adjoin ℂ ({T} : Set A)
  have hstar : star T = x - Complex.I • y := by
    simp only [T, star_add, star_smul, hx, hy, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have hsum : T + star T = (2 : ℂ) • x := by
    rw [hstar, two_smul]
    dsimp [T]
    abel
  have hdiff : T - star T = (2 : ℂ) • (Complex.I • y) := by
    rw [hstar, two_smul]
    dsimp [T]
    abel
  have hinv : (2 : ℂ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  have hcoef : (-(Complex.I / 2)) * (2 * Complex.I) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) * ((2 : ℂ)⁻¹ * 2) := by rw [div_eq_mul_inv]; ring
      _ = 1 := by rw [Complex.I_mul_I, hinv, neg_neg, one_mul]
  have recoverX : x = ((2 : ℂ)⁻¹) • (T + star T) := by
    rw [hsum, smul_smul, hinv, one_smul]
  have recoverY : y = (-(Complex.I / 2)) • (T - star T) := by
    rw [hdiff, smul_smul (2 : ℂ), smul_smul, hcoef, one_smul]
  refine ⟨recoverX, recoverY, le_antisymm (StarAlgebra.adjoin_le ?_) (StarAlgebra.adjoin_le ?_)⟩
  · let S := StarAlgebra.adjoin ℂ ({T} : Set A)
    have hT : T ∈ S := StarAlgebra.self_mem_adjoin_singleton ℂ T
    have hTstar : star T ∈ S := star_mem hT
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact recoverX.symm ▸ S.smul_mem (S.add_mem hT hTstar) _
    · exact recoverY.symm ▸ S.smul_mem (S.sub_mem hT hTstar) _
  · let S := StarAlgebra.adjoin ℂ ({x, y} : Set A)
    have xmem : x ∈ S := StarAlgebra.subset_adjoin ℂ _ (by simp)
    have ymem : y ∈ S := StarAlgebra.subset_adjoin ℂ _ (by simp)
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact S.add_mem xmem (S.smul_mem ymem Complex.I)
