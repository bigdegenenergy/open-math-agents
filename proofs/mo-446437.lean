import OMAStatements.S_mo_446437

open OMA.S_mo_446437
open Polynomial

namespace OMA.P_mo_446437

lemma perm_small (α : Type*) [Fintype α] [DecidableEq α]
    (h : Nat.card α ≤ 3) : Group.IsSolvable (Equiv.Perm α) := by
  have hcomm := alternatingGroup.isMulCommutative_of_card_le_three h
  letI : Group.IsSolvable (alternatingGroup α) :=
    Group.isSolvable_of_comm (isMulCommutative_iff.mp hcomm)
  apply Group.isSolvable_of_ker_le_range (alternatingGroup α).subtype
    (Equiv.Perm.sign : Equiv.Perm α →* ℤˣ)
  intro x hx
  exact ⟨⟨x, hx⟩, rfl⟩

lemma gal_small (p : ℚ[X]) (h : p.natDegree ≤ 3) : Group.IsSolvable p.Gal := by
  classical
  letI : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) :=
    ⟨SplittingField.splits p⟩
  have hc : Nat.card (p.rootSet p.SplittingField) ≤ 3 := by
    rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard]
    exact (p.ncard_rootSet_le p.SplittingField).trans h
  letI := perm_small (p.rootSet p.SplittingField) hc
  exact Group.isSolvable_of_isSolvable_injective (Gal.galActionHom_injective p p.SplittingField)

end OMA.P_mo_446437

open OMA.P_mo_446437

theorem OMA.solution : type_of% @OMA.S_mo_446437.main := by
  have h1 : (((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728)) : ℚ[X]) =
      (X ^ 2 + 1881 * X + 9280874) * (X ^ 3 - 1886 * X ^ 2 - 5733268 * X + 28288005272) := by
    ring
  have h2 : (X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]) =
      (X ^ 2 - 82 * X + 14641) * (X ^ 3 + 62 * X ^ 2 - 9407 * X - 1679616) := by
    ring
  have h3 : (X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]) =
      (X ^ 2 + 15 * X + 900) * (X ^ 3 - 25 * X ^ 2 - 500 * X + 30000) := by
    ring
  rw [h1, h2, h3]
  refine ⟨gal_mul_isSolvable (gal_small _ ?_) (gal_small _ ?_),
    gal_mul_isSolvable (gal_small _ ?_) (gal_small _ ?_),
    gal_mul_isSolvable (gal_small _ ?_) (gal_small _ ?_)⟩ <;> compute_degree <;> norm_num
