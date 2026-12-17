import OMAReductions.R_mo_342618_R1
import Mathlib.GroupTheory.Schreier

-- Reduction credit: @bigdegenenergy.

open scoped commutatorElement

private theorem commutator_card_bound (G : Type*) [Group G] [Finite G] :
    Nat.card (commutatorSet G) ≤ (Subgroup.center G).index ^ 2 := by
  let Q := G ⧸ Subgroup.center G
  let f : Q × Q → commutatorSet G := fun q =>
    ⟨⁅q.1.out, q.2.out⁆, commutator_mem_commutatorSet _ _⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.mp z.property
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (s := Subgroup.center G) a
    obtain ⟨d, hd⟩ := QuotientGroup.mk_out_eq_mul (s := Subgroup.center G) b
    refine ⟨(QuotientGroup.mk a, QuotientGroup.mk b), Subtype.ext ?_⟩
    change ⁅(QuotientGroup.mk a : Q).out, (QuotientGroup.mk b : Q).out⁆ = (z : G)
    have hcb : ⁅(c : G), b * (d : G)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp c.property _).symm)
    have had : ⁅a, (d : G)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp d.property a)
    rw [hc, hd, commutatorElement_mul_left_eq_conj_mul, hcb, mul_one, mul_inv_cancel,
      one_mul, commutatorElement_mul_right_eq_mul_conj, had, mul_one, mul_assoc,
      mul_inv_cancel, mul_one, hab]
  simpa only [Nat.card_prod, Subgroup.index_eq_card, pow_two, Q] using
    Nat.card_le_card_of_surjective f hf

theorem OMA.solution : OMA.R_mo_342618_R1.H1 := by
  intro G _ _ hG
  have hi : 0 < (Subgroup.center G).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hexp : (Subgroup.center G).index * Nat.card (commutatorSet G) + 1 ≤
      16 * 16 ^ 2 + 1 :=
    Nat.add_le_add_right
      (Nat.mul_le_mul hG ((commutator_card_bound G).trans (pow_le_pow_left' hG 2))) 1
  calc
    Nat.card (commutator G) ≤
        (Subgroup.center G).index ^ ((Subgroup.center G).index * Nat.card (commutatorSet G) + 1) :=
      Nat.le_of_dvd (pow_pos hi _) (Subgroup.card_commutator_dvd_index_center_pow G)
    _ ≤ 16 ^ ((Subgroup.center G).index * Nat.card (commutatorSet G) + 1) :=
      pow_le_pow_left' hG _
    _ ≤ 16 ^ (16 * 16 ^ 2 + 1) := pow_le_pow_right' (by decide) hexp
