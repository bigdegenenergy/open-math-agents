import OMAStatements.S_mo_313775

open OMA.S_mo_313775
open WeierstrassCurve WeierstrassCurve.Affine

namespace OMA.P_mo_313775

local instance : E.IsElliptic := by
  constructor
  exact isUnit_iff_ne_zero.mpr (by norm_num [E, Δ, b₂, b₄, b₆, b₈])

local instance : EC.IsElliptic := by
  unfold EC WeierstrassCurve.baseChange
  infer_instance

lemma curve_equation (x y : ℂ) : EC.Equation x y ↔ y ^ 2 = x ^ 3 - 2 * x := by
  rw [equation_iff]
  norm_num [EC, E, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg, neg_mul]

lemma negY_eq (x y : ℂ) : EC.negY x y = -y := by
  norm_num [negY, EC, E, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma affine_two_torsion_iff (x y : ℂ) :
    affineTwoTorsion x y ↔ y = 0 ∧ (x = 0 ∨ x ^ 2 = 2) := by
  classical
  unfold affineTwoTorsion
  constructor
  · rintro ⟨hp, htwo⟩
    rw [two_nsmul] at htwo
    have hneg : y = EC.negY x y := by
      by_contra h
      rw [Point.add_self_of_Y_ne h] at htwo
      exact Point.some_ne_zero _ htwo
    rw [negY_eq] at hneg
    have hy : y = 0 := by linear_combination (1 / 2 : ℂ) * hneg
    have he := (curve_equation x y).mp hp.1
    rw [hy] at he
    have hf : x * (x ^ 2 - 2) = 0 := by linear_combination -he
    exact ⟨hy, (mul_eq_zero.mp hf).imp_right sub_eq_zero.mp⟩
  · rintro ⟨rfl, hx⟩
    have hf : x * (x ^ 2 - 2) = 0 := by
      rcases hx with h | h <;> simp [h]
    have he : EC.Equation x 0 := (curve_equation x 0).mpr (by linear_combination -hf)
    refine ⟨equation_iff_nonsingular.mp he, ?_⟩
    rw [two_nsmul]
    apply Point.add_self_of_Y_eq
    rw [negY_eq, neg_zero]

lemma weber_field_eq : weberField = K := by
  apply sup_eq_left.mpr
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z ⟨x, y, h, rfl⟩
  rcases ((affine_two_torsion_iff x y).mp h).2 with hx | hx
  · simp [hx]
  · rw [hx]
    exact K.natCast_mem 2

noncomputable def rootTwo : ℂ := (Real.sqrt 2 : ℝ)

lemma rootTwo_sq : rootTwo ^ 2 = 2 := by
  unfold rootTwo
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma mem_adjoin_over_K {s : Set ℂ} {z : ℂ} (hz : z ∈ s) :
    z ∈ K ⊔ IntermediateField.adjoin ℚ s := by
  have h : IntermediateField.adjoin ℚ s ≤ K ⊔ IntermediateField.adjoin ℚ s := le_sup_right
  exact h (IntermediateField.subset_adjoin ℚ s hz)

lemma torsion_field_eq :
    torsionField = K ⊔ IntermediateField.adjoin ℚ {rootTwo} := by
  apply le_antisymm
  · apply sup_le le_sup_left
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨x, y, h, hz | hz⟩ <;> rw [hz]
    · rcases ((affine_two_torsion_iff x y).mp h).2 with hx | hx
      · simp [hx]
      · have hroot : rootTwo ∈ K ⊔ IntermediateField.adjoin ℚ {rootTwo} :=
          mem_adjoin_over_K (Set.mem_singleton rootTwo)
        rcases eq_or_eq_neg_of_sq_eq_sq x rootTwo (hx.trans rootTwo_sq.symm) with hx | hx
        · rwa [hx]
        · rw [hx]
          exact neg_mem hroot
    · rw [((affine_two_torsion_iff x y).mp h).1]
      exact zero_mem _
  · apply sup_le le_sup_left
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    apply mem_adjoin_over_K
    exact ⟨rootTwo, 0, (affine_two_torsion_iff rootTwo 0).mpr ⟨rfl, Or.inr rootTwo_sq⟩,
      Or.inl rfl⟩

lemma rational_parts_of_mem_K {z : ℂ} (hz : z ∈ K) :
    ∃ a b : ℚ, z.re = a ∧ z.im = b := by
  have ha : z ∈ Algebra.adjoin ℚ ({Complex.I} : Set ℂ) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      Complex.isIntegral_rat_I.isAlgebraic]
    exact hz
  refine Algebra.adjoin_induction
    (p := fun w _ => ∃ a b : ℚ, w.re = (a : ℝ) ∧ w.im = (b : ℝ)) ?_ ?_ ?_ ?_ ha
  · intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact ⟨0, 1, by simp, by simp⟩
  · intro a
    exact ⟨a, 0, by simp, by simp⟩
  · rintro w v _ _ ⟨a, b, hre, him⟩ ⟨c, d, hre', him'⟩
    exact ⟨a + c, b + d, by simp [Complex.add_re, hre, hre'],
      by simp [Complex.add_im, him, him']⟩
  · rintro w v _ _ ⟨a, b, hre, him⟩ ⟨c, d, hre', him'⟩
    exact ⟨a * c - b * d, a * d + b * c,
      by simp [Complex.mul_re, hre, him, hre', him'],
      by simp [Complex.mul_im, hre, him, hre', him']⟩

lemma rootTwo_not_mem_K : rootTwo ∉ K := by
  intro h
  obtain ⟨a, _, ha, _⟩ := rational_parts_of_mem_K h
  exact irrational_sqrt_two ⟨a, ha.symm⟩

end OMA.P_mo_313775

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313775.main) := by
  open OMA.P_mo_313775 in
  intro h
  rw [torsion_field_eq, weber_field_eq] at h
  apply rootTwo_not_mem_K
  rw [← h]
  exact mem_adjoin_over_K (Set.mem_singleton rootTwo)
