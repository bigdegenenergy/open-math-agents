import OMAStatements.S_mo_141951

namespace OMA.P_mo_141951

open OMA.S_mo_141951

private noncomputable def g : Matrix₂ :=
  ⟨1, PowerSeries.X, PowerSeries.X, 1 + PowerSeries.X ^ 2⟩

private noncomputable def h : Matrix₂ :=
  ⟨1, PowerSeries.X ^ 2, 1, 1 + PowerSeries.X ^ 2⟩

private theorem rel₁_mem (m : Matrix₂) : relation₁ m ∈ relations m := by
  apply Submodule.subset_span
  simp

private theorem rel₃_mem (m : Matrix₂) : relation₃ m ∈ relations m := by
  apply Submodule.subset_span
  simp

private theorem g_constant (p : LinearForms) (hp : p ∈ relations g) :
    PowerSeries.constantCoeff p.2.1 = 0 := by
  refine Submodule.span_induction (p := fun p _ => PowerSeries.constantCoeff p.2.1 = 0)
    ?_ ?_ ?_ ?_ hp
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> simp [g, relation₁, relation₂, relation₃, PowerSeries.constantCoeff_X]
  · exact map_zero _
  · intro p q _ _ hp hq
    change PowerSeries.constantCoeff (p.2.1 + q.2.1) = 0
    rw [map_add, hp, hq, add_zero]
  · intro a p _ hp
    change PowerSeries.constantCoeff (a * p.2.1) = 0
    rw [map_mul, hp, mul_zero]

private theorem g_defect_ne_zero : defect g ≠ 0 := by
  let v : LinearForms := (0, 1, -1)
  let q : Cotangent g := (relations g).mkQ v
  have hq : q ≠ 0 := by
    intro hz
    have hv : v ∈ relations g := (Submodule.Quotient.mk_eq_zero (relations g)).mp hz
    have hc := g_constant v hv
    simp [v] at hc
  have ht : q ∈ Submodule.torsion R (Cotangent g) := by
    apply (Submodule.mem_torsion_iff _).mpr
    refine ⟨⟨PowerSeries.X, mem_nonZeroDivisors_iff_ne_zero.mpr PowerSeries.X_ne_zero⟩, ?_⟩
    change (PowerSeries.X : R) • (relations g).mkQ v = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have he : (PowerSeries.X : R) • v = relation₁ g := by
      apply Prod.ext
      · change (PowerSeries.X : R) * 0 = 0
        simp
      · apply Prod.ext
        · change (PowerSeries.X : R) * 1 = PowerSeries.X
          simp
        · change (PowerSeries.X : R) * (-1) = -PowerSeries.X
          simp
    exact he ▸ rel₁_mem g
  intro hz
  have hs := Module.length_eq_zero_iff.mp hz
  exact hq (congrArg Subtype.val (hs.elim ⟨q, ht⟩ 0))

private noncomputable def f : LinearForms →ₗ[R] R where
  toFun p := p.2.2 - PowerSeries.X ^ 2 * p.1 + PowerSeries.X ^ 2 * p.2.1
  map_add' p q := by
    change (p.2.2 + q.2.2) - PowerSeries.X ^ 2 * (p.1 + q.1) +
      PowerSeries.X ^ 2 * (p.2.1 + q.2.1) = _
    ring
  map_smul' a p := by
    change a * p.2.2 - PowerSeries.X ^ 2 * (a * p.1) +
      PowerSeries.X ^ 2 * (a * p.2.1) = _
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

private theorem h_relations : relations h = LinearMap.ker f := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    change f p = 0
    rcases hp with rfl | rfl | rfl <;>
      simp [f, h, relation₁, relation₂, relation₃]
  · rintro ⟨x, y, z⟩ hp
    have hz : z - PowerSeries.X ^ 2 * x + PowerSeries.X ^ 2 * y = 0 :=
      LinearMap.mem_ker.mp hp
    have he : (x, y, z) = y • relation₁ h + (-x) • relation₃ h := by
      apply Prod.ext
      · change x = y * 0 + (-x) * (-1)
        ring
      · apply Prod.ext
        · change y = y * 1 + (-x) * 0
          ring
        · change z = y * (-(PowerSeries.X : R) ^ 2) + (-x) * (1 - (1 + PowerSeries.X ^ 2))
          linear_combination hz
    rw [he]
    exact (relations h).add_mem ((relations h).smul_mem y (rel₁_mem h))
      ((relations h).smul_mem (-x) (rel₃_mem h))

private theorem h_defect_zero : defect h = 0 := by
  let fQ := (relations h).liftQ f h_relations.le
  have no_torsion (q : Cotangent h) (hq : q ∈ Submodule.torsion R (Cotangent h)) : q = 0 := by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff q).mp hq
    have ha₀ : (a : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
    have hfq : fQ q = 0 := by
      change (a : R) • q = 0 at ha
      exact (mul_eq_zero.mp (show (a : R) * fQ q = 0 by
        change (a : R) • fQ q = 0
        rw [← map_smul, ha, map_zero])).resolve_left ha₀
    obtain ⟨p, rfl⟩ := (relations h).mkQ_surjective q
    apply (Submodule.Quotient.mk_eq_zero (relations h)).mpr
    rw [h_relations, LinearMap.mem_ker]
    exact hfq
  apply Module.length_eq_zero_iff.mpr
  exact ⟨fun a b => Subtype.ext ((no_torsion a.val a.property).trans
    (no_torsion b.val b.property).symm)⟩

private theorem g_disc_ne_zero : discriminant g ≠ 0 := by
  have he : discriminant g = PowerSeries.X ^ 2 * (4 + PowerSeries.X ^ 2) := by
    unfold discriminant g
    ring
  rw [he]
  refine mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) ?_
  intro hz
  have hc := congrArg (PowerSeries.constantCoeff (R := ℂ)) hz
  have hfour : (4 : R) = (1 + 1) + (1 + 1) := by ring
  simp only [hfour, map_add, map_one, map_pow, PowerSeries.constantCoeff_X, map_zero] at hc
  norm_num at hc

theorem result :
    ∃ a b : Matrix₂, det a = 1 ∧ det b = 1 ∧
      discriminant a ≠ 0 ∧ discriminant b ≠ 0 ∧
      discriminant a = discriminant b ∧ defect a ≠ defect b := by
  have hdisc : discriminant g = discriminant h := rfl
  refine ⟨g, h, ?_, ?_, g_disc_ne_zero, hdisc ▸ g_disc_ne_zero, hdisc, ?_⟩
  · unfold det g
    ring
  · unfold det h
    ring
  · simpa [h_defect_zero] using g_defect_ne_zero

end OMA.P_mo_141951

theorem OMA.solution : type_of% @OMA.S_mo_141951.main :=
  OMA.P_mo_141951.result
