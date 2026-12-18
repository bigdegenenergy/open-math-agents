import OMAStatements.S_mo_62389

open OMA.S_mo_62389

namespace OMA.P_mo_62389

/-- The longitude has exponent sum zero, so both meridians can map to the integer one. -/
def exponent : FillingGroup 0 1 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    intro r hr
    rcases (show r = knotRelator ∨ r = meridianWord ^ (0 : ℤ) * longitudeWord ^ (1 : ℤ)
      from by simpa only [fillingRelators, Set.mem_insert_iff, Set.mem_singleton_iff] using hr)
      with rfl | rfl
    · apply Multiplicative.toAdd.injective
      norm_num [knotRelator, meridianWord, secondWord]
    · apply Multiplicative.toAdd.injective
      norm_num [longitudeWord, meridianWord, secondWord, toAdd_pow])

abbrev meridian : FillingGroup 0 1 := PresentedGroup.of false

lemma exponent_meridian : (exponent meridian).toAdd = 1 := by
  simp [exponent]

noncomputable def imagI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
noncomputable def imagJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

lemma unitary_of_normSq_one (v : Quaternion ℝ) (h : Quaternion.normSq v = 1) :
    v ∈ unitary (Quaternion ℝ) := by
  apply Unitary.mem_iff.mpr
  rw [Quaternion.star_mul_self, Quaternion.self_mul_star, h]
  simp

noncomputable def unitI : SU2 :=
  ⟨imagI, unitary_of_normSq_one imagI (by rw [Quaternion.normSq_def']; norm_num [imagI])⟩

noncomputable def unitJ : SU2 :=
  ⟨imagJ, unitary_of_normSq_one imagJ (by rw [Quaternion.normSq_def']; norm_num [imagJ])⟩

noncomputable def rho : FillingGroup 0 1 →* SU2 :=
  (zpowersHom SU2 unitI).comp exponent

lemma rho_meridian : rho meridian = unitI := by
  simp [rho, exponent_meridian]

lemma rho_noncentral : ∃ g : FillingGroup 0 1, ∃ u : SU2, rho g * u ≠ u * rho g := by
  refine ⟨meridian, unitJ, ?_⟩
  rw [rho_meridian]
  intro h
  have he : imagI * imagJ = imagJ * imagI := congrArg Subtype.val h
  have hk := congrArg (fun v : Quaternion ℝ => v.imK) he
  simp only [Quaternion.imK_mul] at hk
  norm_num [imagI, imagJ] at hk

lemma adjoint_fixes_I (g : FillingGroup 0 1) : adjoint (rho g) imagI = imagI := by
  have h : Commute (rho g) unitI := by
    simpa only [rho, MonoidHom.comp_apply, zpowersHom_apply] using
      (Commute.refl unitI).zpow_left (exponent g).toAdd
  have hm : (rho g : Quaternion ℝ) * imagI = imagI * (rho g : Quaternion ℝ) :=
    congrArg Subtype.val h.eq
  change (rho g : Quaternion ℝ) * imagI * star (rho g : Quaternion ℝ) = imagI
  have hu : (rho g : Quaternion ℝ) * star (rho g : Quaternion ℝ) = 1 :=
    (rho g).property.2
  rw [hm, mul_assoc, hu, mul_one]

noncomputable def cocycle (g : FillingGroup 0 1) : Quaternion ℝ :=
  (exponent g).toAdd • imagI

lemma cocycle_imaginary (g : FillingGroup 0 1) : (cocycle g).re = 0 := by
  rw [cocycle, Quaternion.re_smul]
  change (exponent g).toAdd • (0 : ℝ) = 0
  exact smul_zero _

lemma cocycle_mul (g h : FillingGroup 0 1) :
    cocycle (g * h) = cocycle g + adjoint (rho g) (cocycle h) := by
  have hadj : ∀ (n : ℤ) (v : Quaternion ℝ),
      adjoint (rho g) (n • v) = n • adjoint (rho g) v := by
    intro n v
    simp only [adjoint, mul_smul_comm, smul_mul_assoc]
  simp only [cocycle, map_mul, toAdd_mul, add_zsmul, hadj, adjoint_fixes_I]

lemma adjoint_I_imI (v : Quaternion ℝ) : (adjoint unitI v).imI = v.imI := by
  change (imagI * v * star imagI).imI = v.imI
  simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  norm_num [imagI]

end OMA.P_mo_62389

open OMA.P_mo_62389 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62389.main) := by
  intro h
  obtain ⟨v, _, hv⟩ :=
    h 0 1 ⟨0, 1, by norm_num⟩ rho rho_noncentral cocycle cocycle_imaginary cocycle_mul
  have hi := hv meridian
  rw [cocycle, exponent_meridian, one_zsmul, rho_meridian] at hi
  have he := congrArg (fun a : Quaternion ℝ => a.imI) hi
  simp [adjoint_I_imI, imagI] at he
