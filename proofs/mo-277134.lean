import OMAStatements.S_mo_277134

open OMA.S_mo_277134
open scoped TensorProduct

namespace OMA.P_mo_277134

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
variable {C : Type*} [CommRing C] [Algebra ℤ C]

noncomputable abbrev inclusion (p : ℕ) [Fact p.Prime] :=
  IsScalarTower.toAlgHom ℤ ℤ_[p] ℚ_[p]

theorem denominators (f : ℤ_[p] →ₐ[ℤ] C) (hp : IsUnit (p : C)) :
    ∀ x : nonZeroDivisors ℤ_[p], IsUnit (f x) := by
  intro x
  have hx : (x : ℤ_[p]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp x.property
  rw [PadicInt.unitCoeff_spec hx, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff hx).isUnit.map f).mul (hp.pow _)

noncomputable def extend (f : ℤ_[p] →ₐ[ℤ] C) (hp : IsUnit (p : C)) : ℚ_[p] →ₐ[ℤ] C where
  toRingHom := IsLocalization.lift (g := f.toRingHom) (denominators f hp)
  commutes' z := by
    change (IsLocalization.lift (g := f.toRingHom) (denominators f hp))
      (algebraMap ℤ ℚ_[p] z) = algebraMap ℤ C z
    rw [IsScalarTower.algebraMap_apply ℤ ℤ_[p] ℚ_[p], IsLocalization.lift_eq]
    exact f.commutes z

@[simp]
theorem extend_comp (f : ℤ_[p] →ₐ[ℤ] C) (hp : IsUnit (p : C)) :
    (extend f hp).comp (inclusion p) = f := by
  apply AlgHom.ext
  intro x
  exact IsLocalization.lift_eq (denominators f hp) x

theorem padic_ext {f g : ℚ_[p] →ₐ[ℤ] C}
    (h : f.comp (inclusion p) = g.comp (inclusion p)) : f = g := by
  have he : f.toRingHom = g.toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (congrArg AlgHom.toRingHom h)
  exact AlgHom.ext fun x => RingHom.congr_fun he x

theorem distinct_unit (h : p ≠ q) (f : ℤ_[q] →ₐ[ℤ] C) : IsUnit (p : C) := by
  have hu : IsUnit (p : ℤ_[q]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr h.symm))
  simpa only [map_natCast] using hu.map f

end OMA.P_mo_277134

open OMA.P_mo_277134 Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_277134.main := by
  intro p q _ _ hpq
  let l : ℤ_[p] →ₐ[ℤ] ℤ_[p] ⊗[ℤ] ℤ_[q] := includeLeft
  let r : ℤ_[q] →ₐ[ℤ] ℤ_[p] ⊗[ℤ] ℤ_[q] := includeRight
  let fl := extend l (distinct_unit hpq r)
  let fr := extend r (distinct_unit hpq.symm l)
  let inv := lift fl fr (fun _ _ => Commute.all _ _)
  have hleft : inv.comp (canonMap p q) = AlgHom.id ℤ _ := by
    apply Algebra.TensorProduct.ext
    · rw [AlgHom.comp_assoc, canonMap, map_comp_includeLeft, ← AlgHom.comp_assoc]
      simp [inv, fl, l, inclusion]
    · change (inv.comp (canonMap p q)).comp includeRight = (AlgHom.id ℤ _).comp includeRight
      rw [AlgHom.comp_assoc, canonMap, map_comp_includeRight, ← AlgHom.comp_assoc]
      simp [inv, fr, r, inclusion]
  have hright : (canonMap p q).comp inv = AlgHom.id ℤ _ := by
    apply Algebra.TensorProduct.ext
    · apply padic_ext
      simp [AlgHom.comp_assoc, canonMap, inv, fl, l, inclusion]
    · change ((canonMap p q).comp inv).comp includeRight = (AlgHom.id ℤ _).comp includeRight
      apply padic_ext
      simp [AlgHom.comp_assoc, canonMap, inv, fr, r, inclusion]
  have hl : Function.LeftInverse inv (canonMap p q) := fun x => AlgHom.congr_fun hleft x
  have hr : Function.RightInverse inv (canonMap p q) := fun x => AlgHom.congr_fun hright x
  exact ⟨hl.injective, hr.surjective⟩
