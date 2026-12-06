import OMAStatements.S_mo_384023

open OMA.S_mo_384023

namespace OMA.P_mo_384023

theorem hopf_of_rf {G : Type*} [Group G] (hfg : Group.FG G) (hrf : IsResiduallyFinite G) :
    Hopfian G := by
  intro f hf
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨N, hN, hfin, hgN⟩ := hrf g hne
  obtain ⟨S, hS⟩ := hfg.out
  have hinj : Function.Injective (fun φ : G →* G ⧸ N => fun s : S => φ s) := by
    intro φ ψ h
    apply MonoidHom.eq_of_eqOn_dense hS
    intro x hx
    exact congrFun h ⟨x, hx⟩
  have : Finite (G →* G ⧸ N) := Finite.of_injective _ hinj
  have hcomp : Function.Injective (fun φ : G →* G ⧸ N => φ.comp f) := by
    intro φ ψ h
    ext x
    obtain ⟨y, rfl⟩ := hf x
    exact DFunLike.congr_fun h y
  obtain ⟨ψ, hψ⟩ := (Finite.injective_iff_surjective.mp hcomp) (QuotientGroup.mk' N)
  apply hgN
  have := DFunLike.congr_fun hψ g
  simp only [MonoidHom.comp_apply, hg, map_one] at this
  simpa using this.symm

theorem rf_gal (K : Type*) [Field K] (H : Subgroup (AbsoluteGaloisGroup K)) :
    IsResiduallyFinite H := by
  intro g hg
  have hg1 : (g : AbsoluteGaloisGroup K) ≠ 1 := by
    intro h
    apply hg
    exact Subtype.ext h
  obtain ⟨x, hx⟩ : ∃ x, (g : AbsoluteGaloisGroup K) x ≠ x := by
    by_contra h
    push_neg at h
    apply hg1
    ext y
    exact h y
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let E : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K (IntermediateField.adjoin K {x}) (AlgebraicClosure K)
  let φ := (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) E).comp H.subtype
  refine ⟨φ.ker, inferInstance, ?_, ?_⟩
  · exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm
  · rw [ne_eq, QuotientGroup.eq_one_iff, MonoidHom.mem_ker]
    intro h
    have hm : (g : AbsoluteGaloisGroup K) ∈
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) E).ker := h
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.mem_fixingSubgroup_iff] at hm
    exact hx (hm x (IntermediateField.le_normalClosure (IntermediateField.adjoin K {x})
      (IntermediateField.mem_adjoin_simple_self K x)))

end OMA.P_mo_384023

theorem OMA.solution : type_of% @OMA.S_mo_384023.main := by
  intro K _ H hfg
  exact ⟨OMA.P_mo_384023.rf_gal K H, OMA.P_mo_384023.hopf_of_rf hfg (OMA.P_mo_384023.rf_gal K H)⟩
