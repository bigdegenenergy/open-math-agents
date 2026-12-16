import OMAStatements.S_mo_368634

open OMA.S_mo_368634
open scoped TensorProduct

namespace OMA.P_mo_368634

private abbrev V := ℂ × ℂ
private abbrev G := (Module.End ℂ V)ˣ
private abbrev H := MonoidAlgebra ℂ G

private noncomputable def basisElem (g : G) : H :=
  MonoidAlgebra.of ℂ G g

private noncomputable def rep : H →ₐ[ℂ] Module.End ℂ V :=
  MonoidAlgebra.lift ℂ (Module.End ℂ V) G (Units.coeHom _)

private noncomputable def scalarAction (X : Type) [AddCommGroup X] [Module ℂ X] :
    ℂ →ₐ[ℂ] Module.End ℂ X :=
  Algebra.ofId ℂ _

private noncomputable def unitRep : H →ₐ[ℂ] Module.End ℂ ℂ :=
  (scalarAction ℂ).comp (Bialgebra.counitAlgHom ℂ H)

@[simp] private lemma scalarAction_apply {X : Type} [AddCommGroup X] [Module ℂ X]
    (a : ℂ) (x : X) : scalarAction X a x = a • x :=
  rfl

@[simp] private lemma rep_basis (g : G) : rep (basisElem g) = g.val :=
  MonoidAlgebra.lift_of _ _

@[simp] private lemma counit_basis (g : G) :
    Bialgebra.counitAlgHom ℂ H (basisElem g) = 1 :=
  (MonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) g).counit_eq_one

@[simp] private lemma comul_basis (g : G) :
    Bialgebra.comulAlgHom ℂ H (basisElem g) = basisElem g ⊗ₜ[ℂ] basisElem g :=
  (MonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) g).comul_eq_tmul_self

@[simp] private lemma unitRep_apply (h : H) (a : ℂ) :
    unitRep h a = Bialgebra.counitAlgHom ℂ H h • a := by
  simp [unitRep]

@[simp] private lemma act_tmul {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (ρ : H →ₐ[ℂ] Module.End ℂ X)
    (σ : H →ₐ[ℂ] Module.End ℂ Y) (h k : H) (x : X) (y : Y) :
    tensorAct ρ σ (h ⊗ₜ[ℂ] k) (x ⊗ₜ[ℂ] y) = ρ h x ⊗ₜ[ℂ] σ k y := by
  simp [tensorAct]

private lemma trivialR : IsQuasitriangular (1 : H ⊗[ℂ] H) := by
  refine ⟨isUnit_one, ?_, ?_, ?_⟩
  · intro h
    rw [one_mul, mul_one]
    exact (Coalgebra.comm_comul (R := ℂ) h).symm
  · simp only [map_one, mul_one]
  · simp only [map_one, mul_one]

private lemma unitAlgebra : BraidedCommAlgebra (1 : H ⊗[ℂ] H) unitRep := by
  refine ⟨fun h => unitRep_apply h 1, ?_, ?_⟩
  · intro h a b
    induction h using MonoidAlgebra.induction_on with
    | of g =>
      rw [show MonoidAlgebra.of ℂ G g = basisElem g from rfl, comul_basis]
      simp only [act_tmul, unitRep_apply, counit_basis, one_smul]
      simp
    | add h k hh hk =>
      simp only [map_add, LinearMap.add_apply, hh, hk]
    | smul r h hh =>
      simp only [map_smul, LinearMap.smul_apply, hh]
  · intro a b
    simp [Algebra.TensorProduct.one_def, mul_comm]

private lemma unitModule : InternalModule unitRep rep (scalarAction V) := by
  intro h a v
  induction h using MonoidAlgebra.induction_on with
  | of g =>
    rw [show MonoidAlgebra.of ℂ G g = basisElem g from rfl, comul_basis]
    simp only [act_tmul, unitRep_apply, counit_basis, one_smul]
    simp
  | add h k hh hk =>
    simp only [map_add, LinearMap.add_apply, hh, hk]
  | smul r h hh =>
    simp only [map_smul, LinearMap.smul_apply, hh]

private noncomputable def asUnit (e : V ≃ₗ[ℂ] V) : G where
  val := e.toLinearMap
  inv := e.symm.toLinearMap
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private lemma simpleRep : SimpleInternalModule rep (scalarAction V) := by
  refine ⟨inferInstance, ?_⟩
  intro W hW _
  by_cases hzero : W = ⊥
  · exact Or.inl hzero
  right
  have hsign {x y : ℂ} (h : (x, y) ∈ W) : (x, -y) ∈ W := by
    let g : G := asUnit ((LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.neg ℂ))
    simpa [g, asUnit, LinearEquiv.neg_apply] using hW (basisElem g) (x, y) h
  have hswap {x y : ℂ} (h : (x, y) ∈ W) : (y, x) ∈ W := by
    let g : G := asUnit (LinearEquiv.prodComm ℂ ℂ ℂ)
    simpa [g, asUnit] using hW (basisElem g) (x, y) h
  obtain ⟨⟨x, y⟩, hxy, hne⟩ := W.ne_bot_iff.mp hzero
  have e₁ : ((1 : ℂ), (0 : ℂ)) ∈ W := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        exact hne (by simp [hx, hy])
      have h : (y, (0 : ℂ)) ∈ W := hswap (by simpa [hx] using hxy)
      simpa [Prod.smul_mk, smul_eq_mul, hy] using W.smul_mem y⁻¹ h
    · have h : (x + x, (0 : ℂ)) ∈ W := by
        simpa [Prod.mk_add_mk] using W.add_mem hxy (hsign hxy)
      have hxx : x + x ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hx
      simpa [Prod.smul_mk, smul_eq_mul, hxx] using W.smul_mem (x + x)⁻¹ h
  have e₂ : ((0 : ℂ), (1 : ℂ)) ∈ W := hswap e₁
  apply top_unique
  rintro ⟨a, b⟩ _
  have ha : (a, (0 : ℂ)) ∈ W := by
    simpa [Prod.smul_mk, smul_eq_mul] using W.smul_mem a e₁
  have hb : ((0 : ℂ), b) ∈ W := by
    simpa [Prod.smul_mk, smul_eq_mul] using W.smul_mem b e₂
  simpa [Prod.mk_add_mk] using W.add_mem ha hb

end OMA.P_mo_368634

open OMA.P_mo_368634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368634.main) := by
  intro h
  have hd := h H 1 trivialR ℂ unitRep unitAlgebra V rep (scalarAction V) unitModule simpleRep
  norm_num [V, Module.finrank_prod] at hd
