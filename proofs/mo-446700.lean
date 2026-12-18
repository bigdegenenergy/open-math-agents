import OMAStatements.S_mo_446700

open scoped Manifold ContDiff unitInterval
open MulOpposite OMA.S_mo_446700

namespace OMA.P_mo_446700

/-- Lifts of the same component induce the same unpointed homotopy class. -/
theorem translation_homotopic {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (H : Subgroup G) {g g' : G} (h : ZerothHomotopy.mk g = ZerothHomotopy.mk g') :
    (leftTranslation H g).Homotopic (leftTranslation H g') := by
  obtain ⟨p⟩ : Joined g g' := Quotient.exact h
  exact ⟨{
    toFun := fun q => p q.1 • q.2
    continuous_toFun := (p.continuous.comp continuous_fst).smul continuous_snd
    map_zero_left := fun x => by simp [leftTranslation]
    map_one_left := fun x => by simp [leftTranslation]
  }⟩

/-- In a right action model of the principal bundle, a lift from `e` to `eg`
gives the continuous family of fiber paths `t ↦ [p(t)x]`. At the endpoint this
family sends the coset represented by `x` to the coset represented by `gx`. -/
theorem liftedTransport {G X : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [TopologicalSpace X] [MulAction Gᵐᵒᵖ X] [ContinuousSMul Gᵐᵒᵖ X]
    (H : Subgroup G) {e : X} {g : G} (p : Path e (op g • e)) :
    ∃ F : C(I × (G ⧸ H), MulAction.orbitRel.Quotient H.op X),
      (∀ t x, F (t, QuotientGroup.mk x) = ⟦op x • p t⟧) ∧
      (∀ x, F (0, QuotientGroup.mk x) = ⟦op x • e⟧) ∧
      (∀ x, F (1, QuotientGroup.mk x) = ⟦op (g * x) • e⟧) := by
  let F : I × (G ⧸ H) → MulAction.orbitRel.Quotient H.op X := fun (t, z) =>
    Quotient.lift (fun x : G => ⟦op x • p t⟧) (by
      intro x y hxy
      obtain ⟨a, ha⟩ : x ∈ MulAction.orbit H.op y := hxy
      change y * unop (a : Gᵐᵒᵖ) = x at ha
      subst x
      rw [op_mul, mul_smul]
      exact MulAction.orbitRel.Quotient.quotient_smul_eq (g := a)) z
  have hF : Continuous F := by
    rw [← (IsOpenQuotientMap.id.prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := H))).continuous_comp_iff]
    exact continuous_quot_mk.comp
      ((continuous_op.comp continuous_snd).smul (p.continuous.comp continuous_fst))
  refine ⟨⟨F, hF⟩, fun _ _ => rfl, ?_, ?_⟩
  · intro x
    change (⟦op x • p 0⟧ : MulAction.orbitRel.Quotient H.op X) = ⟦op x • e⟧
    rw [p.source]
  · intro x
    change (⟦op x • p 1⟧ : MulAction.orbitRel.Quotient H.op X) = ⟦op (g * x) • e⟧
    rw [p.target, op_mul, mul_smul]

/-- A path in a discrete space has equal endpoints. -/
private theorem discrete_path_endpoints {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    {x y : X} (p : Path x y) : x = y :=
  (isPreconnected_range p.continuous).subsingleton p.source_mem_range p.target_mem_range

/-- The nonidentity component of the discrete two-element Lie group moves the identity coset
of the trivial subgroup, even at the level of path components. -/
theorem noBasedRepresentative : ¬ (type_of% @OMA.S_mo_446700.main) := by
  intro h
  let G := Multiplicative (ZMod 2)
  let E := Fin 0 → ℝ
  let : ChartedSpace E G := ChartedSpace.ofDiscreteTopology
  have : IsManifold 𝓘(ℝ, E) ∞ G := IsManifold.of_discreteTopology ∞
  have : LieGroup 𝓘(ℝ, E) ∞ G := {
    contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology
  }
  let H : Subgroup G := ⊥
  let a : G := Multiplicative.ofAdd (1 : ZMod 2)
  obtain ⟨g, hg, f, hf, ⟨F⟩⟩ :=
    h E G H (isClosed_discrete _) (ZerothHomotopy.mk a)
  obtain ⟨p⟩ : Joined g a := Quotient.exact hg
  have hga := discrete_path_endpoints p
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology (isOpen_discrete _)
  have heq := discrete_path_endpoints (F.evalAt (QuotientGroup.mk (1 : G)))
  rw [hf] at heq
  change (QuotientGroup.mk (g * 1) : G ⧸ H) = QuotientGroup.mk 1 at heq
  rw [mul_one, hga] at heq
  have hm := QuotientGroup.eq.mp heq
  have ha : a⁻¹ = 1 := Subgroup.mem_bot.mp (by simpa only [mul_one] using hm)
  exact (by decide : a ≠ 1) (inv_eq_one.mp ha)

end OMA.P_mo_446700

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446700.main) :=
  OMA.P_mo_446700.noBasedRepresentative
