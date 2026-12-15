import OMAReductions.R_mo_487945_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_487945

private theorem rescale_second {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (u : Rˣ) :
    Nat.card {z : Module.End R M × Module.End R M //
      z.1 * z.2 = a • 1 ∧ z.2 * z.1 = a • 1} =
    Nat.card {z : Module.End R M × Module.End R M //
      z.1 * z.2 = ((u : R) * a) • 1 ∧ z.2 * z.1 = ((u : R) * a) • 1} := by
  let scale : Module.End R M ≃ Module.End R M :=
    { toFun := fun y => (u : R) • y
      invFun := fun y => (↑(u⁻¹) : R) • y
      left_inv := by intro y; simp [smul_smul]
      right_inv := by intro y; simp [smul_smul] }
  apply Nat.card_congr
  refine ((Equiv.refl (Module.End R M)).prodCongr scale).subtypeEquiv ?_
  intro z
  change (z.1 * z.2 = a • 1 ∧ z.2 * z.1 = a • 1) ↔
    (z.1 * ((u : R) • z.2) = ((u : R) * a) • 1 ∧
      ((u : R) • z.2) * z.1 = ((u : R) * a) • 1)
  rw [mul_smul_comm, smul_mul_assoc, ← smul_smul]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨congrArg scale h₁, congrArg scale h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨scale.injective h₁, scale.injective h₂⟩

theorem OMA.solution : OMA.R_mo_487945_R1.H1 := by
  intro R _ _ _ n partition π ρ hπ hρ
  have hspan : Ideal.span ({π} : Set R) = Ideal.span {ρ} :=
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ).symm.trans
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ρ).mp hρ)
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hscale : (u : R) * π = ρ := (mul_comm _ _).trans hu
  let parts := partition.parts.sort (· ≤ ·)
  have hquot : (fun i : Fin parts.length => Ideal.span ({π ^ parts.get i} : Set R)) =
      (fun i : Fin parts.length => Ideal.span ({ρ ^ parts.get i} : Set R)) := by
    funext i
    change Ideal.span ({π ^ parts.get i} : Set R) = Ideal.span {ρ ^ parts.get i}
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, hspan]
  let count (I : Fin parts.length → Ideal R) :=
    let E := Module.End R ((i : Fin parts.length) → R ⧸ I i)
    Nat.card {z : E × E // z.1 * z.2 = ρ • 1 ∧ z.2 * z.1 = ρ • 1}
  calc
    endomorphismPairCount π partition = count (fun i => Ideal.span {π ^ parts.get i}) := by
      have h := rescale_second (M := PartitionModule π partition) π u
      rw [hscale] at h
      exact h
    _ = count (fun i => Ideal.span {ρ ^ parts.get i}) := congrArg count hquot
    _ = endomorphismPairCount ρ partition := rfl
