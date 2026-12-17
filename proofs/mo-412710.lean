import OMAStatements.S_mo_412710

open OMA.S_mo_412710
open scoped Matrix

namespace OMA.P_mo_412710

variable {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V] {n : ℕ}

lemma matrix_apply (b : Module.Basis (Fin n) (ZMod 2) V)
    (ρ : Representation (ZMod 2) G V) (g : G) (x : V) :
    actionMatrix b ρ g *ᵥ b.equivFun x = b.equivFun (ρ g x) := by
  have hmatrix : actionMatrix b ρ g = LinearMap.toMatrix b b (ρ g) := by
    ext i j
    exact (LinearMap.toMatrix_apply b b (ρ g) i j).symm
  rw [hmatrix, b.equivFun_apply, b.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr b b (ρ g) x

lemma action_one (ρ : Representation (ZMod 2) G V) (x : V) : ρ 1 x = x :=
  congrArg (fun f : V →ₗ[ZMod 2] V => f x) (map_one ρ)

lemma action_mul (ρ : Representation (ZMod 2) G V) (g h : G) (x : V) :
    ρ (g * h) x = ρ g (ρ h x) :=
  congrArg (fun f : V →ₗ[ZMod 2] V => f x) (map_mul ρ g h)

lemma representative_mem (table : Finset (ActionMatrix n)) (x : Coordinates n) :
    representative table x ∈ orbitFromTable table x := by
  let _ := coordinateOrder n
  exact Finset.min'_mem _ _

lemma representative_eq_of_orbit_eq (table : Finset (ActionMatrix n))
    {x y : Coordinates n} (h : orbitFromTable table x = orbitFromTable table y) :
    representative table x = representative table y := by
  let _ := coordinateOrder n
  apply le_antisymm
  · exact Finset.min'_le _ _ (h.symm ▸ representative_mem table y)
  · exact Finset.min'_le _ _ (h ▸ representative_mem table x)

end OMA.P_mo_412710

open OMA.P_mo_412710

theorem OMA.solution : type_of% @OMA.S_mo_412710.main := by
  intro G V _ _ _ n b ρ
  constructor
  · refine ⟨(Set.toFinite (Set.range (actionMatrix b ρ))).toFinset, ?_⟩
    intro A
    rw [Set.Finite.mem_toFinset]
    rfl
  intro table htable
  have horbit (x : V) (y : Coordinates n) :
      y ∈ orbitFromTable table (b.equivFun x) ↔ ∃ g, b.equivFun (ρ g x) = y := by
    unfold orbitFromTable
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (h | ⟨A, hA, hy⟩)
      · exact ⟨1, by rw [action_one, h]⟩
      · obtain ⟨g, rfl⟩ := (htable A).mp hA
        exact ⟨g, (matrix_apply b ρ g x).symm.trans hy⟩
    · rintro ⟨g, rfl⟩
      exact Or.inr ⟨actionMatrix b ρ g, (htable _).mpr ⟨g, rfl⟩, matrix_apply b ρ g x⟩
  have hrep (x : V) : ∃ g, b.equivFun (ρ g x) = representative table (b.equivFun x) :=
    (horbit x _).mp (representative_mem table _)
  refine ⟨horbit, hrep, ?_⟩
  intro x y
  constructor
  · intro heq
    obtain ⟨g, hg⟩ := hrep x
    obtain ⟨h, hh⟩ := hrep y
    have hxy : ρ g x = ρ h y := b.equivFun.injective (hg.trans (heq.trans hh.symm))
    exact ⟨h⁻¹ * g, by rw [action_mul, hxy, ← action_mul, inv_mul_cancel, action_one]⟩
  · rintro ⟨g, rfl⟩
    apply representative_eq_of_orbit_eq
    ext z
    rw [horbit, horbit]
    constructor
    · rintro ⟨h, hz⟩
      refine ⟨h * g⁻¹, ?_⟩
      rw [action_mul ρ h g⁻¹, ← action_mul ρ g⁻¹ g, inv_mul_cancel, action_one, hz]
    · rintro ⟨h, hz⟩
      exact ⟨h * g, by rw [action_mul, hz]⟩
