import OMAStatements.S_mo_438458

open MeasureTheory
open OMA.S_mo_438458

namespace OMA.P_mo_438458

private theorem adelesReduced (k : Type) [Field k] [NumberField k] :
    IsReduced (Adeles k) := by
  constructor
  intro a ha
  obtain ⟨n, hn⟩ := ha
  apply Prod.ext
  · funext v
    exact eq_zero_of_pow_eq_zero (congrArg (fun z : Adeles k => z.1 v) hn)
  · apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    exact eq_zero_of_pow_eq_zero (congrArg (fun z : Adeles k => z.2 v) hn)

variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

private theorem unipotent_prod (a b : V ≃ₗ[R] V) (ha : Unipotent a) (hb : Unipotent b) :
    Unipotent (LinearEquiv.prodCongr a b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hPair : IsNilpotent ((a.toLinearMap, b.toLinearMap) - 1 :
      Module.End R V × Module.End R V) := by
    refine ⟨max i j, Prod.ext ?_ ?_⟩
    · exact pow_eq_zero_of_le (le_max_left i j) hi
    · exact pow_eq_zero_of_le (le_max_right i j) hj
  have hImage := hPair.map (LinearMap.prodMapRingHom (R := R) (M := V) (M₂ := V))
  rwa [map_sub, map_one] at hImage

private theorem unipotent_conj (a u : W ≃ₗ[R] W) (hu : Unipotent u) :
    Unipotent (a * u * a⁻¹) := by
  have hImage := (show IsNilpotent (u.toLinearMap - 1 : Module.End R W) from hu).map
    a.conjRingEquiv
  rw [map_sub, map_one] at hImage
  exact hImage

private theorem det_of_nilpotent_difference [IsReduced R] [Module.Free R W] [Module.Finite R W]
    (e : Module.End R W) (he : IsNilpotent (e - 1)) : LinearMap.det e = 1 := by
  classical
  let d := e - 1
  let B := Module.Free.chooseBasis R W
  have hMatrix := (show IsNilpotent (-d) from he.neg).map (LinearMap.toMatrixAlgEquiv B)
  have hPoly : IsNilpotent
      ((-d).charpoly - Polynomial.X ^ Fintype.card (Module.Free.ChooseBasisIndex R W)) :=
    Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hMatrix
  have hEval := (hPoly.map (Polynomial.evalRingHom (1 : R))).eq_zero
  have hAdd : algebraMap R (Module.End R W) 1 - -d = e := by
    rw [map_one]
    dsimp [d]
    abel
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, sub_eq_zero] at hEval
  rwa [LinearMap.eval_charpoly, hAdd] at hEval

private theorem detOn_unipotent [IsReduced R]
    (L : Submodule R W) [Module.Free R L] [Module.Finite R L]
    (p : W ≃ₗ[R] W) (hp : ∀ v ∈ L, p v ∈ L) (hu : Unipotent p) :
    detOn L p hp = 1 := by
  let d : Module.End R W := p.toLinearMap - 1
  have hd : ∀ v ∈ L, d v ∈ L := by
    intro v hv
    change p v - v ∈ L
    exact L.sub_mem (hp v hv) hv
  have hRestrict : d.restrict hd = p.toLinearMap.restrict hp - 1 := rfl
  unfold detOn
  apply det_of_nilpotent_difference
  obtain ⟨n, hn⟩ := hu
  refine ⟨n, ?_⟩
  rw [← hRestrict]
  exact Module.End.submodule_pow_eq_zero_of_pow_eq_zero rfl hn

end OMA.P_mo_438458

open OMA.P_mo_438458

theorem OMA.solution : type_of% @OMA.S_mo_438458.main := by
  intro k _ _ V _ _ G H embed hEmbed L _ _ γ N₁ N₂ M N₁k N₂k Mk
    h₁ h₂ hStab modulus hModulus ω hω f hSection φ₁ φ₂ g₁ g₂ _ _ _ μ₁ μ₂ μM _ _
  let : IsReduced (Adeles k) := adelesReduced k
  have hMod (n₁ : N₁) (n₂ : N₂) :
      modulus (detOn L (γ * embed (n₁.val, n₂.val) * γ⁻¹).val (hStab n₁ n₂)) = 1 := by
    have hU : Unipotent (γ * embed (n₁.val, n₂.val) * γ⁻¹).val := by
      change Unipotent (γ.val * (embed (n₁.val, n₂.val)).val * γ.val⁻¹)
      rw [hEmbed]
      exact unipotent_conj γ.val _ (unipotent_prod _ _ (h₁ n₁) (h₂ n₂))
    rw [detOn_unipotent L _ (hStab n₁ n₂) hU, hModulus]
  have hConst (n₁ : N₁) (n₂ : N₂) (x : H) :
      f (γ * embed (n₁.val, n₂.val) * x) = f (γ * x) := by
    have h := hSection (γ * embed (n₁.val, n₂.val) * γ⁻¹) (γ * x) (hStab n₁ n₂)
    rw [hMod n₁ n₂, hω, one_mul] at h
    simpa [mul_assoc] using h
  refine ⟨hMod, hConst, ?_⟩
  apply integral_congr_ae
  filter_upwards [] with m
  have hEval (n : LeftQuot N₁k × LeftQuot N₂k) :
      f (γ * embed (n.1.out.val, n.2.out.val) * embed m.out.val * embed (g₁, g₂)) =
      f (γ * embed m.out.val * embed (g₁, g₂)) := by
    simpa only [mul_assoc] using
      hConst n.1.out n.2.out (embed m.out.val * embed (g₁, g₂))
  simp_rw [hEval]
  rw [integral_const_mul, integral_prod_mul
    (fun n₁ : LeftQuot N₁k => φ₁ (n₁.out.val * m.out.val.1 * g₁))
    (fun n₂ : LeftQuot N₂k => φ₂ (n₂.out.val * m.out.val.2 * g₂))]
