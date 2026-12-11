import OMAStatements.S_mo_435770

open OMA.S_mo_435770
open Set Metric
open scoped ContinuousMap

namespace OMA.P_mo_435770

theorem circle_nontrivial : ¬ Subsingleton (FundamentalGroup Circle 1) := by
  intro h
  classical
  let G := AddSubgroup.zmultiples (2 * Real.pi)
  let cov := IsAddQuotientCoveringMap.toMultiplicative (f := (Circle.exp : ℝ → Circle))
    G Circle.isAddQuotientCoveringMap_exp
  let e : (Circle.exp : ℝ → Circle) ⁻¹' ({1} : Set Circle) := ⟨0, by simp⟩
  let F := cov.fundamentalGroupToMulOpposite e
  have hG : Subsingleton (Multiplicative G)ᵐᵒᵖ :=
    (cov.fundamentalGroupToMulOpposite_surjective e).subsingleton
  let a : G := ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩
  let b : G := 0
  have hab : MulOpposite.op (Multiplicative.ofAdd a) =
      MulOpposite.op (Multiplicative.ofAdd b) := hG.elim _ _
  have hab' : a = b := Multiplicative.ofAdd.injective (MulOpposite.op_injective hab)
  have hh : 2 * Real.pi = 0 := congrArg Subtype.val hab'
  linarith [Real.pi_pos]

theorem retract_fg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (hr : ∀ z, r (i z) = z) (x : X)
    (h : Subsingleton (FundamentalGroup Y (i x))) :
    Subsingleton (FundamentalGroup X x) := by
  constructor
  intro p q
  change Path.Homotopic.Quotient x x at p q
  have hpq : p.map i = q.map i := h.elim _ _
  have hmap (u : Path.Homotopic.Quotient x x) :
      ((u.map i).map r).cast (hr x).symm (hr x).symm = u := by
    rcases u with ⟨u⟩
    change Path.Homotopic.Quotient.mk (((u.map i.continuous).map r.continuous).cast (hr x).symm (hr x).symm) = Path.Homotopic.Quotient.mk u
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact hr (u t)
  rw [← hmap p, ← hmap q, hpq]

def outside : Set (ℂ × ℝ) := {p | 1 ≤ ‖p.1‖}

theorem unit_norm_scale (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖‖z‖⁻¹ • z‖ = 1 := by
  have hp : 0 < ‖z‖ := by linarith
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

theorem outside_pathConnected : IsPathConnected outside := by
  letI : PathConnectedSpace (Set.Ici (1 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ici 1).isPathConnected ⟨1, by simp⟩)
  let f : Circle × Set.Ici (1 : ℝ) × ℝ → ℂ × ℝ :=
    fun p => ((p.2.1 : ℝ) • (p.1 : ℂ), p.2.2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have heq : Set.range f = outside := by
    ext p
    constructor
    · rintro ⟨⟨z, r, t⟩, rfl⟩
      change 1 ≤ ‖(r : ℝ) • (z : ℂ)‖
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
      · exact r.2
      · exact le_trans zero_le_one r.2
    · intro hp
      change 1 ≤ ‖p.1‖ at hp
      have hn : 0 < ‖p.1‖ := by linarith
      let z : Circle := ⟨‖p.1‖⁻¹ • p.1, by
        exact mem_sphere_zero_iff_norm.mpr (unit_norm_scale p.1 hp)⟩
      refine ⟨⟨z, ⟨‖p.1‖, hp⟩, p.2⟩, Prod.ext ?_ rfl⟩
      change ‖p.1‖ • (‖p.1‖⁻¹ • p.1) = p.1
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← heq, ← Set.image_univ]
  exact isPathConnected_univ.image hf

end OMA.P_mo_435770

open OMA.P_mo_435770

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435770.main) := by
  intro h
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let e : E ≃ₜ ℂ × ℝ := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
    (E := E) (F := ℂ × ℝ) (by simp [E, Module.finrank_prod, Complex.finrank_real_complex])).toHomeomorph
  let S : Set (ℂ × ℝ) := Metric.ball (0 : ℂ) 1 ×ˢ (Set.univ : Set ℝ)
  let D : Set E := e ⁻¹' S
  have hopen : IsOpen D := e.continuous.isOpen_preimage _ (Metric.isOpen_ball.prod isOpen_univ)
  have homeo : Nonempty (D ≃ₜ Metric.ball (0 : E) 1) := by
    refine ⟨(e.sets (s := D) (t := S) rfl).trans ?_⟩
    exact (Homeomorph.Set.prod _ _).trans
      (((Homeomorph.unitBall (E := ℂ)).symm.prodCongr (Homeomorph.Set.univ ℝ)).trans
      (e.symm.trans (Homeomorph.unitBall (E := E))))
  have hC : Dᶜ = e ⁻¹' outside := by
    ext p
    simp [D, S, outside, Metric.mem_ball, dist_zero_right]
  have hpc : IsPathConnected Dᶜ := by
    rw [hC]
    exact e.isPathConnected_preimage.mpr outside_pathConnected
  let ec : (Dᶜ : Set E) ≃ₜ outside := e.sets hC
  let i₀ : C(Circle, outside) := ⟨fun z => ⟨((z : ℂ), 0), by
    change 1 ≤ ‖(z : ℂ)‖
    exact (Circle.norm_coe z).ge⟩, by fun_prop⟩
  let r₀ : C(outside, Circle) := ⟨fun p => ⟨‖p.1.1‖⁻¹ • p.1.1,
    mem_sphere_zero_iff_norm.mpr (unit_norm_scale _ p.2)⟩, by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (Continuous.inv₀ (continuous_norm.comp (continuous_fst.comp continuous_subtype_val)) ?_) (continuous_fst.comp continuous_subtype_val)
    intro p
    have hp : 1 ≤ ‖p.1.1‖ := p.2
    change ‖p.1.1‖ ≠ 0
    linarith⟩
  let i : C(Circle, (Dᶜ : Set E)) := ⟨ec.symm ∘ i₀, ec.symm.continuous.comp i₀.continuous⟩
  let r : C((Dᶜ : Set E), Circle) := ⟨r₀ ∘ ec, r₀.continuous.comp ec.continuous⟩
  have hr : ∀ z, r (i z) = z := by
    intro z
    change r₀ (ec (ec.symm (i₀ z))) = z
    rw [ec.apply_symm_apply]
    apply Circle.ext
    change ‖(z : ℂ)‖⁻¹ • (z : ℂ) = (z : ℂ)
    rw [Circle.norm_coe, inv_one, one_smul]
  exact circle_nontrivial (retract_fg i r hr 1 (h 3 (by decide) D hopen homeo hpc (i 1)))
