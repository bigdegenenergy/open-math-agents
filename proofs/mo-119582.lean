import OMAStatements.S_mo_119582
import Mathlib.Tactic

open OMA.S_mo_119582

namespace OMA.P_mo_119582

noncomputable def half : ℂ := ((1 / 2 : ℝ) : ℂ)

lemma one_mem : (1 : ℂ) ∈ gaussianLattice :=
  AddSubgroup.subset_closure (by simp)

lemma half_not_mem : half ∉ gaussianLattice := by
  let S := (AddSubgroup.zmultiples (1 : ℝ)).comap Complex.reAddGroupHom
  have hS : gaussianLattice ≤ S := by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp [Complex.reAddGroupHom]⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨0, by simp [Complex.reAddGroupHom]⟩
  intro h
  rcases AddSubgroup.mem_zmultiples_iff.mp (hS h) with ⟨n, hn⟩
  change n • (1 : ℝ) = (1 / 2 : ℝ) at hn
  rw [zsmul_one] at hn
  have hn' : n * 2 = 1 := by exact_mod_cast (show (n : ℝ) * 2 = 1 by linarith)
  omega

noncomputable def phi : AffineAutA where
  linear := (LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.neg ℂ (M := ℂ))
  preserves_lattice := by
    intro v
    change (v.1 ∈ gaussianLattice ∧ v.2 ∈ gaussianLattice) ↔
      (v.1 ∈ gaussianLattice ∧ -v.2 ∈ gaussianLattice)
    simp
  trans := (half, half)

noncomputable def f (z : ℂ × ℂ) : ℂ × ℂ := (z.1 + half, -z.2 + half)

lemma twice_half : half + half = 1 := by
  unfold half
  norm_num [← Complex.ofReal_add]

lemma comm (p : AbelianSurface) : phi.toFun (-p) = -phi.toFun p := by
  induction p using Quotient.inductionOn' with
  | _ z =>
    change (QuotientAddGroup.mk (f (-z)) : AbelianSurface) = QuotientAddGroup.mk (-f z)
    symm
    rw [QuotientAddGroup.eq]
    have h : -(-f z) + f (-z) = (1, 1) := by
      rw [neg_neg]
      apply Prod.ext
      · change z.1 + half + (-z.1 + half) = 1
        linear_combination twice_half
      · change -z.2 + half + (-(-z.2) + half) = 1
        linear_combination twice_half
    rw [h]
    exact ⟨one_mem, one_mem⟩

lemma inv (p : AbelianSurface) : phi.toFun (phi.toFun p) = p := by
  induction p using Quotient.inductionOn' with
  | _ z =>
    change (QuotientAddGroup.mk (f (f z)) : AbelianSurface) = QuotientAddGroup.mk z
    symm
    rw [QuotientAddGroup.eq]
    have h : -z + f (f z) = (1, 0) := by
      apply Prod.ext
      · change -z.1 + (z.1 + half + half) = 1
        linear_combination twice_half
      · change -z.2 + (-(-z.2 + half) + half) = 0
        ring
    rw [h]
    exact ⟨one_mem, gaussianLattice.zero_mem⟩

lemma no_fixed (p : AbelianSurface) : phi.toFun p ≠ p ∧ phi.toFun p ≠ -p := by
  induction p using Quotient.inductionOn' with
  | _ z =>
    change ((QuotientAddGroup.mk (f z) : AbelianSurface) ≠ QuotientAddGroup.mk z) ∧
      ((QuotientAddGroup.mk (f z) : AbelianSurface) ≠ QuotientAddGroup.mk (-z))
    constructor
    · intro h
      have hm : -z + f z ∈ abelianLattice := QuotientAddGroup.eq.mp h.symm
      have hz : -z.1 + (z.1 + half) ∈ gaussianLattice := hm.1
      exact half_not_mem (by simpa using hz)
    · intro h
      have hm : -(-z) + f z ∈ abelianLattice := QuotientAddGroup.eq.mp h.symm
      have hz : -(-z.2) + (-z.2 + half) ∈ gaussianLattice := hm.2
      exact half_not_mem (by simpa using hz)

lemma proj_inv (l : Projectivization ℂ (ℂ × ℂ)) :
    Projectivization.map phi.linear.toLinearMap phi.linear.injective
      (Projectivization.map phi.linear.toLinearMap phi.linear.injective l) = l := by
  induction l using Projectivization.ind with
  | h v hv =>
    simp only [Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    rw [one_smul]
    change v = (v.1, -(-v.2))
    simp

end OMA.P_mo_119582

open OMA.P_mo_119582

theorem OMA.solution : type_of% @OMA.S_mo_119582.main := by
  refine ⟨phi, comm, inv, ?_, ?_, ?_⟩
  · rintro (q | ⟨p, l⟩)
    · induction q using Quotient.inductionOn with
      | _ z =>
        apply congrArg Sum.inl
        apply Quotient.sound
        exact Or.inl (inv z.1)
    · apply congrArg Sum.inr
      exact Prod.ext (Subtype.ext (inv p.1)) (proj_inv l)
  · rintro (q | ⟨p, l⟩) he
    · induction q using Quotient.inductionOn with
      | _ z =>
        have h := Quotient.exact (Sum.inl.inj he)
        change phi.toFun z.1 = z.1 ∨ phi.toFun z.1 = -z.1 at h
        exact h.elim (no_fixed z.1).1 (no_fixed z.1).2
    · exact (no_fixed p.1).1 (congrArg (fun a => a.1.1) (Sum.inr.inj he))
  · change (LinearMap.prodMap (LinearEquiv.refl ℂ ℂ).toLinearMap
      (LinearEquiv.neg ℂ (M := ℂ)).toLinearMap).det = -1
    rw [LinearMap.det_prodMap]
    simp
