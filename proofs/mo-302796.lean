import OMAStatements.S_mo_302796
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas

open OMA.S_mo_302796
open Filter Topology Module

namespace OMA.P_mo_302796

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma extend_apply (p : Cov E) (r : ℝ) (v : E × ℝ) :
    extendCov p r v = p v.1 + r * v.2 := by
  simp [extendCov, smul_eq_mul]

lemma restrict_apply (p : Cov (E × ℝ)) (x : E) : restrictCov p x = p (x, 0) := rfl

lemma extend_restrict (p : Cov (E × ℝ)) : extendCov (restrictCov p) (p (0, 1)) = p := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, t⟩
  rw [extend_apply, restrict_apply]
  have h : (x, t) = (x, 0) + t • ((0, 1) : E × ℝ) := by simp
  conv_rhs => rw [h, map_add, map_smul]
  exact congrArg (p (x, 0) + ·) (mul_comm _ _)

lemma liouville_deriv (j w : Jet E) :
    HasFDerivAt (fun y => liouville y w)
      ((ContinuousLinearMap.apply ℝ ℝ w.1).comp
        ((ContinuousLinearMap.fst ℝ (Cov E) ℝ).comp
          (ContinuousLinearMap.snd ℝ E (Cov E × ℝ)))) j :=
  ((ContinuousLinearMap.apply ℝ ℝ w.1).comp
    ((ContinuousLinearMap.fst ℝ (Cov E) ℝ).comp
      (ContinuousLinearMap.snd ℝ E (Cov E × ℝ)))).hasFDerivAt

lemma contact_exterior (j v w : Jet E) :
    exterior contact j v w = w.2.1 v.1 - v.2.1 w.1 := by
  unfold exterior contact
  rw [((liouville_deriv j w).const_sub w.2.2).fderiv,
    ((liouville_deriv j v).const_sub v.2.2).fderiv]
  change -(v.2.1 w.1) - -(w.2.1 v.1) = _
  ring

end OMA.P_mo_302796

open OMA.P_mo_302796

theorem OMA.solution : type_of% @OMA.S_mo_302796.main := by
  classical
  intro E _ _ _
  let e : Cov (E × ℝ) ≃ₗ[ℝ] Cov E × ℝ :=
    { toFun := fun p => (restrictCov p, p (0, 1))
      invFun := fun q => extendCov q.1 q.2
      left_inv := extend_restrict
      right_inv := by
        intro ⟨p, r⟩
        apply Prod.ext
        · ext x
          simp [restrict_apply, extend_apply]
        · simp [extend_apply]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨⟨e, fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, t⟩, p⟩
    constructor
    · intro ht
      change t = 0 at ht
      subst t
      refine ⟨(x, e p), ?_, ?_⟩
      · exact congrArg (fun q => ((x, 0), q)) (e.symm_apply_apply p)
      · rintro ⟨y, q⟩ h
        apply Prod.ext
        · exact congrArg (fun a : Cot E => a.1.1) h
        · apply e.symm.injective
          change e.symm q = e.symm (e p)
          rw [e.symm_apply_apply]
          exact congrArg (fun a : Cot E => a.2) h
    · rintro ⟨j, hj, _⟩
      exact (congrArg (fun a : Cot E => a.1.2) hj).symm
  · intro L
    let n : Cot E := ((0, 1), 0)
    constructor
    · intro h
      refine ⟨L n, ?_, ?_⟩
      · intro v
        have hd : (v - v.1.2 • n).1.2 = 0 := by
          change v.1.2 - v.1.2 * 1 = 0
          ring
        have he := h _ hd
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
        exact he.trans (mul_comm _ _)
      · intro c hc
        simpa [n] using (hc n).symm
    · rintro ⟨c, hc, _⟩ v hv
      rw [hc, hv, mul_zero]
  · intro g hg k
    constructor
    · intro h
      apply hg
      simpa using h ((0, 0), k) rfl
    · rintro rfl v hv
      simp [hv]
  · intro F x hF hnon hx hsurj
    let P := (ContinuousLinearMap.snd ℝ E ℝ).comp
      (ContinuousLinearMap.fst ℝ (E × ℝ) (Cov (E × ℝ)))
    have hm : IsLocalMin (fun y => P (F y)) x := by
      change ∀ᶠ y in 𝓝 x, P (F x) ≤ P (F y)
      change ∀ᶠ y in 𝓝 x, (F x).1.2 ≤ (F y).1.2
      rwa [hx]
    have hh := hm.hasFDerivAt_eq_zero (P.hasFDerivAt.comp x hF.hasFDerivAt)
    obtain ⟨v, hv⟩ := hsurj ((0, 1), 0)
    have hz := DFunLike.congr_fun hh v
    change P (fderiv ℝ F x v) = 0 at hz
    rw [hv] at hz
    exact one_ne_zero hz
  · intro j
    refine ⟨?_, ?_, ?_, by simp [contact, liouville]⟩
    · intro v
      simp [includeJet, extend_apply, liouville]
    · intro v w
      refine ⟨contact_exterior j v w, ?_⟩
      rw [contact_exterior]
      unfold exterior
      rw [(liouville_deriv j w).fderiv, (liouville_deriv j v).fderiv]
      change v.2.1 w.1 - w.2.1 v.1 = -(w.2.1 v.1 - v.2.1 w.1)
      ring
    · intro v
      simp only [contact_exterior]
      constructor
      · intro h
        refine ⟨SeparatingDual.eq_zero_of_forall_dual_eq_zero (fun p : Cov E => ?_), ?_⟩
        · simpa using h (0, p, 0)
        · ext x
          simpa using h (x, 0, 0)
      · rintro ⟨hx, hp⟩ w
        simp [hx, hp]
  · intro W _ _ Ω _ i hi h
    let C : Dual ℝ (E × ℝ) ≃ₗ[ℝ] Cov (E × ℝ) := LinearMap.toContinuousLinearMap
    let f := C.toLinearMap.comp (i.dualMap.comp Ω.toLinearMap)
    have hf : Function.Surjective f :=
      C.surjective.comp ((LinearMap.dualMap_surjective_of_injective hi).comp Ω.surjective)
    have hk : ∀ w, f w = 0 ↔ w ∈ LinearMap.range i := fun w =>
      ⟨fun hw => (h w).mp fun v => DFunLike.congr_fun hw v,
        fun hw => ContinuousLinearMap.ext fun v => (h w).mpr hw v⟩
    let g := (LinearMap.range i).liftQ f (fun w hw => (hk w).mpr hw)
    have hg : Function.Injective g := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ w =>
        intro hw
        exact (Submodule.mem_bot ℝ).mpr ((Submodule.Quotient.mk_eq_zero _).mpr
          ((hk w).mp hw))
    refine ⟨LinearEquiv.ofBijective g ⟨hg, ?_⟩, fun w v => rfl⟩
    intro p
    obtain ⟨w, hw⟩ := hf p
    exact ⟨Submodule.Quotient.mk w, hw⟩
