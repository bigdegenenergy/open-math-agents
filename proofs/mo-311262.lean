import OMAStatements.S_mo_311262
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Degree.Operations

open OMA.S_mo_311262
open scoped TensorProduct

namespace OMA.P_mo_311262

lemma semi_split {k M N : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {s t : k →+* k} [RingHomInvPair s t]
    [RingHomInvPair t s] (f : M →ₛₗ[s] N) (hf : Function.Injective f) :
    ∃ g : N →ₛₗ[t] M, Function.LeftInverse g f := by
  obtain ⟨Q, hQ⟩ := (LinearMap.range f).exists_isCompl
  let e := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap.comp ((LinearMap.range f).projectionOnto Q hQ), fun x => ?_⟩
  change e.symm ((LinearMap.range f).projectionOnto Q hQ (e x : N)) = x
  simp

variable {k R V : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]

lemma split (F : V →ₛₗ[frobenius k p] V) (hp : Function.Surjective (frobenius k p))
    (W : Submodule k V) (hW : IsCompl (LinearMap.ker F) W) :
    ∃ e : LinearMap.ker (frobTensor (R := R) p F) ≃ₗ[k]
        (LinearMap.ker F ⊗[k] R) × (W ⊗[k] alphaP k R p),
      ∀ x, e (baseChangeMap p F x) = (x, 0) := by
  let s := RingEquiv.ofBijective (frobenius k p) ⟨frobenius_inj k p, hp⟩
  letI : RingHomInvPair (frobenius k p) (s.symm : k →+* k) := RingHomInvPair.of_ringEquiv s
  letI : RingHomInvPair (s.symm : k →+* k) (frobenius k p) := RingHomInvPair.of_ringEquiv_symm s
  let G : R →ₛₗ[frobenius k p] R :=
    { toFun := frobenius R p, map_add' := map_add _, map_smul' := fun c r => by
        change (c • r) ^ p = (c ^ p) • r ^ p
        simp [Algebra.smul_def, mul_pow] }
  let K := LinearMap.ker F
  let A := alphaP k R p
  obtain ⟨Z, hZ⟩ := A.exists_isCompl
  have hGA : LinearMap.ker G = A := rfl
  let f := F.comp W.subtype
  let g := G.comp Z.subtype
  obtain ⟨f', hf'⟩ := semi_split f (LinearMap.ker_eq_bot.mp (by
    rw [LinearMap.ker_comp]
    exact le_antisymm (fun x hx => by
      simpa using (Subtype.ext (Submodule.disjoint_def.mp hW.disjoint _ hx x.property) : x = 0)) bot_le))
  obtain ⟨g', hg'⟩ := semi_split g (LinearMap.ker_eq_bot.mp (by
    rw [LinearMap.ker_comp, hGA]
    exact le_antisymm (fun x hx => by
      simpa using (Subtype.ext (Submodule.disjoint_def.mp hZ.disjoint _ hx x.property) : x = 0)) bot_le))
  have hi : Function.Injective (TensorProduct.map f g) := by
    have hf : f'.comp f = LinearMap.id := LinearMap.ext hf'
    have hg : g'.comp g = LinearMap.id := LinearMap.ext hg'
    apply Function.LeftInverse.injective (g := TensorProduct.map f' g')
    intro x
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hf, hg, TensorProduct.map_id]
    rfl
  let E := K.prodEquivOfIsCompl W hW
  let D := A.prodEquivOfIsCompl Z hZ
  let e := (TensorProduct.congr E.symm (LinearEquiv.refl k R)).trans
    ((TensorProduct.prodLeft k k K W R).trans
      ((LinearEquiv.refl k (K ⊗[k] R)).prodCongr
        ((TensorProduct.congr (LinearEquiv.refl k W) D.symm).trans
          (TensorProduct.prodRight k k W A Z))))
  have e_tmul (v : V) (r : R) : e (v ⊗ₜ[k] r) =
      ((E.symm v).1 ⊗ₜ[k] r, ((E.symm v).2 ⊗ₜ[k] (D.symm r).1,
        (E.symm v).2 ⊗ₜ[k] (D.symm r).2)) := by
    simp [e]
    generalize E.symm v = a
    rcases a with ⟨a₁, a₂⟩
    simp only [TensorProduct.prodLeft_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    generalize D.symm r = b
    rcases b with ⟨b₁, b₂⟩
    simp
  let proj : V ⊗[k] R →ₗ[k] W ⊗[k] Z :=
    (LinearMap.snd k (W ⊗[k] A) (W ⊗[k] Z)).comp
      ((LinearMap.snd k (K ⊗[k] R) ((W ⊗[k] A) × (W ⊗[k] Z))).comp e.toLinearMap)
  have hfac : frobTensor (R := R) p F = (TensorProduct.map f g).comp proj := by
    apply TensorProduct.ext'
    intro v r
    have hv := congrArg F (E.apply_symm_apply v)
    have hr := congrArg G (D.apply_symm_apply r)
    change F ((E.symm v).1.val + (E.symm v).2.val) = F v at hv
    change G ((D.symm r).1.val + (D.symm r).2.val) = G r at hr
    rw [map_add, LinearMap.mem_ker.mp (E.symm v).1.property, zero_add] at hv
    rw [map_add, LinearMap.mem_ker.mp (show (D.symm r).1.val ∈ LinearMap.ker G from
      (D.symm r).1.property), zero_add] at hr
    change F v ⊗ₜ[k] G r = TensorProduct.map f g (e (v ⊗ₜ[k] r)).2.2
    rw [e_tmul, TensorProduct.map_tmul]
    exact congrArg₂ (fun a b => a ⊗ₜ[k] b) hv.symm hr.symm
  have hz (x : V ⊗[k] R) : frobTensor p F x = 0 ↔ (e x).2.2 = 0 := by
    rw [hfac]
    change TensorProduct.map f g (e x).2.2 = 0 ↔ _
    rw [← map_zero (TensorProduct.map f g), hi.eq_iff]
  let L : LinearMap.ker (frobTensor (R := R) p F) →ₗ[k] (K ⊗[k] R) × (W ⊗[k] A) :=
    { toFun := fun x => ((e x.val).1, (e x.val).2.1)
      map_add' := by intro x y; change _ = _; simp
      map_smul' := by intro c x; change _ = _; simp }
  have hL : Function.Bijective L := by
    constructor
    · intro x y h
      have hx := (hz x.val).mp (LinearMap.mem_ker.mp x.property)
      have hy := (hz y.val).mp (LinearMap.mem_ker.mp y.property)
      have h₁ : (e x.val).1 = (e y.val).1 :=
        congrArg (fun u : (K ⊗[k] R) × (W ⊗[k] A) => u.1) h
      have h₂ : (e x.val).2.1 = (e y.val).2.1 :=
        congrArg (fun u : (K ⊗[k] R) × (W ⊗[k] A) => u.2) h
      exact Subtype.ext (e.injective (Prod.ext h₁ (Prod.ext h₂ (hx.trans hy.symm))))
    · intro y
      refine ⟨⟨e.symm (y.1, y.2, 0), (hz _).mpr (by simp)⟩, ?_⟩
      change ((e (e.symm (y.1, y.2, 0))).1, (e (e.symm (y.1, y.2, 0))).2.1) = y
      simp
  refine ⟨LinearEquiv.ofBijective L hL, fun x => ?_⟩
  have hbase : L.comp (baseChangeMap p F) = LinearMap.inl k (K ⊗[k] R) (W ⊗[k] A) := by
    apply TensorProduct.ext'
    intro v r
    change ((e (v.val ⊗ₜ[k] r)).1, (e (v.val ⊗ₜ[k] r)).2.1) = (v ⊗ₜ[k] r, 0)
    simp [e_tmul, E]
  exact LinearMap.congr_fun hbase x

lemma bij_iff (F : V →ₛₗ[frobenius k p] V) (hp : Function.Surjective (frobenius k p)) :
    Function.Bijective (baseChangeMap (R := R) p F) ↔ F = 0 ∨ alphaP k R p = ⊥ := by
  obtain ⟨W, hW⟩ := (LinearMap.ker F).exists_isCompl
  obtain ⟨e, he⟩ := split (R := R) p F hp W hW
  have hw : W = ⊥ ↔ F = 0 := by
    constructor
    · intro h
      have hk : LinearMap.ker F = ⊤ := by simpa [h] using hW.sup_eq_top
      exact LinearMap.ker_eq_top.mp hk
    · intro h
      have hd := hW.inf_eq_bot
      simpa [h] using hd
  have hb : Function.Bijective (baseChangeMap (R := R) p F) ↔ Subsingleton (W ⊗[k] alphaP k R p) := by
    constructor
    · intro h
      apply subsingleton_iff_forall_eq 0 |>.2
      intro y
      obtain ⟨x, hx⟩ := h.surjective (e.symm (0, y))
      exact (congrArg Prod.snd ((he x).symm.trans ((congrArg e hx).trans (e.apply_symm_apply _)))).symm
    · intro h
      refine ⟨fun x y hxy => congrArg Prod.fst ((he x).symm.trans ((congrArg e hxy).trans (he y))),
        fun y => ⟨(e y).1, e.injective ?_⟩⟩
      exact (he _).trans (Prod.ext rfl (Subsingleton.elim _ _))
  rw [hb, ← hw]
  by_cases h : W = ⊥
  · letI := Submodule.subsingleton_iff_eq_bot.mpr h
    simp [h]
    infer_instance
  · letI := Submodule.nontrivial_iff_ne_bot.mpr h
    simp [h, Submodule.subsingleton_iff_eq_bot]

lemma alpha_iff : alphaP k R p = ⊥ ↔ Function.Injective (frobenius R p) := by
  rw [injective_iff_map_eq_zero (frobenius R p)]
  constructor
  · intro h x hx
    have hm : x ∈ alphaP k R p := hx
    simpa [h] using hm
  · intro h
    refine le_antisymm (fun x hx => ?_) bot_le
    simpa using h x hx

end OMA.P_mo_311262

open OMA.P_mo_311262

theorem OMA.solution : type_of% @OMA.S_mo_311262.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k R V _ _ _ _ _ p _ _ _ F hp
    obtain ⟨W, hW⟩ := (LinearMap.ker F).exists_isCompl
    obtain ⟨e, he⟩ := split (R := R) p F hp W hW
    exact ⟨fun x y h => congrArg Prod.fst ((he x).symm.trans ((congrArg e h).trans (he y))),
      fun W hW => ⟨(split (R := R) p F hp W hW).choose⟩⟩
  · intro k R V _ _ _ _ _ p _ _ _ F hp
    exact bij_iff (R := R) p F hp
  · intro k R V _ _ _ _ _ p _ _ _ F hp
    rw [bij_iff p F hp, alpha_iff (k := k)]
    unfold Function.Bijective
    tauto
  · intro k _ p hp _
    constructor
    · refine ⟨Polynomial k, inferInstance, inferInstance, inferInstance,
        (alpha_iff (k := k) p).mpr (frobenius_inj _ _), ?_⟩
      intro h
      obtain ⟨f, hf⟩ := h Polynomial.X
      change f ^ p = Polynomial.X at hf
      have hd := congrArg Polynomial.natDegree hf
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hd
      have hdiv : p ∣ 1 := ⟨f.natDegree, hd.symm⟩
      exact hp.out.ne_one (Nat.dvd_one.mp hdiv)
    · let R := DualNumber k
      letI : CharP R p := (Algebra.charP_iff (K := k) (L := R) p).mp inferInstance
      have he : (DualNumber.eps : R) ≠ 0 := by
        intro h
        have := congrArg TrivSqZeroExt.snd h
        exact one_ne_zero (show (1 : k) = 0 from this)
      have hpzero : (DualNumber.eps : R) ^ p = 0 :=
        pow_eq_zero_of_le hp.out.two_le DualNumber.eps_pow_two
      refine ⟨R, inferInstance, inferInstance, inferInstance,
        ?_, ?_⟩
      · intro h
        have hm : (DualNumber.eps : R) ∈ alphaP k R p := hpzero
        exact he (by simpa [h] using hm)
      · intro h
        let F : k →ₛₗ[frobenius k p] k :=
          { toFun := frobenius k p, map_add' := map_add _, map_smul' := map_mul _ }
        have hk : LinearMap.ker F = ⊥ := LinearMap.ker_eq_bot.mpr (frobenius_inj k p)
        letI := Submodule.subsingleton_iff_eq_bot.mpr hk
        let z : LinearMap.ker (frobTensor (R := R) p F) :=
          ⟨(1 : k) ⊗ₜ[k] (DualNumber.eps : R), by
            change frobTensor p F _ = 0
            simp [frobTensor, hpzero]⟩
        obtain ⟨x, hx⟩ := h.surjective z
        have hx0 : x = 0 := Subsingleton.elim _ _
        rw [hx0, map_zero] at hx
        have hh := congrArg (fun y : LinearMap.ker (frobTensor (R := R) p F) =>
          TensorProduct.lid k R y.val) hx
        exact he (by simpa [z] using hh.symm)
