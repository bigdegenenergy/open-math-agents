import OMAStatements.S_mo_415632
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open OMA.S_mo_415632
open Polynomial

namespace OMA.P_mo_415632

variable {R : Type} [CommRing R] [IsDomain R] (I : Ideal R)

lemma cross (f : Module.Dual R I) (x y : I) :
    (x : R) * f y = (y : R) * f x := by
  have h : (x : R) • y = (y : R) • x := by
    apply Subtype.ext
    exact mul_comm _ _
  simpa only [map_smul, smul_eq_mul] using congrArg f h

lemma dual_bijective (p q : I) (hp : Prime (p : R)) (hq : ¬ (p : R) ∣ (q : R)) :
    Function.Bijective (LinearMap.toSpanSingleton R _ I.subtype :
      R →ₗ[R] Module.Dual R I) := by
  constructor
  · intro a b hab
    apply mul_right_cancel₀ hp.ne_zero
    exact congrArg (fun f : Module.Dual R I => f p) hab
  · intro f
    have hd : (p : R) ∣ (q : R) * f p := ⟨f q, (cross I f p q).symm⟩
    obtain ⟨a, ha⟩ := (hp.dvd_mul.mp hd).resolve_left hq
    refine ⟨a, LinearMap.ext fun x => ?_⟩
    change a * (x : R) = f x
    apply mul_left_cancel₀ hp.ne_zero
    calc
      (p : R) * (a * (x : R)) = (x : R) * ((p : R) * a) := by ac_rfl
      _ = (x : R) * f p := by rw [ha]
      _ = (p : R) * f x := (cross I f p x).symm

abbrev A := Polynomial (Polynomial ℚ)
noncomputable abbrev p : A := X
noncomputable abbrev q : A := C (X : Polynomial ℚ)
noncomputable abbrev J : Ideal A := Ideal.span ({p, q} : Set A)

lemma p_mem : p ∈ J := Ideal.subset_span (by simp)
lemma q_mem : q ∈ J := Ideal.subset_span (by simp)
lemma q_not_dvd : ¬ p ∣ q := by
  simp [Polynomial.X_dvd_iff, p, q]

lemma one_not_mem : (1 : A) ∉ J := by
  intro h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
  let ev : A →+* ℚ := (Polynomial.constantCoeff : Polynomial ℚ →+* ℚ).comp
    (Polynomial.constantCoeff : A →+* Polynomial ℚ)
  have hp : ev p = 0 := by simp [ev, p]
  have hq : ev q = 0 := by simp [ev, q]
  have he := congrArg ev hab
  simpa only [map_add, map_mul, map_one, hp, hq, mul_zero, add_zero, zero_ne_one] using he

end OMA.P_mo_415632

open OMA.P_mo_415632

theorem OMA.solution : type_of% @OMA.S_mo_415632.main := by
  classical
  let mult : A →ₗ[A] Module.Dual A J := LinearMap.toSpanSingleton A _ J.subtype
  have hb : Function.Bijective mult :=
    dual_bijective J ⟨p, p_mem⟩ ⟨q, q_mem⟩ Polynomial.prime_X q_not_dvd
  let e : A ≃ₗ[A] Module.Dual A J := LinearEquiv.ofBijective mult hb
  let dd : Module.Dual A (Module.Dual A J) ≃ₗ[A] A :=
    e.dualMap.trans (LinearMap.ringLmapEquivSelf A A A)
  refine ⟨A, inferInstance, inferInstance, inferInstance, J, inferInstance, inferInstance,
    ?_, inferInstance, ⟨e.symm.trans ((LinearMap.ringLmapEquivSelf A A A).symm.trans dd.dualMap)⟩, ⟨?_⟩⟩
  · exact Module.Finite.of_fg (Submodule.fg_span ((Set.finite_singleton q).insert p))
  · intro g
    let f := g.trans dd
    obtain ⟨a, ha⟩ := hb.surjective f.toLinearMap
    let x : J := f.symm 1
    have h : a * (x : A) = 1 := calc
      a * (x : A) = mult a x := rfl
      _ = f x := congrArg (fun k : Module.Dual A J => k x) ha
      _ = 1 := f.apply_symm_apply 1
    exact one_not_mem (h ▸ J.mul_mem_left a x.property)
