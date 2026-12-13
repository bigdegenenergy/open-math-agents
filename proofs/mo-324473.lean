import OMAStatements.S_mo_324473
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_324473
open scoped TensorProduct

namespace OMA.P_mo_324473

variable {R G A B : Type} [CommRing R] [Ring G] [Algebra R G]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

def coeff (t : G ⊗[R] A) : (A →ₗ[R] R) →ₗ[R] G :=
  (TensorProduct.rid R G).toLinearMap.comp
    ((LinearMap.applyₗ t).comp (LinearMap.lTensorHom G))

@[simp] lemma coeff_tmul (g : G) (a : A) (f : A →ₗ[R] R) :
    coeff (g ⊗ₜ[R] a) f = f a • g := rfl

lemma eps_coeff (ε : G →ₐ[R] R) (t : G ⊗[R] A) (f : A →ₗ[R] R) :
    ε (coeff t f) = f (TensorProduct.lid R A (ε.toLinearMap.rTensor A t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [coeff]
  | tmul g a => simp [mul_comm]
  | add t u ht hu => simpa [coeff, map_add] using congrArg₂ (· + ·) ht hu

def dualBack (t : A ⊗[R] B) : (A →ₗ[R] R) →ₗ[R] B :=
  (TensorProduct.lid R B).toLinearMap.comp
    ((LinearMap.applyₗ t).comp (LinearMap.rTensorHom B))

@[simp] lemma dualBack_tmul (a : A) (b : B) (f : A →ₗ[R] R) :
    dualBack (a ⊗ₜ[R] b) f = f a • b := rfl

def dualEquiv (ev : B ⊗[R] A →ₗ[R] R) (coev : R →ₗ[R] A ⊗[R] B)
    (h : IsDualPair R A B ev coev) : B ≃ₗ[R] (A →ₗ[R] R) := by
  let E := TensorProduct.lcurry (RingHom.id R) B A R ev
  let D := dualBack (coev 1)
  refine LinearEquiv.ofLinearMap E D (LinearMap.ext fun f => ?_) (LinearMap.ext fun b => ?_)
  · ext a
    change E (D f) a = f a
    have ha := DFunLike.congr_fun h.2 a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
      LinearMap.rTensor_tmul, LinearMap.id_apply] at ha
    conv_rhs => rw [← ha]
    dsimp only [D]
    generalize coev 1 = t
    induction t using TensorProduct.induction_on with
    | zero => simp [D, dualBack]
    | tmul x y => simp [D, E, mul_comm]
    | add x y hx hy => simpa [dualBack, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy
  · change D (E b) = b
    have hb := DFunLike.congr_fun h.1 b
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      LinearMap.lTensor_tmul, LinearMap.id_apply] at hb
    conv_rhs => rw [← hb]
    dsimp only [D]
    generalize coev 1 = t
    induction t using TensorProduct.induction_on with
    | zero => simp [D, dualBack]
    | tmul x y => simp [D, E]
    | add x y hx hy => simpa [dualBack, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy

lemma antipode_calc (ε : G →ₐ[R] R) (Δ : G →ₗ[R] G ⊗[R] G) (χ : G →ₗ[R] G)
    (h : IsHopfAntipode R G ε Δ χ) (f : A →ₗ[R] R) (t : G ⊗[R] A)
    (q : G ⊗[R] A →ₗ[R] G) (hq : ∀ g a, q (g ⊗ₜ[R] a) = f a • χ g) :
    mulLin R G (q.lTensor G ((TensorProduct.assoc R G G A).toLinearMap (Δ.rTensor A t))) =
      f (TensorProduct.lid R A (ε.toLinearMap.rTensor A t)) • (1 : G) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa [map_add, add_smul] using congrArg₂ (· + ·) hx hy
  | tmul g a =>
    have step (u : G ⊗[R] G) :
        mulLin R G (q.lTensor G (TensorProduct.assoc R G G A (u ⊗ₜ[R] a))) =
          f a • mulLin R G (χ.lTensor G u) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [hq, mulLin, TensorProduct.tmul_smul]
      | add x y hx hy =>
        simpa [TensorProduct.add_tmul, map_add, smul_add] using congrArg₂ (· + ·) hx hy
    simpa [step, h.1, smul_smul, mul_comm]

end OMA.P_mo_324473

open OMA.P_mo_324473

theorem OMA.solution : type_of% @OMA.S_mo_324473.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R G A _ _ _ _ _ ε Δ χ ρ k e φ hχ hc ha he
    let d : (A →ₗ[R] R) →ₗ[R] G ⊗[R] (A →ₗ[R] R) :=
      ∑ i, ((TensorProduct.mk R G (A →ₗ[R] R)).flip (φ i)).comp (χ.comp (coeff (ρ (e i))))
    have hd (f : A →ₗ[R] R) : d f = ∑ i, χ (coeff (ρ (e i)) f) ⊗ₜ[R] φ i := by
      simp only [d, LinearMap.sum_apply, LinearMap.comp_apply] <;> rfl
    have hf (f : A →ₗ[R] R) (a : A) : ∑ i, f (e i) * φ i a = f a := by
      simpa [map_sum, mul_comm] using congrArg f (he a)
    unfold IsComoduleCounit at hc
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · intro f
      rw [hd]
      ext a
      simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
        hχ.2, eps_coeff, hc, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      simpa [mul_comm] using hf f a
    · intro f a
      let q : G ⊗[R] A →ₗ[R] G :=
        χ.comp ((TensorProduct.rid R G).toLinearMap.comp (f.lTensor G))
      have hq (g : G) (x : A) : q (g ⊗ₜ[R] x) = f x • χ g := by simp [q]
      have hp (t : G ⊗[R] A) :
          evalPairΓ R G A (d f) t = mulLin R G ((q.comp ρ).lTensor G t) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simpa [map_add] using congrArg₂ (· + ·) hx hy
        | tmul g x =>
          have hh (i : Fin k) : q (ρ (e i)) = χ (coeff (ρ (e i)) f) := rfl
          have hx : q (ρ x) = ∑ i, φ i x • q (ρ (e i)) := by
            simpa [map_sum] using (congrArg (q.comp ρ) (he x)).symm
          simp [hd, evalPairΓ, evalPairAt, mulLin, hx, hh, Finset.mul_sum,
            Algebra.mul_smul_comm, LinearMap.sum_apply]
      rw [hp]
      have hl (t : G ⊗[R] A) : (q.comp ρ).lTensor G t = q.lTensor G (ρ.lTensor G t) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul g x => simp
        | add x y hx hy => simp [hx, hy]
      rw [hl, ← ha a]
      simpa only [hc] using antipode_calc ε Δ χ hχ f (ρ a) q hq
    · ext f a
      simpa [leftTriangle, coevLin, evalLin, TensorProduct.tmul_sum, map_sum,
        LinearMap.sum_apply] using hf f a
    · ext a
      simpa [rightTriangle, coevLin, evalLin, TensorProduct.sum_tmul, map_sum] using he a
  · intro R A B₁ B₂ _ _ _ _ _ _ _ ev₁ coev₁ ev₂ coev₂ h₁ h₂
    exact ⟨(dualEquiv ev₁ coev₁ h₁).trans (dualEquiv ev₂ coev₂ h₂).symm⟩
  · intro M _ p hp h f
    ext x
    have hh := congrArg f (h x)
    simp only [map_smul, map_zero, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by omega)
  · intro p hp
    refine ⟨LinearMap.id, fun h he => ?_⟩
    have hh : (1 : ℤ) = (p : ℤ) * h 1 := DFunLike.congr_fun he 1
    have hd : (p : ℤ) ∣ 1 := ⟨h 1, hh⟩
    have hb := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
    omega
