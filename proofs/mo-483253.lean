import OMAStatements.S_mo_483253
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection

open OMA.S_mo_483253

namespace OMA.P_mo_483253

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

noncomputable def transpose (P : X →L[ℝ] X) : StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
  (ContinuousLinearMap.compL ℝ X X ℝ).flip P

lemma transpose_apply (P : X →L[ℝ] X) (f : StrongDual ℝ X) (x : X) :
    transpose P f x = f (P x) := rfl

lemma finite_range_of_transpose (P : X →L[ℝ] X)
    (hp : ∀ x, P (P x) = P x)
    [FiniteDimensional ℝ (LinearMap.range (transpose P).toLinearMap)] :
    FiniteDimensional ℝ (LinearMap.range P.toLinearMap) := by
  let A := LinearMap.range P.toLinearMap
  let B := LinearMap.range (transpose P).toLinearMap
  letI : FiniteDimensional ℝ B := ‹FiniteDimensional ℝ (LinearMap.range (transpose P).toLinearMap)›
  letI : FiniteDimensional ℝ (Module.Dual ℝ B) := by
    with_unfolding_all exact Subspace.instModuleDualFiniteDimensional (K := ℝ) (V := ↥B)
  let T : A →ₗ[ℝ] Module.Dual ℝ B :=
    { toFun := fun x =>
        { toFun := fun f => (f : StrongDual ℝ X) x
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      map_add' := by intros; ext f; exact map_add (f : StrongDual ℝ X) _ _
      map_smul' := by intros; ext f; exact map_smul (f : StrongDual ℝ X) _ _ }
  apply FiniteDimensional.of_injective T
  intro x y h
  have fixed (z : A) : P z = (z : X) := by
    obtain ⟨w, hw⟩ := z.property
    change P w = (z : X) at hw
    rw [← hw, hp]
  apply Subtype.ext
  apply (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).injective
  ext f
  let g : B := ⟨transpose P f, ⟨f, rfl⟩⟩
  have he := congrArg (fun l : Module.Dual ℝ B => l g) h
  change transpose P f x = transpose P f y at he
  change f x = f y
  simpa only [transpose_apply, fixed] using he

lemma ker_eq_range_complement (P : X →L[ℝ] X) (h : IsIdempotentElem P.toLinearMap) :
    LinearMap.ker P.toLinearMap =
      LinearMap.range (ContinuousLinearMap.id ℝ X - P).toLinearMap :=
  LinearMap.IsIdempotentElem.ker_eq_range h

lemma dual_decomposable (h : Decomposable X) : Decomposable (StrongDual ℝ X) := by
  obtain ⟨P, hP, hr, hk⟩ := h
  have hp (x : X) : P (P x) = P x :=
    congrArg (fun L : X →L[ℝ] X => L x) hP
  have hp' : IsIdempotentElem P.toLinearMap := LinearMap.ext hp
  let Q := transpose P
  have hq (f : StrongDual ℝ X) : Q (Q f) = Q f := by
    ext x
    change transpose P (transpose P f) x = transpose P f x
    simp only [transpose_apply, hp]
  have hq' : IsIdempotentElem Q.toLinearMap := LinearMap.ext hq
  refine ⟨Q, ContinuousLinearMap.ext hq, fun hf => hr (finite_range_of_transpose P hp), ?_⟩
  intro hf
  let C := ContinuousLinearMap.id ℝ X - P
  have hc (x : X) : C (C x) = C x :=
    DFunLike.congr_fun hp'.one_sub x
  have eq : transpose C = ContinuousLinearMap.id ℝ (StrongDual ℝ X) - Q := by
    ext f x
    change f (x - P x) = f x - f (P x)
    exact map_sub f _ _
  have hfc : FiniteDimensional ℝ (LinearMap.range (transpose C).toLinearMap) := by
    rw [eq]
    rwa [← ker_eq_range_complement Q hq']
  apply hk
  rw [ker_eq_range_complement P hp']
  exact finite_range_of_transpose C hc

lemma finite_range_of_intertwine (e : X ≃L[ℝ] Y)
    (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y) (h : ∀ x, e (P x) = Q (e x))
    [FiniteDimensional ℝ (LinearMap.range Q.toLinearMap)] :
    FiniteDimensional ℝ (LinearMap.range P.toLinearMap) := by
  let T := (e.toLinearEquiv.toLinearMap.comp (LinearMap.range P.toLinearMap).subtype).codRestrict
    (LinearMap.range Q.toLinearMap) (by
      intro z
      obtain ⟨x, hx⟩ := z.property
      exact ⟨e x, (h x).symm.trans (congrArg e hx)⟩)
  exact FiniteDimensional.of_injective T
    (fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab)))

lemma transport (e : X ≃L[ℝ] Y) (h : Decomposable X) : Decomposable Y := by
  obtain ⟨P, hP, hr, hk⟩ := h
  let Q := e.toContinuousLinearMap.comp (P.comp e.symm.toContinuousLinearMap)
  have hPQ (x : X) : e (P x) = Q (e x) := by
    change e (P x) = e (P (e.symm (e x)))
    rw [e.symm_apply_apply]
  have hp (x : X) : P (P x) = P x :=
    congrArg (fun L : X →L[ℝ] X => L x) hP
  have hq (y : Y) : Q (Q y) = Q y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← hPQ, ← hPQ, hp]
  have hp' : IsIdempotentElem P.toLinearMap := LinearMap.ext hp
  have hq' : IsIdempotentElem Q.toLinearMap := LinearMap.ext hq
  refine ⟨Q, ContinuousLinearMap.ext hq, fun hf => hr (finite_range_of_intertwine e P Q hPQ), ?_⟩
  intro hf
  let C := ContinuousLinearMap.id ℝ X - P
  let D := ContinuousLinearMap.id ℝ Y - Q
  have hCD (x : X) : e (C x) = D (e x) := by
    change e (x - P x) = e x - Q (e x)
    rw [map_sub, hPQ]
  have hfd : FiniteDimensional ℝ (LinearMap.range D.toLinearMap) := by
    dsimp only [D]
    rwa [← ker_eq_range_complement Q hq']
  apply hk
  rw [ker_eq_range_complement P hp']
  exact finite_range_of_intertwine e C D hCD

end OMA.P_mo_483253

open OMA.P_mo_483253

theorem OMA.solution : type_of% @OMA.S_mo_483253.main := by
  intro X _ _ h
  let e := (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X))
    h).toContinuousLinearEquiv
  exact ⟨dual_decomposable, fun hd => transport e.symm (dual_decomposable hd)⟩
