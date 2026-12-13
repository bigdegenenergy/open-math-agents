import OMAStatements.S_mo_290260
import Mathlib.LinearAlgebra.TensorProduct.Tower

open scoped TensorProduct DirectSum
open OMA.S_mo_290260

namespace OMA.P_mo_290260

variable {R : Type} [CommRing R] {G : Type} [AddGroup G] [DecidableEq G]
  {B : Type} [CommRing B] [Algebra R B]
  (𝒜 : G → Submodule R B) [GradedRing 𝒜]

lemma coact_homogeneous {g : G} {b : B} (hb : b ∈ 𝒜 g) :
    coact 𝒜 b = b ⊗ₜ[R] Finsupp.single g (1 : R) := by
  simp only [coact, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hb]
  change DirectSum.toModule R G _ _
    (DirectSum.lof R G (fun i => 𝒜 i) g ⟨b, hb⟩) = _
  simp [DirectSum.toModule_lof]

lemma galois_homogeneous (a : B) {g : G} {b : B} (hb : b ∈ 𝒜 g) :
    galoisMap 𝒜 (a ⊗ₜ[degZeroSubalgebra 𝒜] b) =
      (a * b) ⊗ₜ[R] Finsupp.single g (1 : R) := by
  change mulLeftTensor a (coact 𝒜 b) = _
  rw [coact_homogeneous 𝒜 hb]
  simp [mulLeftTensor]

lemma coinvariants (b : B) :
    coact 𝒜 b = b ⊗ₜ[R] Finsupp.single (0 : G) (1 : R) ↔ b ∈ 𝒜 0 := by
  refine ⟨?_, coact_homogeneous 𝒜⟩
  let ev : (B ⊗[R] (G →₀ R)) →ₗ[R] B :=
    (TensorProduct.rid R B).toLinearMap.comp
      (TensorProduct.map LinearMap.id (Finsupp.lapply (0 : G)))
  have ev_tmul (x : B) (f : G →₀ R) : ev (x ⊗ₜ[R] f) = f 0 • x := by
    simp [ev, TensorProduct.rid_tmul]
  have hmem (x : B) : ev (coact 𝒜 x) ∈ 𝒜 0 := by
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous g x =>
      rw [coact_homogeneous 𝒜 x.2, ev_tmul]
      by_cases hg : g = 0
      · subst g
        simpa using x.2
      · simp [Finsupp.single_apply, hg]
    | add x y hx hy =>
      simpa only [map_add] using (𝒜 0).add_mem hx hy
  intro h
  simpa [h, ev_tmul] using hmem b

set_option maxHeartbeats 400000 in
lemma galois_bijective
    (strong : ∀ g : G, ∃ s : Finset (B × B),
      (∀ p ∈ s, p.1 ∈ 𝒜 (-g) ∧ p.2 ∈ 𝒜 g) ∧ ∑ p ∈ s, p.1 * p.2 = 1) :
    Function.Bijective (galoisMap 𝒜) := by
  classical
  choose s hs hsum using strong
  let A := degZeroSubalgebra 𝒜
  let T := B ⊗[A] B
  let step (g : G) : B →ₗ[R] T :=
    ∑ p ∈ s g, (((TensorProduct.mk A B B).flip p.2).restrictScalars R).comp
      (LinearMap.mulRight R p.1)
  let inv : (B ⊗[R] (G →₀ R)) →ₗ[R] T :=
    TensorProduct.lift (Finsupp.lsum R (fun g => LinearMap.id.smulRight (step g))).flip
  have inv_single (a : B) (g : G) :
      inv (a ⊗ₜ[R] Finsupp.single g (1 : R)) =
        ∑ p ∈ s g, (a * p.1) ⊗ₜ[A] p.2 := by
    simp [inv, TensorProduct.lift.tmul, Finsupp.lsum_single, step]
  have left : Function.LeftInverse inv (galoisMap 𝒜) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | @homogeneous g b =>
        rw [galois_homogeneous 𝒜 a b.2, inv_single]
        calc
          _ = ∑ p ∈ s g, a ⊗ₜ[A] ((b : B) * (p.1 * p.2)) := by
            apply Finset.sum_congr rfl
            intro p hp
            have hzero : (b : B) * p.1 ∈ 𝒜 0 := by
              simpa using SetLike.GradedMul.mul_mem b.2 (hs g p hp).1
            let c : A := ⟨(b : B) * p.1, hzero⟩
            change ((a * (b : B)) * p.1) ⊗ₜ[A] p.2 = _
            rw [mul_assoc]
            have move := TensorProduct.smul_tmul (R := A) c a p.2
            change ((b : B) * p.1 * a) ⊗ₜ[A] p.2 =
              a ⊗ₜ[A] (((b : B) * p.1) * p.2) at move
            rw [mul_comm a, move, mul_assoc]
          _ = _ := by rw [← TensorProduct.tmul_sum, ← Finset.mul_sum, hsum, mul_one]
  have right_single (a : B) (g : G) :
      galoisMap 𝒜 (inv (a ⊗ₜ[R] Finsupp.single g (1 : R))) =
        a ⊗ₜ[R] Finsupp.single g (1 : R) := by
    rw [inv_single, map_sum]
    calc
      _ = ∑ p ∈ s g, (a * (p.1 * p.2)) ⊗ₜ[R] Finsupp.single g (1 : R) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [galois_homogeneous 𝒜 _ (hs g p hp).2, mul_assoc]
      _ = _ := by rw [← TensorProduct.sum_tmul, ← Finset.mul_sum, hsum, mul_one]
  have right : Function.RightInverse inv (galoisMap 𝒜) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a f =>
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | single g r =>
        rw [← Finsupp.smul_single_one g r, TensorProduct.tmul_smul, map_smul,
          LinearMap.map_smul_of_tower, right_single]
  exact ⟨left.injective, right.surjective⟩

end OMA.P_mo_290260

theorem OMA.solution : type_of% @OMA.S_mo_290260.main := by
  intro R _ G _ _ B _ _ 𝒜 _
  exact ⟨OMA.P_mo_290260.coinvariants 𝒜, OMA.P_mo_290260.galois_bijective 𝒜⟩
