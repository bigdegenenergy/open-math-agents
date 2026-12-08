import OMAStatements.S_mo_415222
import Mathlib

open OMA.S_mo_415222
open scoped TensorProduct

namespace OMA.P_mo_415222

lemma mop {k A : Type} [CommRing k] [Ring A] [Algebra k A] (a : A) (b : Aᵐᵒᵖ) :
    mulOpMap k A (a ⊗ₜ[k] b) = a * b.unop := rfl

lemma coeffs {Z : Type} [CommRing Z] {m : ℕ} (P : Matrix (Fin m) (Fin m) Z)
    (ht : Matrix.trace P = 1) :
    ∃ c : Fin m → Fin m → Z, ∑ i, ∑ j, c i j * (P ^ 2) i j = 1 := by
  classical
  let v : Fin m × Fin m → Z := fun p => (P ^ 2) p.1 p.2
  let I := Ideal.span (Set.range v)
  let f := Ideal.Quotient.mk I
  have hq : (P.map f) ^ 2 = 0 := by
    rw [← Matrix.map_pow]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i,j), rfl⟩)
  have hn := Matrix.isNilpotent_trace_of_isNilpotent (M := P.map f) ⟨2, hq⟩
  rw [← AddMonoidHom.map_trace, ht, map_one] at hn
  obtain ⟨n, hn⟩ := hn
  rw [one_pow] at hn
  have hI : (1 : Z) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hn)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hI
  refine ⟨fun i j => c (i,j), ?_⟩
  simpa [Fintype.sum_prod_type, v] using hc

lemma mul_unique {k Z : Type} [CommRing k] [CommRing Z] [Algebra k Z]
    (e : Z ⊗[k] Z) (he : IsCommSeparabilityIdempotent k Z e) :
    ∀ t : Z ⊗[k] Z, t * e = ((LinearMap.mul' k Z t) ⊗ₜ[k] (1 : Z)) * e := by
  have bal (z : Z) : (z ⊗ₜ[k] (1 : Z)) * e = ((1 : Z) ⊗ₜ[k] z) * e := by
    have hL : LinearMap.mulLeft k (z ⊗ₜ[k] (1 : Z)) =
        (LinearMap.mulLeft k z).rTensor Z := by
      ext a b
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hR : LinearMap.mulLeft k ((1 : Z) ⊗ₜ[k] z) =
        (LinearMap.mulLeft k z).lTensor Z := by
      ext a b
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    change LinearMap.mulLeft k (z ⊗ₜ[k] (1 : Z)) e =
      LinearMap.mulLeft k ((1 : Z) ⊗ₜ[k] z) e
    rw [hL, hR]
    exact he.2 z
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.mul'_apply]
    calc
      (a ⊗ₜ[k] b) * e = (a ⊗ₜ[k] (1 : Z)) * (((1 : Z) ⊗ₜ[k] b) * e) := by
        rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = (a ⊗ₜ[k] (1 : Z)) * ((b ⊗ₜ[k] (1 : Z)) * e) := by rw [bal b]
      _ = ((a * b) ⊗ₜ[k] (1 : Z)) * e := by
        rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add a b ha hb => simp [add_mul, TensorProduct.add_tmul, ha, hb]

end OMA.P_mo_415222

open OMA.P_mo_415222

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_415222.main := by
  classical
  constructor
  · intro k A _ _ _ m x y hs
    have hsum : ∑ i, x i * y i = 1 := by
      simpa only [map_sum, mop, MulOpposite.unop_op] using hs.1
    have hb (a : A) := hs.2 a
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.mulLeft_apply, ← MulOpposite.op_mul] at hb
    have hc : ∀ a : A, retractMap x y a ∈ Subalgebra.center k A := by
      intro a
      rw [Subalgebra.mem_center_iff]
      intro b
      have h := congrArg (fun t => mulOpMap k A ((LinearMap.mulRight k a).rTensor Aᵐᵒᵖ t)) (hb b)
      simpa only [map_sum, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mop,
        MulOpposite.unop_op, retractMap, Finset.mul_sum, Finset.sum_mul, mul_assoc] using h
    refine ⟨hc, ?_⟩
    let Z := Subalgebra.center k A
    let r0 : A →ₗ[k] A := ∑ i, LinearMap.mulLeftRight k (x i, y i)
    have hr0 (a : A) : r0 a = retractMap x y a := by
      simp [r0, retractMap, LinearMap.sum_apply]
    let r : A →ₗ[k] Z := r0.codRestrict Z.toSubmodule (fun a => by rw [hr0]; exact hc a)
    have hr (a : A) : (r a : A) = retractMap x y a := hr0 a
    let P : Matrix (Fin m) (Fin m) Z := fun i j =>
      ⟨retractMap x y (x i * y j), hc _⟩
    have hP (i j : Fin m) : P i j = r (x i * y j) := by
      apply Subtype.ext
      exact (hr _).symm
    have ht : Matrix.trace P = 1 := by
      change (∑ i, P i i) = 1
      simp only [hP]
      rw [← map_sum, hsum]
      apply Subtype.ext
      simpa [hr, retractMap] using hsum
    obtain ⟨c, cc⟩ := coeffs P ht
    refine ⟨c, cc, ?_⟩
    have rz (z : Z) (a : A) : r ((z : A) * a) = z * r a := by
      apply Subtype.ext
      change (r ((z : A) * a) : A) = (z : A) * (r a : A)
      simp only [hr, retractMap, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc (x i) (z : A) a, Subalgebra.mem_center_iff.mp z.property (x i)]
      simp only [mul_assoc]
    have bal (i j : Fin m) (z : Z) :
        ∑ l, (z * P l j) ⊗ₜ[k] P i l = ∑ l, P l j ⊗ₜ[k] (z * P i l) := by
      let f := r.comp (LinearMap.mulRight k (y j))
      let g := (r.comp (LinearMap.mulLeft k (x i))).comp (MulOpposite.opLinearEquiv k).symm.toLinearMap
      have h := congrArg (TensorProduct.map f g) (hb (z : A))
      simp only [map_sum, TensorProduct.map_tmul, f, g, LinearMap.comp_apply,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply, LinearEquiv.coe_coe,
        MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_op] at h
      simp only [hP]
      have hleft (l : Fin m) : r (((z : A) * x l) * y j) = z * r (x l * y j) := by
        rw [mul_assoc, rz]
      have hright (l : Fin m) : r (x i * (y l * (z : A))) = z * r (x i * y l) := by
        rw [Subalgebra.mem_center_iff.mp z.property (y l), ← mul_assoc,
          Subalgebra.mem_center_iff.mp z.property (x i), mul_assoc, rz]
      simpa only [hleft, hright] using h
    let e : Z ⊗[k] Z := ∑ i, ∑ j, ∑ l, (c i j * P l j) ⊗ₜ[k] P i l
    have he : IsCommSeparabilityIdempotent k Z e := by
      constructor
      · simp only [e, map_sum, LinearMap.mul'_apply]
        rw [← cc]
        simp only [pow_two, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        ac_rfl
      · intro z
        simp only [e, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        have h := congrArg ((LinearMap.mulLeft k (c i j)).rTensor Z) (bal i j z)
        simpa only [map_sum, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_left_comm] using h
    refine ⟨he, ?_⟩
    intro e' he'
    have h1 := mul_unique e he e'
    have h2 := mul_unique e' he' e
    rw [he'.1, ← Algebra.TensorProduct.one_def, one_mul] at h1
    rw [he.1, ← Algebra.TensorProduct.one_def, one_mul] at h2
    exact h2.symm.trans ((mul_comm e e').trans h1)
  · refine ⟨PUnit, PUnit, inferInstance, inferInstance, inferInstance, 0, Fin.elim0, Fin.elim0, ?_, ?_⟩
    · constructor
      · exact Subsingleton.elim _ _
      · intro a
        simp
    · refine ⟨fun a => Subalgebra.mem_center_iff.mpr (fun b => Subsingleton.elim _ _), ?_⟩
      simp
