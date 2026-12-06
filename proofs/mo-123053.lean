import OMAStatements.S_mo_123053

open OMA.S_mo_123053
open scoped TensorProduct

namespace OMA.P_mo_123053

lemma two_eq_zero_base : (2 : Base) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (2 : Base) = (1 : Base) + 1 := one_add_one_eq_two.symm
    _ = Polynomial.C (1 : ZMod 2) + Polynomial.C 1 := by simp
    _ = Polynomial.C ((1 : ZMod 2) + 1) := (map_add Polynomial.C 1 1).symm
    _ = Polynomial.C (2 : ZMod 2) := by rw [one_add_one_eq_two]
    _ = Polynomial.C 0 := by rw [h2]
    _ = 0 := Polynomial.C_0

lemma add_self_eq_zero {M : Type*} [AddCommMonoid M] [Module Base M] (m : M) : m + m = 0 := by
  rw [← two_smul Base m, two_eq_zero_base, zero_smul]

structure H where
  c0 : Base
  c1 : Base
  c2 : Base
  c3 : Base

lemma H.ext {a b : H} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a
  cases b
  simp only [H.mk.injEq]
  exact ⟨h0, h1, h2, h3⟩

noncomputable instance : Zero H where
  zero := ⟨0, 0, 0, 0⟩

noncomputable instance : One H where
  one := ⟨1, 0, 0, 0⟩

noncomputable instance : Add H where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

noncomputable instance : Neg H where
  neg a := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩

noncomputable instance : Sub H where
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩

noncomputable instance : Mul H where
  mul a b :=
    ⟨a.c0 * b.c0,
     a.c0 * b.c1 + a.c1 * b.c0,
     a.c0 * b.c2 + Polynomial.X * a.c1 * b.c1 + a.c2 * b.c0,
     a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩

@[simp] lemma H.zero_c0 : (0 : H).c0 = 0 := rfl
@[simp] lemma H.zero_c1 : (0 : H).c1 = 0 := rfl
@[simp] lemma H.zero_c2 : (0 : H).c2 = 0 := rfl
@[simp] lemma H.zero_c3 : (0 : H).c3 = 0 := rfl

@[simp] lemma H.one_c0 : (1 : H).c0 = 1 := rfl
@[simp] lemma H.one_c1 : (1 : H).c1 = 0 := rfl
@[simp] lemma H.one_c2 : (1 : H).c2 = 0 := rfl
@[simp] lemma H.one_c3 : (1 : H).c3 = 0 := rfl

@[simp] lemma H.add_c0 (a b : H) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma H.add_c1 (a b : H) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma H.add_c2 (a b : H) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma H.add_c3 (a b : H) : (a + b).c3 = a.c3 + b.c3 := rfl

@[simp] lemma H.neg_c0 (a : H) : (-a).c0 = -a.c0 := rfl
@[simp] lemma H.neg_c1 (a : H) : (-a).c1 = -a.c1 := rfl
@[simp] lemma H.neg_c2 (a : H) : (-a).c2 = -a.c2 := rfl
@[simp] lemma H.neg_c3 (a : H) : (-a).c3 = -a.c3 := rfl

@[simp] lemma H.sub_c0 (a b : H) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma H.sub_c1 (a b : H) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma H.sub_c2 (a b : H) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma H.sub_c3 (a b : H) : (a - b).c3 = a.c3 - b.c3 := rfl

@[simp] lemma H.mul_c0 (a b : H) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma H.mul_c1 (a b : H) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma H.mul_c2 (a b : H) :
    (a * b).c2 = a.c0 * b.c2 + Polynomial.X * a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma H.mul_c3 (a b : H) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 := rfl

noncomputable instance : CommRing H where
  add_assoc a b c := by apply H.ext <;> simp <;> ring
  zero_add a := by apply H.ext <;> simp
  add_zero a := by apply H.ext <;> simp
  add_comm a b := by apply H.ext <;> simp <;> ring
  neg_add_cancel a := by apply H.ext <;> simp
  sub_eq_add_neg a b := by apply H.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply H.ext <;> simp <;> ring
  one_mul a := by apply H.ext <;> simp
  mul_one a := by apply H.ext <;> simp
  left_distrib a b c := by apply H.ext <;> simp <;> ring
  right_distrib a b c := by apply H.ext <;> simp <;> ring
  zero_mul a := by apply H.ext <;> simp
  mul_zero a := by apply H.ext <;> simp
  mul_comm a b := by apply H.ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

noncomputable def baseToH : Base →+* H where
  toFun s := ⟨s, 0, 0, 0⟩
  map_one' := rfl
  map_mul' s t := by apply H.ext <;> simp
  map_zero' := rfl
  map_add' s t := by apply H.ext <;> simp

noncomputable instance : SMul Base H where
  smul s a := ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3⟩

@[simp] lemma H.smul_c0 (s : Base) (a : H) : (s • a).c0 = s * a.c0 := rfl
@[simp] lemma H.smul_c1 (s : Base) (a : H) : (s • a).c1 = s * a.c1 := rfl
@[simp] lemma H.smul_c2 (s : Base) (a : H) : (s • a).c2 = s * a.c2 := rfl
@[simp] lemma H.smul_c3 (s : Base) (a : H) : (s • a).c3 = s * a.c3 := rfl

noncomputable instance : Algebra Base H where
  algebraMap := baseToH
  commutes' s a := mul_comm _ _
  smul_def' s a := by apply H.ext <;> simp [baseToH]

@[simp] lemma H.algebraMap_c0 (s : Base) : (algebraMap Base H s).c0 = s := rfl
@[simp] lemma H.algebraMap_c1 (s : Base) : (algebraMap Base H s).c1 = 0 := rfl
@[simp] lemma H.algebraMap_c2 (s : Base) : (algebraMap Base H s).c2 = 0 := rfl
@[simp] lemma H.algebraMap_c3 (s : Base) : (algebraMap Base H s).c3 = 0 := rfl

noncomputable def e0 : H := ⟨1, 0, 0, 0⟩
noncomputable def e1 : H := ⟨0, 1, 0, 0⟩
noncomputable def e2 : H := ⟨0, 0, 1, 0⟩
noncomputable def e3 : H := ⟨0, 0, 0, 1⟩

lemma e0_eq_one : e0 = 1 := rfl

@[simp] lemma e1_mul_e1 : e1 * e1 = (Polynomial.X : Base) • e2 := by
  apply H.ext <;> simp [e1, e2]

@[simp] lemma e1_mul_e2 : e1 * e2 = e3 := by
  apply H.ext <;> simp [e1, e2, e3]

@[simp] lemma e2_mul_e1 : e2 * e1 = e3 := by
  rw [mul_comm, e1_mul_e2]

@[simp] lemma e2_mul_e2 : e2 * e2 = 0 := by
  apply H.ext <;> simp [e2]

@[simp] lemma e1_mul_e3 : e1 * e3 = 0 := by
  apply H.ext <;> simp [e1, e3]

@[simp] lemma e3_mul_e1 : e3 * e1 = 0 := by
  rw [mul_comm, e1_mul_e3]

@[simp] lemma e2_mul_e3 : e2 * e3 = 0 := by
  apply H.ext <;> simp [e2, e3]

@[simp] lemma e3_mul_e2 : e3 * e2 = 0 := by
  rw [mul_comm, e2_mul_e3]

@[simp] lemma e3_mul_e3 : e3 * e3 = 0 := by
  apply H.ext <;> simp [e3]

noncomputable def equivFun : H ≃ₗ[Base] (Fin 4 → Base) where
  toFun a := ![a.c0, a.c1, a.c2, a.c3]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv a := by cases a; rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl
  map_add' a b := by
    funext i
    fin_cases i <;> rfl
  map_smul' s a := by
    funext i
    fin_cases i <;> rfl

noncomputable def hBasis : Module.Basis (Fin 4) Base H :=
  Module.Basis.ofEquivFun equivFun

lemma hBasis_0 : hBasis 0 = e0 := by
  apply H.ext <;> simp [hBasis, equivFun, e0]

lemma hBasis_1 : hBasis 1 = e1 := by
  apply H.ext <;> simp [hBasis, equivFun, e1]

lemma hBasis_2 : hBasis 2 = e2 := by
  apply H.ext <;> simp [hBasis, equivFun, e2]

lemma hBasis_3 : hBasis 3 = e3 := by
  apply H.ext <;> simp [hBasis, equivFun, e3]

lemma hBasis_repr (a : H) :
    hBasis.repr a 0 = a.c0 ∧
    hBasis.repr a 1 = a.c1 ∧
    hBasis.repr a 2 = a.c2 ∧
    hBasis.repr a 3 = a.c3 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

noncomputable def counitLin : H →ₗ[Base] Base where
  toFun a := a.c0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def comulLin : H →ₗ[Base] H ⊗[Base] H where
  toFun a :=
    a.c0 • (e0 ⊗ₜ[Base] e0) +
    a.c1 • (e1 ⊗ₜ[Base] e0 + e0 ⊗ₜ[Base] e1) +
    a.c2 • (e2 ⊗ₜ[Base] e0 + e0 ⊗ₜ[Base] e2) +
    a.c3 • (e3 ⊗ₜ[Base] e0 + e2 ⊗ₜ[Base] e1 + e1 ⊗ₜ[Base] e2 + e0 ⊗ₜ[Base] e3)
  map_add' a b := by
    simp only [H.add_c0, H.add_c1, H.add_c2, H.add_c3, add_smul]
    abel
  map_smul' s a := by
    simp only [H.smul_c0, H.smul_c1, H.smul_c2, H.smul_c3, RingHom.id_apply, smul_add, mul_smul]

@[simp] lemma comulLin_e0 : comulLin e0 = e0 ⊗ₜ[Base] e0 := by
  simp [comulLin, e0]

@[simp] lemma comulLin_e1 : comulLin e1 = e1 ⊗ₜ[Base] e0 + e0 ⊗ₜ[Base] e1 := by
  simp [comulLin, e1]

@[simp] lemma comulLin_e2 : comulLin e2 = e2 ⊗ₜ[Base] e0 + e0 ⊗ₜ[Base] e2 := by
  simp [comulLin, e2]

@[simp] lemma comulLin_e3 :
    comulLin e3 = e3 ⊗ₜ[Base] e0 + e2 ⊗ₜ[Base] e1 + e1 ⊗ₜ[Base] e2 + e0 ⊗ₜ[Base] e3 := by
  simp [comulLin, e3]

@[simp] lemma counitLin_e0 : counitLin e0 = 1 := rfl
@[simp] lemma counitLin_e1 : counitLin e1 = 0 := rfl
@[simp] lemma counitLin_e2 : counitLin e2 = 0 := rfl
@[simp] lemma counitLin_e3 : counitLin e3 = 0 := rfl

noncomputable instance : Coalgebra Base H where
  comul := comulLin
  counit := counitLin
  coassoc := by
    apply hBasis.ext
    intro i
    fin_cases i
    · simp [hBasis_0]
    · simp [hBasis_1, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    · simp [hBasis_2, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    · simp [hBasis_3, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
  rTensor_counit_comp_comul := by
    apply hBasis.ext
    intro i
    fin_cases i
    · simp [hBasis_0]
    · simp [hBasis_1]
    · simp [hBasis_2]
    · simp [hBasis_3]
  lTensor_counit_comp_comul := by
    apply hBasis.ext
    intro i
    fin_cases i
    · simp [hBasis_0]
    · simp [hBasis_1]
    · simp [hBasis_2]
    · simp [hBasis_3]

instance : Coalgebra.IsCocomm Base H where
  comm_comp_comul := by
    apply hBasis.ext
    intro i
    fin_cases i
    · change TensorProduct.comm Base H H (comulLin (hBasis 0)) = comulLin (hBasis 0)
      rw [hBasis_0, comulLin_e0]
      simp
    · change TensorProduct.comm Base H H (comulLin (hBasis 1)) = comulLin (hBasis 1)
      rw [hBasis_1, comulLin_e1]
      simp [add_comm]
    · change TensorProduct.comm Base H H (comulLin (hBasis 2)) = comulLin (hBasis 2)
      rw [hBasis_2, comulLin_e2]
      simp [add_comm]
    · change TensorProduct.comm Base H H (comulLin (hBasis 3)) = comulLin (hBasis 3)
      rw [hBasis_3, comulLin_e3]
      simp only [map_add, TensorProduct.comm_tmul]
      abel

lemma comul_mul_e1_e1 : comulLin (e1 * e1) = comulLin e1 * comulLin e1 := by
  rw [e1_mul_e1, map_smul, comulLin_e2, comulLin_e1]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one, one_mul, mul_one,
    e1_mul_e1, smul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have h1 : e1 ⊗ₜ[Base] e1 + e1 ⊗ₜ[Base] e1 = 0 := add_self_eq_zero _
  calc Polynomial.X • (e2 ⊗ₜ[Base] (1 : H)) + Polynomial.X • ((1 : H) ⊗ₜ[Base] e2)
      = Polynomial.X • (e2 ⊗ₜ[Base] (1 : H)) + Polynomial.X • ((1 : H) ⊗ₜ[Base] e2) + 0 := by
        rw [add_zero]
    _ = Polynomial.X • (e2 ⊗ₜ[Base] (1 : H)) + Polynomial.X • ((1 : H) ⊗ₜ[Base] e2) +
        (e1 ⊗ₜ[Base] e1 + e1 ⊗ₜ[Base] e1) := by rw [h1]
    _ = (Polynomial.X • (e2 ⊗ₜ[Base] (1 : H)) + e1 ⊗ₜ[Base] e1) +
        (e1 ⊗ₜ[Base] e1 + Polynomial.X • ((1 : H) ⊗ₜ[Base] e2)) := by abel

lemma comul_mul_e1_e2 : comulLin (e1 * e2) = comulLin e1 * comulLin e2 := by
  rw [e1_mul_e2, comulLin_e3, comulLin_e1, comulLin_e2]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one, one_mul, mul_one,
    e1_mul_e2]
  abel

lemma comul_mul_e1_e3 : comulLin (e1 * e3) = comulLin e1 * comulLin e3 := by
  rw [e1_mul_e3, map_zero, comulLin_e1, comulLin_e3]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one, one_mul, mul_one,
    e1_mul_e3, e1_mul_e2, e1_mul_e1, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have h1 : e3 ⊗ₜ[Base] e1 + e3 ⊗ₜ[Base] e1 = 0 := add_self_eq_zero _
  have h2 : (Polynomial.X : Base) • (e2 ⊗ₜ[Base] e2) +
      (Polynomial.X : Base) • (e2 ⊗ₜ[Base] e2) = 0 :=
    add_self_eq_zero _
  have h3 : e1 ⊗ₜ[Base] e3 + e1 ⊗ₜ[Base] e3 = 0 := add_self_eq_zero _
  symm
  calc _ = (e3 ⊗ₜ[Base] e1 + e3 ⊗ₜ[Base] e1) +
        ((Polynomial.X : Base) • (e2 ⊗ₜ[Base] e2) + (Polynomial.X : Base) • (e2 ⊗ₜ[Base] e2)) +
        (e1 ⊗ₜ[Base] e3 + e1 ⊗ₜ[Base] e3) := by abel
    _ = 0 := by rw [h1, h2, h3]; abel

lemma comul_mul_e2_e2 : comulLin (e2 * e2) = comulLin e2 * comulLin e2 := by
  rw [e2_mul_e2, map_zero, comulLin_e2]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one, one_mul, mul_one,
    e2_mul_e2, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  have h1 : e2 ⊗ₜ[Base] e2 + e2 ⊗ₜ[Base] e2 = 0 := add_self_eq_zero _
  symm
  calc (0 + e2 ⊗ₜ[Base] e2) + (e2 ⊗ₜ[Base] e2 + 0)
      = e2 ⊗ₜ[Base] e2 + e2 ⊗ₜ[Base] e2 := by abel
    _ = 0 := h1

lemma comul_mul_e2_e3 : comulLin (e2 * e3) = comulLin e2 * comulLin e3 := by
  rw [e2_mul_e3, map_zero, comulLin_e2, comulLin_e3]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one, one_mul, mul_one,
    e2_mul_e3, e2_mul_e2, e2_mul_e1, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  have h1 : e3 ⊗ₜ[Base] e2 + e3 ⊗ₜ[Base] e2 = 0 := add_self_eq_zero _
  have h2 : e2 ⊗ₜ[Base] e3 + e2 ⊗ₜ[Base] e3 = 0 := add_self_eq_zero _
  symm
  calc (0 + 0 + e3 ⊗ₜ[Base] e2 + e2 ⊗ₜ[Base] e3) +
        (e3 ⊗ₜ[Base] e2 + e2 ⊗ₜ[Base] e3 + 0 + 0)
      = (e3 ⊗ₜ[Base] e2 + e3 ⊗ₜ[Base] e2) + (e2 ⊗ₜ[Base] e3 + e2 ⊗ₜ[Base] e3) := by abel
    _ = 0 := by rw [h1, h2]; abel

lemma comul_mul_e3_e3 : comulLin (e3 * e3) = comulLin e3 * comulLin e3 := by
  rw [e3_mul_e3, map_zero, comulLin_e3]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one, one_mul, mul_one,
    e3_mul_e3, e3_mul_e2, e3_mul_e1, e2_mul_e3, e2_mul_e2, e2_mul_e1, e1_mul_e3, e1_mul_e2,
    e1_mul_e1, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  have h1 : e3 ⊗ₜ[Base] e3 + e3 ⊗ₜ[Base] e3 = 0 := add_self_eq_zero _
  symm
  calc (0 + 0 + 0 + e3 ⊗ₜ[Base] e3) + (0 + 0 + e3 ⊗ₜ[Base] e3 + 0) +
        (0 + e3 ⊗ₜ[Base] e3 + 0 + 0) + (e3 ⊗ₜ[Base] e3 + 0 + 0 + 0)
      = (e3 ⊗ₜ[Base] e3 + e3 ⊗ₜ[Base] e3) + (e3 ⊗ₜ[Base] e3 + e3 ⊗ₜ[Base] e3) := by abel
    _ = 0 := by rw [h1]; abel

lemma comul_mul_e0_left (a : H) : comulLin (e0 * a) = comulLin e0 * comulLin a := by
  rw [e0_eq_one, one_mul, ← e0_eq_one, comulLin_e0, e0_eq_one,
    ← Algebra.TensorProduct.one_def, one_mul]

lemma comul_mul_e0_right (a : H) : comulLin (a * e0) = comulLin a * comulLin e0 := by
  rw [e0_eq_one, mul_one, ← e0_eq_one, comulLin_e0, e0_eq_one,
    ← Algebra.TensorProduct.one_def, mul_one]

lemma comul_mul_basis (i j : Fin 4) :
    comulLin (hBasis i * hBasis j) = comulLin (hBasis i) * comulLin (hBasis j) := by
  fin_cases i <;> fin_cases j
  · change comulLin (hBasis 0 * hBasis 0) = comulLin (hBasis 0) * comulLin (hBasis 0)
    rw [hBasis_0]; exact comul_mul_e0_left _
  · change comulLin (hBasis 0 * hBasis 1) = comulLin (hBasis 0) * comulLin (hBasis 1)
    rw [hBasis_0]; exact comul_mul_e0_left _
  · change comulLin (hBasis 0 * hBasis 2) = comulLin (hBasis 0) * comulLin (hBasis 2)
    rw [hBasis_0]; exact comul_mul_e0_left _
  · change comulLin (hBasis 0 * hBasis 3) = comulLin (hBasis 0) * comulLin (hBasis 3)
    rw [hBasis_0]; exact comul_mul_e0_left _
  · change comulLin (hBasis 1 * hBasis 0) = comulLin (hBasis 1) * comulLin (hBasis 0)
    rw [hBasis_0]; exact comul_mul_e0_right _
  · change comulLin (hBasis 1 * hBasis 1) = comulLin (hBasis 1) * comulLin (hBasis 1)
    rw [hBasis_1]; exact comul_mul_e1_e1
  · change comulLin (hBasis 1 * hBasis 2) = comulLin (hBasis 1) * comulLin (hBasis 2)
    rw [hBasis_1, hBasis_2]; exact comul_mul_e1_e2
  · change comulLin (hBasis 1 * hBasis 3) = comulLin (hBasis 1) * comulLin (hBasis 3)
    rw [hBasis_1, hBasis_3]; exact comul_mul_e1_e3
  · change comulLin (hBasis 2 * hBasis 0) = comulLin (hBasis 2) * comulLin (hBasis 0)
    rw [hBasis_0]; exact comul_mul_e0_right _
  · change comulLin (hBasis 2 * hBasis 1) = comulLin (hBasis 2) * comulLin (hBasis 1)
    rw [hBasis_2, hBasis_1, mul_comm, mul_comm (comulLin e2)]; exact comul_mul_e1_e2
  · change comulLin (hBasis 2 * hBasis 2) = comulLin (hBasis 2) * comulLin (hBasis 2)
    rw [hBasis_2]; exact comul_mul_e2_e2
  · change comulLin (hBasis 2 * hBasis 3) = comulLin (hBasis 2) * comulLin (hBasis 3)
    rw [hBasis_2, hBasis_3]; exact comul_mul_e2_e3
  · change comulLin (hBasis 3 * hBasis 0) = comulLin (hBasis 3) * comulLin (hBasis 0)
    rw [hBasis_0]; exact comul_mul_e0_right _
  · change comulLin (hBasis 3 * hBasis 1) = comulLin (hBasis 3) * comulLin (hBasis 1)
    rw [hBasis_3, hBasis_1, mul_comm, mul_comm (comulLin e3)]; exact comul_mul_e1_e3
  · change comulLin (hBasis 3 * hBasis 2) = comulLin (hBasis 3) * comulLin (hBasis 2)
    rw [hBasis_3, hBasis_2, mul_comm, mul_comm (comulLin e3)]; exact comul_mul_e2_e3
  · change comulLin (hBasis 3 * hBasis 3) = comulLin (hBasis 3) * comulLin (hBasis 3)
    rw [hBasis_3]; exact comul_mul_e3_e3

noncomputable instance : Bialgebra Base H where
  counit_one := rfl
  mul_compr₂_counit := by
    ext a b
    rfl
  comul_one := by
    change comulLin e0 = 1
    rw [comulLin_e0, e0_eq_one, Algebra.TensorProduct.one_def]
  mul_compr₂_comul := by
    apply hBasis.ext
    intro i
    apply hBasis.ext
    intro j
    exact comul_mul_basis i j

noncomputable instance : HopfAlgebra Base H where
  antipode := LinearMap.id
  mul_antipode_rTensor_comul := by
    apply hBasis.ext
    intro i
    fin_cases i
    · change LinearMap.mul' Base H ((LinearMap.id.rTensor H) (comulLin (hBasis 0))) =
          algebraMap Base H (counitLin (hBasis 0))
      rw [hBasis_0, comulLin_e0, counitLin_e0]
      simp [e0_eq_one]
    · change LinearMap.mul' Base H ((LinearMap.id.rTensor H) (comulLin (hBasis 1))) =
          algebraMap Base H (counitLin (hBasis 1))
      rw [hBasis_1, comulLin_e1, counitLin_e1]
      simp [e0_eq_one, add_self_eq_zero]
    · change LinearMap.mul' Base H ((LinearMap.id.rTensor H) (comulLin (hBasis 2))) =
          algebraMap Base H (counitLin (hBasis 2))
      rw [hBasis_2, comulLin_e2, counitLin_e2]
      simp [e0_eq_one, add_self_eq_zero]
    · change LinearMap.mul' Base H ((LinearMap.id.rTensor H) (comulLin (hBasis 3))) =
          algebraMap Base H (counitLin (hBasis 3))
      rw [hBasis_3, comulLin_e3, counitLin_e3, map_zero]
      simp only [LinearMap.rTensor_id, LinearMap.id_apply, map_add, LinearMap.mul'_apply,
        e0_eq_one, one_mul, mul_one, e2_mul_e1, e1_mul_e2]
      have h1 : e3 + e3 = 0 := add_self_eq_zero e3
      calc e3 + e3 + e3 + e3 = (e3 + e3) + (e3 + e3) := by abel
        _ = 0 := by rw [h1, add_zero]
  mul_antipode_lTensor_comul := by
    apply hBasis.ext
    intro i
    fin_cases i
    · change LinearMap.mul' Base H ((LinearMap.id.lTensor H) (comulLin (hBasis 0))) =
          algebraMap Base H (counitLin (hBasis 0))
      rw [hBasis_0, comulLin_e0, counitLin_e0]
      simp [e0_eq_one]
    · change LinearMap.mul' Base H ((LinearMap.id.lTensor H) (comulLin (hBasis 1))) =
          algebraMap Base H (counitLin (hBasis 1))
      rw [hBasis_1, comulLin_e1, counitLin_e1]
      simp [e0_eq_one, add_self_eq_zero]
    · change LinearMap.mul' Base H ((LinearMap.id.lTensor H) (comulLin (hBasis 2))) =
          algebraMap Base H (counitLin (hBasis 2))
      rw [hBasis_2, comulLin_e2, counitLin_e2]
      simp [e0_eq_one, add_self_eq_zero]
    · change LinearMap.mul' Base H ((LinearMap.id.lTensor H) (comulLin (hBasis 3))) =
          algebraMap Base H (counitLin (hBasis 3))
      rw [hBasis_3, comulLin_e3, counitLin_e3, map_zero]
      simp only [LinearMap.lTensor_id, LinearMap.id_apply, map_add, LinearMap.mul'_apply,
        e0_eq_one, one_mul, mul_one, e2_mul_e1, e1_mul_e2]
      have h1 : e3 + e3 = 0 := add_self_eq_zero e3
      calc e3 + e3 + e3 + e3 = (e3 + e3) + (e3 + e3) := by abel
        _ = 0 := by rw [h1, add_zero]

noncomputable def hGrading : Grading Base H where
  basis := hBasis
  one_eq := hBasis_0
  mul_homogeneous := by
    intro i j k hk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [hBasis, equivFun] at hk ⊢
  comul_homogeneous := by
    intro i j k hk
    have hrepr : ∀ p q : Fin 4,
        (hBasis.tensorProduct hBasis).repr (hBasis p ⊗ₜ[Base] hBasis q) (j, k) =
          if (p, q) = (j, k) then 1 else 0 := by
      intro p q
      rw [← Module.Basis.tensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
    fin_cases i
    · change (hBasis.tensorProduct hBasis).repr (comulLin (hBasis 0)) (j, k) = 0
      rw [hBasis_0, comulLin_e0, ← hBasis_0, hrepr 0 0]
      fin_cases j <;> fin_cases k <;> simp at hk ⊢
    · change (hBasis.tensorProduct hBasis).repr (comulLin (hBasis 1)) (j, k) = 0
      rw [hBasis_1, comulLin_e1, ← hBasis_0, ← hBasis_1, map_add, Finsupp.coe_add, Pi.add_apply,
        hrepr 1 0, hrepr 0 1]
      fin_cases j <;> fin_cases k <;> simp at hk ⊢
    · change (hBasis.tensorProduct hBasis).repr (comulLin (hBasis 2)) (j, k) = 0
      rw [hBasis_2, comulLin_e2, ← hBasis_0, ← hBasis_2, map_add, Finsupp.coe_add, Pi.add_apply,
        hrepr 2 0, hrepr 0 2]
      fin_cases j <;> fin_cases k <;> simp at hk ⊢
    · change (hBasis.tensorProduct hBasis).repr (comulLin (hBasis 3)) (j, k) = 0
      rw [hBasis_3, comulLin_e3, ← hBasis_0, ← hBasis_1, ← hBasis_2, ← hBasis_3,
        map_add, map_add, map_add, Finsupp.coe_add, Finsupp.coe_add, Finsupp.coe_add,
        Pi.add_apply, Pi.add_apply, Pi.add_apply,
        hrepr 3 0, hrepr 2 1, hrepr 1 2, hrepr 0 3]
      fin_cases j <;> fin_cases k <;> simp at hk ⊢
  counit_homogeneous := by
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · change counitLin (hBasis 1) = 0; rw [hBasis_1]; exact counitLin_e1
    · change counitLin (hBasis 2) = 0; rw [hBasis_2]; exact counitLin_e2
    · change counitLin (hBasis 3) = 0; rw [hBasis_3]; exact counitLin_e3
  antipode_eq := fun _ => rfl

lemma h_not_monogenic (x : H) : Algebra.adjoin Base ({x} : Set H) ≠ ⊤ := by
  intro htop
  by_cases h1 : x.c1.eval 0 = 0
  · let S : Subalgebra Base H :=
      { carrier := {a : H | a.c1.eval 0 = 0}
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq, H.mul_c1, Polynomial.eval_add, Polynomial.eval_mul] at ha hb ⊢
          rw [ha, hb]
          ring
        one_mem' := by simp
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq, H.add_c1, Polynomial.eval_add] at ha hb ⊢
          rw [ha, hb, add_zero]
        zero_mem' := by simp
        algebraMap_mem' := by intro s; simp }
    have hle : Algebra.adjoin Base ({x} : Set H) ≤ S :=
      Algebra.adjoin_le (by intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact h1)
    have he1 : e1 ∈ S := hle (by rw [htop]; trivial)
    change e1.c1.eval 0 = 0 at he1
    simp only [e1, Polynomial.eval_one] at he1
    exact one_ne_zero he1
  · have hx1 : x.c1.eval 0 = 1 := by
      have hfin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact (hfin (x.c1.eval 0)).resolve_left h1
    let v2 : ZMod 2 := x.c2.eval 0
    let S : Subalgebra Base H :=
      { carrier := {a : H | a.c2.eval 0 = a.c1.eval 0 * v2}
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq, H.mul_c1, H.mul_c2, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero] at ha hb ⊢
          rw [ha, hb]
          ring
        one_mem' := by simp
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq, H.add_c1, H.add_c2, Polynomial.eval_add] at ha hb ⊢
          rw [ha, hb]
          ring
        zero_mem' := by simp
        algebraMap_mem' := by intro s; simp }
    have hle : Algebra.adjoin Base ({x} : Set H) ≤ S :=
      Algebra.adjoin_le (by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        change x.c2.eval 0 = x.c1.eval 0 * v2
        rw [hx1, one_mul])
    have he2 : e2 ∈ S := hle (by rw [htop]; trivial)
    change e2.c2.eval 0 = e2.c1.eval 0 * v2 at he2
    simp only [e2, Polynomial.eval_one, Polynomial.eval_zero, zero_mul] at he2
    exact one_ne_zero he2

lemma sq_eq_smul_imp_c1_zero {x : H} {lam : Base} (hc0 : x.c0 = 0) (hsq : x * x = lam • x) :
    x.c1 = 0 := by
  by_contra hc1
  have h1 : lam * x.c1 = 0 := by
    have := congrArg H.c1 hsq
    simp only [H.mul_c1, H.smul_c1, hc0, zero_mul, mul_zero, add_zero] at this
    exact this.symm
  have hlam : lam = 0 := (mul_eq_zero.mp h1).resolve_right hc1
  have h2 : Polynomial.X * x.c1 * x.c1 = 0 := by
    have := congrArg H.c2 hsq
    simp only [H.mul_c2, H.smul_c2, hc0, hlam, zero_mul, mul_zero, add_zero, zero_add] at this
    exact this
  have hX : (Polynomial.X : Base) ≠ 0 := Polynomial.X_ne_zero
  rcases mul_eq_zero.mp h2 with hXc1 | hc1'
  · rcases mul_eq_zero.mp hXc1 with hX0 | hc1''
    · exact hX hX0
    · exact hc1 hc1''
  · exact hc1 hc1'

noncomputable def aug_split_equiv {B : Type} [CommRing B] [Algebra Base B] (augB : B →ₐ[Base] Base) :
    B ≃ₗ[Base] Base × LinearMap.ker augB.toLinearMap where
  toFun b :=
    (augB b, ⟨b - algebraMap Base B (augB b), by
      change augB (b - algebraMap Base B (augB b)) = 0
      simp⟩)
  invFun p := algebraMap Base B p.1 + p.2.1
  left_inv b := by
    simp only [add_sub_cancel]
  right_inv p := by
    rcases p with ⟨s, ⟨u, hu⟩⟩
    change augB u = 0 at hu
    apply Prod.ext
    · simp [hu]
    · apply Subtype.ext
      simp [hu]
  map_add' b1 b2 := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp
      ring
  map_smul' s b := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [Algebra.smul_def]
      ring

lemma ker_aug_finrank_zero_imp_surj {B : Type} [CommRing B] [Algebra Base B]
    (augB : B →ₐ[Base] Base) [Module.Free Base (LinearMap.ker augB.toLinearMap)]
    [Module.Finite Base (LinearMap.ker augB.toLinearMap)]
    (h0 : Module.finrank Base (LinearMap.ker augB.toLinearMap) = 0) :
    Function.Surjective (algebraMap Base B) := by
  intro b
  refine ⟨augB b, ?_⟩
  let u : LinearMap.ker augB.toLinearMap :=
    ⟨b - algebraMap Base B (augB b), by
      change augB (b - algebraMap Base B (augB b)) = 0
      simp⟩
  have hsub : Subsingleton (LinearMap.ker augB.toLinearMap) := by
    have b0 := Module.finBasisOfFinrankEq Base (LinearMap.ker augB.toLinearMap) h0
    exact (b0.repr.toEquiv.subsingleton_congr).mpr inferInstance
  have hu0 : u = 0 := Subsingleton.elim u 0
  have hval : b - algebraMap Base B (augB b) = 0 := congrArg Subtype.val hu0
  exact (sub_eq_zero.mp hval).symm

lemma h_indecomposable :
    TensorIndecomposable Base H (Bialgebra.counitAlgHom Base H) := by
  intro B C _ _ _ _ augB augC e haug
  have : Module.Free Base H := Module.Free.of_basis hBasis
  have : Module.Finite Base H := Module.Finite.of_basis hBasis
  -- Embed B into H with a retraction
  let iB : B →ₗ[Base] H :=
    (e.toLinearEquiv.toLinearMap).comp (TensorProduct.mk Base B C |>.flip 1)
  let rB : H →ₗ[Base] B :=
    (TensorProduct.rid Base B).toLinearMap.comp
      ((augC.toLinearMap.lTensor B).comp e.symm.toLinearEquiv.toLinearMap)
  have hrBiB : ∀ b : B, rB (iB b) = b := by
    intro b
    simp [iB, rB]
  have hrB_surj : Function.Surjective rB := fun b => ⟨iB b, hrBiB b⟩
  have hiB_inj : Function.Injective iB := Function.LeftInverse.injective hrBiB
  -- Embed C into H with a retraction
  let iC : C →ₗ[Base] H :=
    (e.toLinearEquiv.toLinearMap).comp (TensorProduct.mk Base B C 1)
  let rC : H →ₗ[Base] C :=
    (TensorProduct.lid Base C).toLinearMap.comp
      ((augB.toLinearMap.rTensor C).comp e.symm.toLinearEquiv.toLinearMap)
  have hrCiC : ∀ c : C, rC (iC c) = c := by
    intro c
    simp [iC, rC]
  have hrC_surj : Function.Surjective rC := fun c => ⟨iC c, hrCiC c⟩
  have hiC_inj : Function.Injective iC := Function.LeftInverse.injective hrCiC
  -- B and C are finite and torsion-free, hence free over the PID Base
  have : Module.Finite Base B := Module.Finite.of_surjective rB hrB_surj
  have : Module.Finite Base C := Module.Finite.of_surjective rC hrC_surj
  have : Module.IsTorsionFree Base B := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro s b hsb
    have h1 : s • iB b = 0 := by rw [← map_smul, hsb, map_zero]
    rcases smul_eq_zero.mp h1 with hs | hib
    · exact Or.inl hs
    · exact Or.inr (hiB_inj (by rw [hib, map_zero]))
  have : Module.IsTorsionFree Base C := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro s c hsc
    have h1 : s • iC c = 0 := by rw [← map_smul, hsc, map_zero]
    rcases smul_eq_zero.mp h1 with hs | hic
    · exact Or.inl hs
    · exact Or.inr (hiC_inj (by rw [hic, map_zero]))
  have : Module.Free Base B := Module.free_of_finite_type_torsion_free'
  have : Module.Free Base C := Module.free_of_finite_type_torsion_free'
  -- Kernels of augB and augC are also finite and free
  let IB := LinearMap.ker augB.toLinearMap
  let IC := LinearMap.ker augC.toLinearMap
  have : IsNoetherian Base B := isNoetherian_of_isNoetherianRing_of_finite Base B
  have : IsNoetherian Base C := isNoetherian_of_isNoetherianRing_of_finite Base C
  have : Module.Finite Base IB := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian IB)
  have : Module.Finite Base IC := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian IC)
  have : Module.IsTorsionFree Base IB := inferInstance
  have : Module.IsTorsionFree Base IC := inferInstance
  have : Module.Free Base IB := Module.free_of_finite_type_torsion_free'
  have : Module.Free Base IC := Module.free_of_finite_type_torsion_free'
  -- Compute finranks
  have hfinH : Module.finrank Base H = 4 := by
    rw [Module.finrank_eq_card_basis hBasis, Fintype.card_fin]
  have hprod : Module.finrank Base B * Module.finrank Base C = 4 := by
    rw [← Module.finrank_tensorProduct, LinearEquiv.finrank_eq e.toLinearEquiv, hfinH]
  have hfinB : Module.finrank Base B = 1 + Module.finrank Base IB := by
    rw [LinearEquiv.finrank_eq (aug_split_equiv augB), Module.finrank_prod, Module.finrank_self]
  have hfinC : Module.finrank Base C = 1 + Module.finrank Base IC := by
    rw [LinearEquiv.finrank_eq (aug_split_equiv augC), Module.finrank_prod, Module.finrank_self]
  by_cases hIB0 : Module.finrank Base IB = 0
  · exact Or.inl (ker_aug_finrank_zero_imp_surj augB hIB0)
  · by_cases hIC0 : Module.finrank Base IC = 0
    · exact Or.inr (ker_aug_finrank_zero_imp_surj augC hIC0)
    · -- Both kernels have rank 1
      have hIB_pos : 1 ≤ Module.finrank Base IB := Nat.pos_of_ne_zero hIB0
      have hIC_pos : 1 ≤ Module.finrank Base IC := Nat.pos_of_ne_zero hIC0
      have hIB1 : Module.finrank Base IB = 1 := by nlinarith
      have hIC1 : Module.finrank Base IC = 1 := by nlinarith
      let bB := Module.finBasisOfFinrankEq Base IB hIB1
      let bC := Module.finBasisOfFinrankEq Base IC hIC1
      let u : IB := bB 0
      let v : IC := bC 0
      have hu_span : ∀ w : IB, ∃ s : Base, w = s • u := by
        intro w
        refine ⟨bB.repr w 0, ?_⟩
        have := bB.sum_repr w
        rw [Fin.sum_univ_one] at this
        exact this.symm
      have hv_span : ∀ w : IC, ∃ s : Base, w = s • v := by
        intro w
        refine ⟨bC.repr w 0, ?_⟩
        have := bC.sum_repr w
        rw [Fin.sum_univ_one] at this
        exact this.symm
      have hu2_mem : u.1 * u.1 ∈ IB := by
        change augB (u.1 * u.1) = 0
        have hu0 : augB u.1 = 0 := u.2
        rw [map_mul, hu0, zero_mul]
      have hv2_mem : v.1 * v.1 ∈ IC := by
        change augC (v.1 * v.1) = 0
        have hv0 : augC v.1 = 0 := v.2
        rw [map_mul, hv0, zero_mul]
      obtain ⟨lam, hlam⟩ := hu_span ⟨u.1 * u.1, hu2_mem⟩
      obtain ⟨mu, hmu⟩ := hv_span ⟨v.1 * v.1, hv2_mem⟩
      have hu_sq : u.1 * u.1 = lam • u.1 := congrArg Subtype.val hlam
      have hv_sq : v.1 * v.1 = mu • v.1 := congrArg Subtype.val hmu
      let x : H := e (u.1 ⊗ₜ[Base] 1)
      let y : H := e (1 ⊗ₜ[Base] v.1)
      have hx0 : x.c0 = 0 := by
        have h := AlgHom.congr_fun haug (u.1 ⊗ₜ[Base] (1 : C))
        have hu0 : augB u.1 = 0 := u.2
        simpa [x, Bialgebra.counitAlgHom, Coalgebra.counit, counitLin, hu0] using h
      have hy0 : y.c0 = 0 := by
        have h := AlgHom.congr_fun haug ((1 : B) ⊗ₜ[Base] v.1)
        have hv0 : augC v.1 = 0 := v.2
        simpa [y, Bialgebra.counitAlgHom, Coalgebra.counit, counitLin, hv0] using h
      have hx_sq : x * x = lam • x := by
        change e (u.1 ⊗ₜ[Base] 1) * e (u.1 ⊗ₜ[Base] 1) = lam • e (u.1 ⊗ₜ[Base] 1)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hu_sq,
          ← TensorProduct.smul_tmul', map_smul]
      have hy_sq : y * y = mu • y := by
        change e (1 ⊗ₜ[Base] v.1) * e (1 ⊗ₜ[Base] v.1) = mu • e (1 ⊗ₜ[Base] v.1)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hv_sq,
          TensorProduct.tmul_smul, map_smul]
      have hx1 : x.c1 = 0 := sq_eq_smul_imp_c1_zero hx0 hx_sq
      have hy1 : y.c1 = 0 := sq_eq_smul_imp_c1_zero hy0 hy_sq
      have hxy1 : (x * y).c1 = 0 := by
        simp only [H.mul_c1, hx0, hy0, hx1, hy1, mul_zero, add_zero]
      have hall_c1 : ∀ z : B ⊗[Base] C, (e z).c1 = 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul b c =>
          obtain ⟨sb, hsb⟩ := hu_span ⟨b - algebraMap Base B (augB b), by
            change augB (b - algebraMap Base B (augB b)) = 0
            simp⟩
          obtain ⟨sc, hsc⟩ := hv_span ⟨c - algebraMap Base C (augC c), by
            change augC (c - algebraMap Base C (augC c)) = 0
            simp⟩
          have hb : b = algebraMap Base B (augB b) + sb • u.1 := by
            have := congrArg Subtype.val hsb
            exact eq_add_of_sub_eq' this
          have hc : c = algebraMap Base C (augC c) + sc • v.1 := by
            have := congrArg Subtype.val hsc
            exact eq_add_of_sub_eq' this
          rw [hb, hc, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add,
            map_add, map_add, map_add, H.add_c1, H.add_c1, H.add_c1]
          have hterm1 : (e (algebraMap Base B (augB b) ⊗ₜ[Base] algebraMap Base C (augC c))).c1 = 0 := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.smul_tmul_smul, map_smul]
            change (augB b * augC c) * (e (1 ⊗ₜ[Base] 1)).c1 = 0
            rw [← Algebra.TensorProduct.one_def, map_one]
            simp
          have hterm2 : (e (algebraMap Base B (augB b) ⊗ₜ[Base] (sc • v.1))).c1 = 0 := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul_smul, map_smul]
            simp [y, hy1]
          have hterm3 : (e ((sb • u.1) ⊗ₜ[Base] algebraMap Base C (augC c))).c1 = 0 := by
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul_smul, map_smul]
            simp [x, hx1]
          have hterm4 : (e ((sb • u.1) ⊗ₜ[Base] (sc • v.1))).c1 = 0 := by
            rw [TensorProduct.smul_tmul_smul, map_smul]
            have hmul : u.1 ⊗ₜ[Base] v.1 = (u.1 ⊗ₜ[Base] (1 : C)) * ((1 : B) ⊗ₜ[Base] v.1) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
            rw [hmul, map_mul]
            simp [x, y, hxy1]
          rw [hterm1, hterm2, hterm3, hterm4]
          simp
        | add z1 z2 ih1 ih2 =>
          rw [map_add, H.add_c1, ih1, ih2, add_zero]
      have hcontra := hall_c1 (e.symm e1)
      rw [e.apply_symm_apply] at hcontra
      simp only [e1] at hcontra
      exact (one_ne_zero hcontra).elim

noncomputable def hCounterexample : Counterexample where
  carrier := H
  ring := inferInstance
  hopf := inferInstance
  cocomm := inferInstance
  free := Module.Free.of_basis hBasis
  finite := Module.Finite.of_basis hBasis
  grading := hGrading
  not_monogenic := h_not_monogenic
  indecomposable := h_indecomposable

end OMA.P_mo_123053

theorem OMA.solution : type_of% @OMA.S_mo_123053.main :=
  ⟨OMA.P_mo_123053.hCounterexample⟩
