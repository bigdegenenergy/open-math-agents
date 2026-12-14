import OMAStatements.S_mo_308117

open OMA.S_mo_308117 AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace OMA.P_mo_308117

universe u

section Jacobson

lemma eq_zero_of_forall_isMaximal_mem (A : Type u) [CommRing A] [IsDomain A] [Algebra ℂ A]
    (hSmooth : Smooth (complexStructureMap A)) (a : A)
    (ha : ∀ I : Ideal A, I.IsMaximal → a ∈ I) : a = 0 := by
  haveI : Smooth (complexStructureMap A) := hSmooth
  have hLFT : LocallyOfFiniteType (complexStructureMap A) := inferInstance
  have hFT : RingHom.FiniteType ((algebraMap ℂ A).comp ULift.ringEquiv.toRingHom) := by
    rw [complexStructureMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hLFT
    exact hLFT
  have hJac : IsJacobsonRing A := hFT.isJacobsonRing
  obtain ⟨M, hM, hbot⟩ := (isJacobsonRing_iff_sInf_maximal.mp hJac) (Ideal.bot_prime (α := A))
  have ha_mem : a ∈ (⊥ : Ideal A) := by
    rw [hbot, Ideal.mem_sInf]
    intro I hIM
    rcases hM I hIM with hmax | rfl
    · exact ha I hmax
    · trivial
  exact Ideal.mem_bot.mp ha_mem

end Jacobson

section ExteriorDerivative

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

lemma ι_mul_comm_neg (x y : KaehlerDifferential A B) :
    ExteriorAlgebra.ι B x * ExteriorAlgebra.ι B y =
      -(ExteriorAlgebra.ι B y * ExteriorAlgebra.ι B x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := B) (x + y)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

lemma ι_mul_mem_exteriorPower {p : ℕ} (m : KaehlerDifferential A B) (ω : Forms A B p) :
    ExteriorAlgebra.ι B m * (ω : ExteriorAlgebra B (KaehlerDifferential A B)) ∈
      ⋀[B]^(p + 1) (KaehlerDifferential A B) := by
  have h1 : ExteriorAlgebra.ι B m ∈ (LinearMap.range (ExteriorAlgebra.ι B)) ^ 1 := by
    rw [pow_one]
    exact LinearMap.mem_range_self _ m
  have hmul := Submodule.mul_mem_mul h1 ω.2
  rw [← pow_add, add_comm] at hmul
  exact hmul

lemma mul_mem_exteriorPower_add {p q : ℕ} (η : Forms A B p) (ω : Forms A B q) :
    (η : ExteriorAlgebra B (KaehlerDifferential A B)) *
        (ω : ExteriorAlgebra B (KaehlerDifferential A B)) ∈
      ⋀[B]^(p + q) (KaehlerDifferential A B) := by
  have hmul := Submodule.mul_mem_mul η.2 ω.2
  rw [← pow_add] at hmul
  exact hmul

noncomputable def wedge1 {p : ℕ} (m : KaehlerDifferential A B) (ω : Forms A B p) :
    Forms A B (p + 1) :=
  ⟨ExteriorAlgebra.ι B m * ω.1, ι_mul_mem_exteriorPower A B m ω⟩

noncomputable def wedge2 {p : ℕ} (η : Forms A B 2) (ω : Forms A B p) :
    Forms A B (p + 2) :=
  ⟨η.1 * ω.1, by
    have h := mul_mem_exteriorPower_add A B η ω
    rwa [add_comm] at h⟩

@[local simp] lemma wedge1_coe {p : ℕ} (m : KaehlerDifferential A B) (ω : Forms A B p) :
    (wedge1 A B m ω : ExteriorAlgebra B (KaehlerDifferential A B)) =
      ExteriorAlgebra.ι B m * ω.1 := rfl

@[local simp] lemma wedge2_coe {p : ℕ} (η : Forms A B 2) (ω : Forms A B p) :
    (wedge2 A B η ω : ExteriorAlgebra B (KaehlerDifferential A B)) = η.1 * ω.1 := rfl

lemma wedge1_zero_left {p : ℕ} (ω : Forms A B p) : wedge1 A B 0 ω = 0 := by
  ext; simp

lemma wedge1_zero_right {p : ℕ} (m : KaehlerDifferential A B) : wedge1 A B m (0 : Forms A B p) = 0 := by
  ext; simp

lemma wedge1_add_left {p : ℕ} (m₁ m₂ : KaehlerDifferential A B) (ω : Forms A B p) :
    wedge1 A B (m₁ + m₂) ω = wedge1 A B m₁ ω + wedge1 A B m₂ ω := by
  ext; simp [add_mul]

lemma wedge1_add_right {p : ℕ} (m : KaehlerDifferential A B) (ω₁ ω₂ : Forms A B p) :
    wedge1 A B m (ω₁ + ω₂) = wedge1 A B m ω₁ + wedge1 A B m ω₂ := by
  ext; simp [mul_add]

lemma wedge1_smul_left {p : ℕ} (b : B) (m : KaehlerDifferential A B) (ω : Forms A B p) :
    wedge1 A B (b • m) ω = b • wedge1 A B m ω := by
  ext; simp [smul_mul_assoc]

lemma wedge1_smul_right {p : ℕ} (b : B) (m : KaehlerDifferential A B) (ω : Forms A B p) :
    wedge1 A B m (b • ω) = b • wedge1 A B m ω := by
  ext; simp [mul_smul_comm]

lemma wedge2_zero_left {p : ℕ} (ω : Forms A B p) : wedge2 A B 0 ω = 0 := by
  ext; simp

lemma wedge2_zero_right {p : ℕ} (η : Forms A B 2) : wedge2 A B η (0 : Forms A B p) = 0 := by
  ext; simp

lemma wedge2_add_left {p : ℕ} (η₁ η₂ : Forms A B 2) (ω : Forms A B p) :
    wedge2 A B (η₁ + η₂) ω = wedge2 A B η₁ ω + wedge2 A B η₂ ω := by
  ext; simp [add_mul]

lemma wedge2_add_right {p : ℕ} (η : Forms A B 2) (ω₁ ω₂ : Forms A B p) :
    wedge2 A B η (ω₁ + ω₂) = wedge2 A B η ω₁ + wedge2 A B η ω₂ := by
  ext; simp [mul_add]

lemma wedge2_smul_left {p : ℕ} (b : B) (η : Forms A B 2) (ω : Forms A B p) :
    wedge2 A B (b • η) ω = b • wedge2 A B η ω := by
  ext; simp [smul_mul_assoc]

lemma wedge2_smul_right {p : ℕ} (b : B) (η : Forms A B 2) (ω : Forms A B p) :
    wedge2 A B η (b • ω) = b • wedge2 A B η ω := by
  ext; simp [mul_smul_comm]

lemma vecTail_cons {α : Type*} {n : ℕ} (a : α) (b : Fin n → α) :
    Matrix.vecTail (Fin.cons a b) = b := funext fun _ => rfl

lemma wedge1_ιMulti {p : ℕ} (m : KaehlerDifferential A B) (v : Fin p → KaehlerDifferential A B) :
    wedge1 A B m (exteriorPower.ιMulti B p v) =
      exteriorPower.ιMulti B (p + 1) (Fin.cons m v) := by
  ext
  simp [ExteriorAlgebra.ιMulti_succ_apply, vecTail_cons]

lemma ι_mul_ιMulti_succAbove :
    ∀ {p : ℕ} (v : Fin (p + 1) → KaehlerDifferential A B) (k : Fin (p + 1)),
      ExteriorAlgebra.ι B (v k) * ExteriorAlgebra.ιMulti B p (v ∘ k.succAbove) =
        (-1 : B) ^ (k : ℕ) • ExteriorAlgebra.ιMulti B (p + 1) v
  | 0, v, k => by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply]
  | p + 1, v, k => by
    refine Fin.cases ?_ ?_ k
    · simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
    · intro j
      have hcomp : v ∘ j.succ.succAbove = Fin.cons (v 0) (Matrix.vecTail v ∘ j.succAbove) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [Fin.succAbove]
        · intro r
          simp [Fin.succ_succAbove_succ, Matrix.vecTail]
      rw [hcomp, ExteriorAlgebra.ιMulti_succ_apply]
      simp only [Fin.cons_zero, vecTail_cons]
      have hcomm := ι_mul_comm_neg A B (v j.succ) (v 0)
      rw [← mul_assoc, hcomm, neg_mul, mul_assoc]
      have ih := ι_mul_ιMulti_succAbove (Matrix.vecTail v) j
      change ExteriorAlgebra.ι B (v j.succ) * ExteriorAlgebra.ιMulti B p (Matrix.vecTail v ∘ j.succAbove) =
        (-1 : B) ^ (j : ℕ) • ExteriorAlgebra.ιMulti B (p + 1) (Matrix.vecTail v) at ih
      rw [ih, mul_smul_comm, ← neg_smul, ← neg_one_mul]
      rw [← ExteriorAlgebra.ιMulti_succ_apply (v := v)]
      simp only [Fin.val_succ, pow_succ']

lemma ιMulti_succAbove_cancel :
    ∀ {p : ℕ} (v : Fin (p + 1) → KaehlerDifferential A B) {j k : Fin (p + 1)},
      j < k → v j = v k →
        (-1 : B) ^ (j : ℕ) • ExteriorAlgebra.ιMulti B p (v ∘ j.succAbove) +
          (-1 : B) ^ (k : ℕ) • ExteriorAlgebra.ιMulti B p (v ∘ k.succAbove) = 0
  | 0, _, j, k, hjk, _ => by
    exact absurd hjk (by omega)
  | p + 1, v, j, k, hjk, hv => by
    revert hjk hv
    refine Fin.cases ?_ ?_ j
    · refine Fin.cases ?_ ?_ k
      · intro hlt _; exact absurd hlt (lt_irrefl _)
      · intro k' _ hv0
        have hcomp : v ∘ k'.succ.succAbove = Fin.cons (v 0) (Matrix.vecTail v ∘ k'.succAbove) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.succAbove]
          · intro r
            simp [Fin.succ_succAbove_succ, Matrix.vecTail]
        have h0 : v ∘ (0 : Fin (p + 2)).succAbove = Matrix.vecTail v := by
          ext r; simp [Matrix.vecTail]
        rw [h0, hcomp]
        simp only [Fin.val_zero, pow_zero, one_smul]
        rw [ExteriorAlgebra.ιMulti_succ_apply (v := Fin.cons (v 0) (Matrix.vecTail v ∘ k'.succAbove))]
        simp only [Fin.cons_zero, vecTail_cons]
        rw [hv0]
        have h1 := ι_mul_ιMulti_succAbove A B (Matrix.vecTail v) k'
        change ExteriorAlgebra.ι B (v k'.succ) * ExteriorAlgebra.ιMulti B p (Matrix.vecTail v ∘ k'.succAbove) =
          (-1 : B) ^ (k' : ℕ) • ExteriorAlgebra.ιMulti B (p + 1) (Matrix.vecTail v) at h1
        rw [h1, smul_smul, Fin.val_succ, pow_succ', mul_assoc, ← mul_pow]
        simp
    · intro j'
      refine Fin.cases ?_ ?_ k
      · intro hlt _; exact absurd hlt (Fin.not_lt_zero _)
      · intro k' hjk' hv'
        have hlt : j' < k' := Fin.succ_lt_succ_iff.mp hjk'
        have hcomp_j : v ∘ j'.succ.succAbove = Fin.cons (v 0) (Matrix.vecTail v ∘ j'.succAbove) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.succAbove]
          · intro r
            simp [Fin.succ_succAbove_succ, Matrix.vecTail]
        have hcomp_k : v ∘ k'.succ.succAbove = Fin.cons (v 0) (Matrix.vecTail v ∘ k'.succAbove) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.succAbove]
          · intro r
            simp [Fin.succ_succAbove_succ, Matrix.vecTail]
        rw [hcomp_j, hcomp_k, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply]
        simp only [Fin.cons_zero, vecTail_cons, Fin.val_succ, pow_succ', neg_one_mul, neg_smul]
        rw [← mul_smul_comm, ← mul_smul_comm, ← neg_add, ← mul_add]
        have ih := ιMulti_succAbove_cancel (Matrix.vecTail v) hlt hv'
        rw [ih, mul_zero, neg_zero]

structure ExtDerivTarget (p : ℕ) where
  fst : Forms A B p
  snd : Forms A B (p + 1)

namespace ExtDerivTarget

variable {A B}

lemma ext {p : ℕ} {x y : ExtDerivTarget A B p} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := by
  cases x; cases y; congr

noncomputable instance (p : ℕ) : AddCommGroup (ExtDerivTarget A B p) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc x y z := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := ext (zero_add _) (zero_add _)
  add_zero x := ext (add_zero _) (add_zero _)
  add_comm x y := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero x := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := ext
    (by change ((n + 1 : ℕ) : ℤ) • x.fst = (n : ℤ) • x.fst + x.fst
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change ((n + 1 : ℕ) : ℤ) • x.snd = (n : ℤ) • x.snd + x.snd
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext
    (by change Int.negSucc n • x.fst = -(((n + 1 : ℕ) : ℤ) • x.fst)
        rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • x.snd = -(((n + 1 : ℕ) : ℤ) • x.snd)
        rw [negSucc_zsmul, natCast_zsmul])

@[local simp] lemma zero_fst (p : ℕ) : (0 : ExtDerivTarget A B p).fst = 0 := rfl
@[local simp] lemma zero_snd (p : ℕ) : (0 : ExtDerivTarget A B p).snd = 0 := rfl
@[local simp] lemma add_fst {p : ℕ} (x y : ExtDerivTarget A B p) : (x + y).fst = x.fst + y.fst := rfl
@[local simp] lemma add_snd {p : ℕ} (x y : ExtDerivTarget A B p) : (x + y).snd = x.snd + y.snd := rfl

noncomputable instance moduleB (p : ℕ) : Module B (ExtDerivTarget A B p) where
  smul b x := ⟨b • x.fst, wedge1 A B (KaehlerDifferential.D A B b) x.fst + b • x.snd⟩
  one_smul x := ext (one_smul B x.fst) (by
    change wedge1 A B (KaehlerDifferential.D A B 1) x.fst + (1 : B) • x.snd = x.snd
    simp [wedge1_zero_left])
  mul_smul b₁ b₂ x := by
    apply ext
    · exact mul_smul b₁ b₂ x.fst
    · change wedge1 A B (KaehlerDifferential.D A B (b₁ * b₂)) x.fst + (b₁ * b₂) • x.snd =
        wedge1 A B (KaehlerDifferential.D A B b₁) (b₂ • x.fst) +
          b₁ • (wedge1 A B (KaehlerDifferential.D A B b₂) x.fst + b₂ • x.snd)
      rw [Derivation.leibniz, wedge1_add_left, wedge1_smul_left, wedge1_smul_left,
        wedge1_smul_right, smul_add, mul_smul]
      abel
  smul_zero b := ext (smul_zero b) (by
    change wedge1 A B (KaehlerDifferential.D A B b) (0 : Forms A B p) + b • (0 : Forms A B (p + 1)) = 0
    simp [wedge1_zero_right])
  smul_add b x y := by
    apply ext
    · exact smul_add b x.fst y.fst
    · change wedge1 A B (KaehlerDifferential.D A B b) (x.fst + y.fst) + b • (x.snd + y.snd) =
        (wedge1 A B (KaehlerDifferential.D A B b) x.fst + b • x.snd) +
          (wedge1 A B (KaehlerDifferential.D A B b) y.fst + b • y.snd)
      rw [wedge1_add_right, smul_add]
      abel
  add_smul b₁ b₂ x := by
    apply ext
    · exact add_smul b₁ b₂ x.fst
    · change wedge1 A B (KaehlerDifferential.D A B (b₁ + b₂)) x.fst + (b₁ + b₂) • x.snd =
        (wedge1 A B (KaehlerDifferential.D A B b₁) x.fst + b₁ • x.snd) +
          (wedge1 A B (KaehlerDifferential.D A B b₂) x.fst + b₂ • x.snd)
      rw [map_add, wedge1_add_left, add_smul]
      abel
  zero_smul x := ext (zero_smul B x.fst) (by
    change wedge1 A B (KaehlerDifferential.D A B 0) x.fst + (0 : B) • x.snd = 0
    simp [wedge1_zero_left])

@[local simp] lemma smul_fst {p : ℕ} (b : B) (x : ExtDerivTarget A B p) :
    (b • x).fst = b • x.fst := rfl

@[local simp] lemma smul_snd {p : ℕ} (b : B) (x : ExtDerivTarget A B p) :
    (b • x).snd = wedge1 A B (KaehlerDifferential.D A B b) x.fst + b • x.snd := rfl

noncomputable instance moduleA (p : ℕ) : Module A (ExtDerivTarget A B p) :=
  Module.compHom (ExtDerivTarget A B p) (algebraMap A B)

instance isScalarTower (p : ℕ) : IsScalarTower A B (ExtDerivTarget A B p) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

@[local simp] lemma smul_A_fst {p : ℕ} (a : A) (x : ExtDerivTarget A B p) :
    (a • x).fst = a • x.fst := by
  change (algebraMap A B a • x).fst = a • x.fst
  rw [smul_fst, algebraMap_smul]

@[local simp] lemma smul_A_snd {p : ℕ} (a : A) (x : ExtDerivTarget A B p) :
    (a • x).snd = a • x.snd := by
  change (algebraMap A B a • x).snd = a • x.snd
  rw [smul_snd, Derivation.map_algebraMap, wedge1_zero_left, zero_add, algebraMap_smul]

end ExtDerivTarget

noncomputable def der1 : Derivation A B (ExtDerivTarget A B 1) where
  toFun b := ⟨exteriorPower.ιMulti B 1 ![KaehlerDifferential.D A B b], 0⟩
  map_add' b₁ b₂ := by
    apply ExtDerivTarget.ext
    · ext
      simp [ExtDerivTarget.add_fst, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply]
    · simp [ExtDerivTarget.add_snd]
  map_smul' a b := by
    apply ExtDerivTarget.ext
    · ext
      simp [ExtDerivTarget.smul_A_fst, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply]
    · simp [ExtDerivTarget.smul_A_snd]
  map_one_eq_zero' := by
    apply ExtDerivTarget.ext
    · ext
      simp [ExtDerivTarget.zero_fst, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply]
    · rfl
  leibniz' b₁ b₂ := by
    apply ExtDerivTarget.ext
    · ext
      simp [ExtDerivTarget.add_fst, ExtDerivTarget.smul_fst, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_zero_apply, Derivation.leibniz]
    · ext
      change (0 : Forms A B 2).1 =
        ((wedge1 A B (KaehlerDifferential.D A B b₁)
            (exteriorPower.ιMulti B 1 ![KaehlerDifferential.D A B b₂]) + b₁ • (0 : Forms A B 2)) +
          (wedge1 A B (KaehlerDifferential.D A B b₂)
            (exteriorPower.ιMulti B 1 ![KaehlerDifferential.D A B b₁]) + b₂ • (0 : Forms A B 2))).1
      simp only [smul_zero, add_zero, Submodule.coe_add, wedge1_coe,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_zero_apply, Matrix.cons_val_zero, mul_one, ZeroMemClass.coe_zero]
      rw [ι_mul_comm_neg A B (KaehlerDifferential.D A B b₂) (KaehlerDifferential.D A B b₁),
        add_neg_cancel]

noncomputable def d1Target : KaehlerDifferential A B →ₗ[B] ExtDerivTarget A B 1 :=
  (der1 A B).liftKaehlerDifferential

lemma d1Target_D (b : B) :
    d1Target A B (KaehlerDifferential.D A B b) =
      ⟨exteriorPower.ιMulti B 1 ![KaehlerDifferential.D A B b], 0⟩ :=
  Derivation.liftKaehlerDifferential_comp_D (der1 A B) b

lemma d1Target_fst (ω : KaehlerDifferential A B) :
    (d1Target A B ω).fst = exteriorPower.ιMulti B 1 ![ω] := by
  have h : LinearMap.comp
      ({ toFun := fun x : ExtDerivTarget A B 1 => x.fst
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : ExtDerivTarget A B 1 →ₗ[B] Forms A B 1)
      (d1Target A B) =
      ({ toFun := fun m => exteriorPower.ιMulti B 1 ![m]
         map_add' := fun m₁ m₂ => by
           ext; simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply]
         map_smul' := fun b m => by
           ext; simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply] } :
        KaehlerDifferential A B →ₗ[B] Forms A B 1) := by
    apply Derivation.liftKaehlerDifferential_unique
    ext b
    simp [d1Target_D]
  exact LinearMap.congr_fun h ω

noncomputable def d1 (ω : KaehlerDifferential A B) : Forms A B 2 :=
  (d1Target A B ω).snd

lemma d1_D (b : B) : d1 A B (KaehlerDifferential.D A B b) = 0 := by
  simp [d1, d1Target_D]

lemma d1_add (ω₁ ω₂ : KaehlerDifferential A B) :
    d1 A B (ω₁ + ω₂) = d1 A B ω₁ + d1 A B ω₂ := by
  rw [d1, map_add]; rfl

lemma d1_smul (b : B) (ω : KaehlerDifferential A B) :
    d1 A B (b • ω) =
      wedge1 A B (KaehlerDifferential.D A B b) (exteriorPower.ιMulti B 1 ![ω]) +
        b • d1 A B ω := by
  rw [d1, map_smul, ExtDerivTarget.smul_snd, d1Target_fst]; rfl

noncomputable def extDerivAltZero :
    AlternatingMap B (KaehlerDifferential A B) (ExtDerivTarget A B 0) (Fin 0) where
  toFun v := ⟨exteriorPower.ιMulti B 0 v, 0⟩
  map_update_add' _ i := Fin.elim0 i
  map_update_smul' _ i := Fin.elim0 i
  map_eq_zero_of_eq' _ i := Fin.elim0 i

noncomputable def extDerivAltSuccFun (p : ℕ) (v : Fin (p + 1) → KaehlerDifferential A B) :
    ExtDerivTarget A B (p + 1) :=
  ⟨exteriorPower.ιMulti B (p + 1) v,
   ∑ i : Fin (p + 1), (-1 : B) ^ (i : ℕ) •
     wedge2 A B (d1 A B (v i)) (exteriorPower.ιMulti B p (v ∘ i.succAbove))⟩

lemma extDerivAltSucc_add (p : ℕ) [inst : DecidableEq (Fin (p + 1))]
    (v : Fin (p + 1) → KaehlerDifferential A B) (k : Fin (p + 1)) (x y : KaehlerDifferential A B) :
    extDerivAltSuccFun A B p (Function.update v k (x + y)) =
      extDerivAltSuccFun A B p (Function.update v k x) +
        extDerivAltSuccFun A B p (Function.update v k y) := by
  obtain rfl : inst = instDecidableEqFin (p + 1) := Subsingleton.elim _ _
  apply ExtDerivTarget.ext
  · exact (exteriorPower.ιMulti B (p + 1)).map_update_add v k x y
  · simp only [extDerivAltSuccFun, ExtDerivTarget.add_snd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : i = k
    · subst hik
      have hcomp : ∀ z, Function.update v i z ∘ i.succAbove = v ∘ i.succAbove := by
        intro z; ext r; exact Function.update_of_ne (Fin.succAbove_ne i r) z v
      simp only [Function.update_self, hcomp, d1_add, wedge2_add_left, smul_add]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
      have hcomp : ∀ z, Function.update v k z ∘ i.succAbove =
          Function.update (v ∘ i.succAbove) r z := by
        intro z; ext s
        by_cases hs : s = r
        · subst hs; simp [hr]
        · have hne : i.succAbove s ≠ k := by
            rw [← hr]; exact (Fin.succAbove_right_injective.ne hs)
          simp [Function.update_of_ne hne, Function.update_of_ne hs]
      simp only [Function.update_of_ne hik, hcomp,
        (exteriorPower.ιMulti B p).map_update_add, wedge2_add_right, smul_add]

lemma extDerivAltSucc_smul (p : ℕ) [inst : DecidableEq (Fin (p + 1))]
    (v : Fin (p + 1) → KaehlerDifferential A B) (k : Fin (p + 1)) (b : B)
    (x : KaehlerDifferential A B) :
    extDerivAltSuccFun A B p (Function.update v k (b • x)) =
      b • extDerivAltSuccFun A B p (Function.update v k x) := by
  obtain rfl : inst = instDecidableEqFin (p + 1) := Subsingleton.elim _ _
  apply ExtDerivTarget.ext
  · exact (exteriorPower.ιMulti B (p + 1)).map_update_smul v k b x
  · simp only [extDerivAltSuccFun, ExtDerivTarget.smul_snd, Finset.smul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hcomp_k : ∀ z, Function.update v k z ∘ k.succAbove = v ∘ k.succAbove := by
      intro z; ext r; exact Function.update_of_ne (Fin.succAbove_ne k r) z v
    have hterm_k :
        (-1 : B) ^ (k : ℕ) •
          wedge2 A B (d1 A B (Function.update v k (b • x) k))
            (exteriorPower.ιMulti B p (Function.update v k (b • x) ∘ k.succAbove)) =
        wedge1 A B (KaehlerDifferential.D A B b)
          (exteriorPower.ιMulti B (p + 1) (Function.update v k x)) +
        b • ((-1 : B) ^ (k : ℕ) •
          wedge2 A B (d1 A B (Function.update v k x k))
            (exteriorPower.ιMulti B p (Function.update v k x ∘ k.succAbove))) := by
      rw [Function.update_self, Function.update_self, hcomp_k, hcomp_k, d1_smul,
        wedge2_add_left, wedge2_smul_left, smul_add, smul_comm ((-1 : B) ^ (k : ℕ)) b]
      congr 1
      ext
      simp only [Submodule.coe_smul_of_tower, wedge2_coe, wedge1_coe,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_zero_apply, Matrix.cons_val_zero, mul_one, mul_assoc]
      have hvx : Function.update v k x ∘ k.succAbove = v ∘ k.succAbove := hcomp_k x
      have h1 := ι_mul_ιMulti_succAbove A B (Function.update v k x) k
      rw [Function.update_self, hvx] at h1
      rw [h1, mul_smul_comm, smul_smul, ← mul_pow]
      simp
    rw [hterm_k]
    refine (add_assoc _ _ _).trans (congrArg _ (congrArg _ ?_))
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hik.symm
    have hcomp : ∀ z, Function.update v k z ∘ i.succAbove =
        Function.update (v ∘ i.succAbove) r z := by
      intro z; ext s
      by_cases hs : s = r
      · subst hs; simp [hr]
      · have hne : i.succAbove s ≠ k := by
          rw [← hr]; exact (Fin.succAbove_right_injective.ne hs)
        simp [Function.update_of_ne hne, Function.update_of_ne hs]
    simp only [Function.update_of_ne hik, hcomp,
      (exteriorPower.ιMulti B p).map_update_smul, wedge2_smul_right,
      smul_comm ((-1 : B) ^ (i : ℕ)) b]

lemma extDerivAltSucc_eq (p : ℕ) (v : Fin (p + 1) → KaehlerDifferential A B)
    (j k : Fin (p + 1)) (hv : v j = v k) (hjk : j ≠ k) :
    extDerivAltSuccFun A B p v = 0 := by
  apply ExtDerivTarget.ext
  · exact (exteriorPower.ιMulti B (p + 1)).map_eq_zero_of_eq v hv hjk
  · simp only [extDerivAltSuccFun, ExtDerivTarget.zero_snd]
    have hzero : ∀ i : Fin (p + 1), i ≠ j → i ≠ k →
        (-1 : B) ^ (i : ℕ) •
          wedge2 A B (d1 A B (v i)) (exteriorPower.ιMulti B p (v ∘ i.succAbove)) = 0 := by
      intro i hij hik
      obtain ⟨r₁, hr₁⟩ := Fin.exists_succAbove_eq hij.symm
      obtain ⟨r₂, hr₂⟩ := Fin.exists_succAbove_eq hik.symm
      have hrne : r₁ ≠ r₂ := by
        intro h; apply hjk; rw [← hr₁, ← hr₂, h]
      have hveq : (v ∘ i.succAbove) r₁ = (v ∘ i.succAbove) r₂ := by
        simp [hr₁, hr₂, hv]
      rw [(exteriorPower.ιMulti B p).map_eq_zero_of_eq _ hveq hrne,
        wedge2_zero_right, smul_zero]
    rw [← Finset.sum_subset (s₁ := {j, k}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hjk]
      ext
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, wedge2_coe,
        exteriorPower.ιMulti_apply_coe, ZeroMemClass.coe_zero, ← hv, ← mul_smul_comm]
      rw [← mul_add]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [ιMulti_succAbove_cancel A B v hlt hv, mul_zero]
      · rw [add_comm, ιMulti_succAbove_cancel A B v hgt hv.symm, mul_zero]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i hi.1 hi.2

noncomputable def extDerivAltSucc (p : ℕ) :
    AlternatingMap B (KaehlerDifferential A B) (ExtDerivTarget A B (p + 1)) (Fin (p + 1)) where
  toFun := extDerivAltSuccFun A B p
  map_update_add' := extDerivAltSucc_add A B p
  map_update_smul' := extDerivAltSucc_smul A B p
  map_eq_zero_of_eq' := extDerivAltSucc_eq A B p

noncomputable def extDerivAlt :
    (p : ℕ) → AlternatingMap B (KaehlerDifferential A B) (ExtDerivTarget A B p) (Fin p)
  | 0 => extDerivAltZero A B
  | p + 1 => extDerivAltSucc A B p

noncomputable def extDeriv (p : ℕ) : Forms A B p →ₗ[A] Forms A B (p + 1) :=
  let L := exteriorPower.alternatingMapLinearEquiv (extDerivAlt A B p)
  { toFun := fun ω => (L ω).snd
    map_add' := fun ω₁ ω₂ => by rw [map_add]; rfl
    map_smul' := fun a ω => by
      change (L (a • ω)).snd = a • (L ω).snd
      rw [← algebraMap_smul B a ω, L.map_smul, ExtDerivTarget.smul_snd,
        Derivation.map_algebraMap, wedge1_zero_left, zero_add, algebraMap_smul] }

lemma extDeriv_smul_ιMulti_D (p : ℕ) (b : B) (f : Fin p → B) :
    extDeriv A B p (b • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ f)) =
      exteriorPower.ιMulti B (p + 1) (KaehlerDifferential.D A B ∘ Fin.cons b f) := by
  let L := exteriorPower.alternatingMapLinearEquiv (extDerivAlt A B p)
  change (L (b • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ f))).snd = _
  rw [L.map_smul]
  have hL : L (exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ f)) =
      ⟨exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ f), 0⟩ := by
    have hcomp := exteriorPower.alternatingMapLinearEquiv_comp_ιMulti (extDerivAlt A B p)
    have happ := AlternatingMap.congr_fun hcomp (KaehlerDifferential.D A B ∘ f)
    change L (exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ f)) = _ at happ
    rw [happ]
    cases p with
    | zero => rfl
    | succ p' =>
      rw [extDerivAlt]
      apply ExtDerivTarget.ext
      · rfl
      · change ∑ i : Fin (p' + 1), (-1 : B) ^ (i : ℕ) •
            wedge2 A B (d1 A B (KaehlerDifferential.D A B (f i)))
              (exteriorPower.ιMulti B p' ((KaehlerDifferential.D A B ∘ f) ∘ i.succAbove)) = 0
        simp only [d1_D, wedge2_zero_left, smul_zero, Finset.sum_const_zero]
  rw [hL, ExtDerivTarget.smul_snd, smul_zero, add_zero, wedge1_ιMulti]
  congr 1
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

lemma forms_span_eq_top (p : ℕ) :
    Submodule.span A (Set.range fun c : B × (Fin p → B) =>
      c.1 • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ c.2)) = ⊤ := by
  rw [eq_top_iff]
  intro ω _
  have hB : Submodule.span B
      (exteriorPower.ιMulti B p '' {a | Set.range a ⊆ Set.range (KaehlerDifferential.D A B)}) =
      ⊤ :=
    exteriorPower.ιMulti_span_of_span B p (KaehlerDifferential A B)
      (KaehlerDifferential.span_range_derivation A B)
  have hmem : ω ∈ Submodule.span B
      (exteriorPower.ιMulti B p '' {a | Set.range a ⊆ Set.range (KaehlerDifferential.D A B)}) := by
    rw [hB]; trivial
  refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
    ?_ hmem
  · rintro _ ⟨a, ha, rfl⟩
    have hf : ∀ i, ∃ b : B, KaehlerDifferential.D A B b = a i := fun i => ha ⟨i, rfl⟩
    choose f hf using hf
    have ha' : a = KaehlerDifferential.D A B ∘ f := funext fun i => (hf i).symm
    rw [ha', ← one_smul B (exteriorPower.ιMulti B p _)]
    exact Submodule.subset_span ⟨(1, f), rfl⟩
  · intro b x _ hx
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [smul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun a _ _ h₁ => by rw [smul_comm]; exact Submodule.smul_mem _ a h₁) hx
    rintro _ ⟨⟨c, f⟩, rfl⟩
    rw [smul_smul]
    exact Submodule.subset_span ⟨(b * c, f), rfl⟩

lemma mem_exteriorDifferentialGraph_iff (p : ℕ) (ω : Forms A B p) (η : Forms A B (p + 1)) :
    (ω, η) ∈ exteriorDifferentialGraph A B p ↔ η = extDeriv A B p ω := by
  constructor
  · intro h
    have hgen : ∀ z ∈ exteriorDifferentialGraph A B p, z.2 = extDeriv A B p z.1 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨⟨b, f⟩, rfl⟩
        exact (extDeriv_smul_ιMulti_D A B p b f).symm
      · simp
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro a x _ hx
        simp [hx]
    exact hgen (ω, η) h
  · rintro rfl
    have hmem : ω ∈ Submodule.span A (Set.range fun c : B × (Fin p → B) =>
        c.1 • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ c.2)) := by
      rw [forms_span_eq_top A B p]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨⟨b, f⟩, rfl⟩
      rw [extDeriv_smul_ιMulti_D]
      exact Submodule.subset_span ⟨(b, f), rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem (exteriorDifferentialGraph A B p)
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ a hx

lemma extDeriv_comp_extDeriv (p : ℕ) (ω : Forms A B p) :
    extDeriv A B (p + 1) (extDeriv A B p ω) = 0 := by
  have hmem : ω ∈ Submodule.span A (Set.range fun c : B × (Fin p → B) =>
      c.1 • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ c.2)) := by
    rw [forms_span_eq_top A B p]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by simp [hx, hy])
    (fun a _ _ hx => by simp [hx]) hmem
  rintro _ ⟨⟨b, f⟩, rfl⟩
  rw [extDeriv_smul_ιMulti_D, ← one_smul B (exteriorPower.ιMulti B (p + 1) _),
    extDeriv_smul_ιMulti_D]
  have h0 : (KaehlerDifferential.D A B ∘ Fin.cons (1 : B) (Fin.cons b f)) 0 = 0 := by
    simp
  exact (exteriorPower.ιMulti B (p + 2)).map_coord_zero 0 h0

lemma formsMap_smul_ιMulti_D {C : Type u} [CommRing C] [Algebra A C] (p : ℕ)
    (r : B →+* C) (hr : ∀ a, r (algebraMap A B a) = algebraMap A C a)
    (b : B) (f : Fin p → B) :
    formsMap A B p r hr (b • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ f)) =
      r b • exteriorPower.ιMulti C p (KaehlerDifferential.D A C ∘ r ∘ f) := by
  let : Algebra B C := r.toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a => (hr a).symm
  unfold formsMap
  simp only [LinearMap.coe_restrictScalars]
  rw [LinearMap.map_smul]
  let w : AlternatingMap B (KaehlerDifferential A C) (Forms A C p) (Fin p) :=
    { toMultilinearMap := (exteriorPower.ιMulti C p).toMultilinearMap.restrictScalars B
      map_eq_zero_of_eq' := fun v i j h hij =>
        (exteriorPower.ιMulti C p).map_eq_zero_of_eq v h hij }
  have hcomp := exteriorPower.alternatingMapLinearEquiv_comp_ιMulti
    (w.compLinearMap (KaehlerDifferential.map A A B C))
  have happ := AlternatingMap.congr_fun hcomp (KaehlerDifferential.D A B ∘ f)
  change exteriorPower.alternatingMapLinearEquiv _
      (exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ f)) = _ at happ
  rw [happ]
  change algebraMap B C b • exteriorPower.ιMulti C p
      (fun i => KaehlerDifferential.map A A B C (KaehlerDifferential.D A B (f i))) = _
  congr 1
  congr 1
  ext i
  exact KaehlerDifferential.map_D A A B C (f i)

lemma formsMap_extDeriv {C : Type u} [CommRing C] [Algebra A C] (p : ℕ)
    (r : B →+* C) (hr : ∀ a, r (algebraMap A B a) = algebraMap A C a) (ω : Forms A B p) :
    formsMap A B (p + 1) r hr (extDeriv A B p ω) =
      extDeriv A C p (formsMap A B p r hr ω) := by
  have hmem : ω ∈ Submodule.span A (Set.range fun c : B × (Fin p → B) =>
      c.1 • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ c.2)) := by
    rw [forms_span_eq_top A B p]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by simp [hx, hy])
    (fun a _ _ hx => by simp [hx]) hmem
  rintro _ ⟨⟨b, f⟩, rfl⟩
  rw [extDeriv_smul_ιMulti_D, formsMap_smul_ιMulti_D, extDeriv_smul_ιMulti_D,
    ← one_smul B (exteriorPower.ιMulti B (p + 1) _), formsMap_smul_ιMulti_D, map_one, one_smul]
  congr 1
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

lemma formsMap_comp {C D : Type u} [CommRing C] [Algebra A C] [CommRing D] [Algebra A D] (p : ℕ)
    (r₁ : B →+* C) (hr₁ : ∀ a, r₁ (algebraMap A B a) = algebraMap A C a)
    (r₂ : C →+* D) (hr₂ : ∀ a, r₂ (algebraMap A C a) = algebraMap A D a)
    (ω : Forms A B p) :
    formsMap A C p r₂ hr₂ (formsMap A B p r₁ hr₁ ω) =
      formsMap A B p (r₂.comp r₁) (fun a => by simp [hr₁, hr₂]) ω := by
  have hmem : ω ∈ Submodule.span A (Set.range fun c : B × (Fin p → B) =>
      c.1 • exteriorPower.ιMulti B p (KaehlerDifferential.D A B ∘ c.2)) := by
    rw [forms_span_eq_top A B p]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy => by simp [hx, hy])
    (fun a _ _ hx => by simp [hx]) hmem
  rintro _ ⟨⟨b, f⟩, rfl⟩
  rw [formsMap_smul_ιMulti_D, formsMap_smul_ιMulti_D, formsMap_smul_ιMulti_D]
  rfl

end ExteriorDerivative

section DoubleComplex

variable {A : Type u} [CommRing A]
variable {X : Scheme.{u}} {N : ℕ}
variable (f : X ⟶ Spec (CommRingCat.of A)) (U : Fin (N + 1) → X.Opens)

noncomputable def horizDiff (p q : ℕ) : Cech f U p q →ₗ[A] Cech f U (p + 1) q :=
  LinearMap.pi fun J =>
    letI := sectionAlgebra f (intersection U J)
    (extDeriv A (sections (intersection U J)) p).comp
      (LinearMap.proj (R := A) (φ := fun K => localForms f (intersection U K) p) J)

lemma horizDiff_apply (p q : ℕ) (x : Cech f U p q) (J : CechIndex N q) :
    horizDiff f U p q x J =
      letI := sectionAlgebra f (intersection U J)
      extDeriv A (sections (intersection U J)) p (x J) := rfl

lemma horizontal_iff (p q : ℕ) (x : Cech f U p q) (y : Cech f U (p + 1) q) :
    horizontal f U p q x y ↔ y = horizDiff f U p q x := by
  constructor
  · intro h
    funext J
    let := sectionAlgebra f (intersection U J)
    exact (mem_exteriorDifferentialGraph_iff A (sections (intersection U J)) p (x J) (y J)).mp (h J)
  · rintro rfl J
    let := sectionAlgebra f (intersection U J)
    exact (mem_exteriorDifferentialGraph_iff A (sections (intersection U J)) p (x J) _).mpr rfl

lemma horizDiff_comp_horizDiff (p q : ℕ) (x : Cech f U p q) :
    horizDiff f U (p + 1) q (horizDiff f U p q x) = 0 := by
  funext J
  let := sectionAlgebra f (intersection U J)
  exact extDeriv_comp_extDeriv A (sections (intersection U J)) p (x J)

lemma restriction_comp_extDeriv (p : ℕ) {V W : X.Opens} (e : W ≤ V) (ω : localForms f V p) :
    letI := sectionAlgebra f V
    letI := sectionAlgebra f W
    restriction f (p + 1) e (extDeriv A (sections V) p ω) =
      extDeriv A (sections W) p (restriction f p e ω) := by
  let := sectionAlgebra f V
  let := sectionAlgebra f W
  unfold restriction
  exact formsMap_extDeriv A (sections V) p _ _ ω

lemma cechDifferential_comp_horizDiff (p q : ℕ) (x : Cech f U p q) :
    cechDifferential f U (p + 1) q (horizDiff f U p q x) =
      horizDiff f U p (q + 1) (cechDifferential f U p q x) := by
  funext J
  let := sectionAlgebra f (intersection U J)
  simp only [cechDifferential, horizDiff_apply, LinearMap.pi_apply, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact restriction_comp_extDeriv f p (intersection_face_le U J i) (x (face J i))

lemma restriction_comp_restriction (p : ℕ) {V₁ V₂ V₃ : X.Opens} (e₁ : V₂ ≤ V₁) (e₂ : V₃ ≤ V₂)
    (ω : localForms f V₁ p) :
    restriction f p e₂ (restriction f p e₁ ω) = restriction f p (e₂.trans e₁) ω := by
  let := sectionAlgebra f V₁
  let := sectionAlgebra f V₂
  let := sectionAlgebra f V₃
  unfold restriction
  rw [formsMap_comp]
  have hmap : (X.presheaf.map (homOfLE e₂).op).hom.comp (X.presheaf.map (homOfLE e₁).op).hom =
      (X.presheaf.map (homOfLE (e₂.trans e₁)).op).hom := by
    have hc : X.presheaf.map (homOfLE e₁).op ≫ X.presheaf.map (homOfLE e₂).op =
        X.presheaf.map (homOfLE (e₂.trans e₁)).op := by
      rw [← Functor.map_comp]; rfl
    exact congrArg CommRingCat.Hom.hom hc
  have hfm : ∀ (r₁ r₂ : sections V₁ →+* sections V₃)
      (hr₁ : ∀ a, r₁ (algebraMap A (sections V₁) a) = algebraMap A (sections V₃) a)
      (hr₂ : ∀ a, r₂ (algebraMap A (sections V₁) a) = algebraMap A (sections V₃) a),
      r₁ = r₂ → formsMap A (sections V₁) p r₁ hr₁ ω = formsMap A (sections V₁) p r₂ hr₂ ω := by
    rintro r₁ _ hr₁ hr₂ rfl; rfl
  exact hfm _ _ _ _ hmap

lemma face_face_comm {q : ℕ} (J : CechIndex N (q + 2))
    (i : Fin (q + 3)) (j : Fin (q + 2)) (hij : i.val ≤ j.val) :
    face (face J i) j = face (face J j.succ) (i.castPred (by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega)) := by
  refine DFunLike.ext _ _ fun k => ?_
  change J (i.succAbove (j.succAbove k)) = J (j.succ.succAbove ((i.castPred _).succAbove k))
  congr 1
  simp only [Fin.succAbove]
  split_ifs <;> simp_all [Fin.ext_iff, Fin.lt_def, Fin.coe_castPred, Fin.val_castSucc, Fin.val_succ] <;> omega

lemma cechDifferential_comp_cechDifferential (p q : ℕ) (x : Cech f U p q) :
    cechDifferential f U p (q + 1) (cechDifferential f U p q x) = 0 := by
  funext J
  simp only [cechDifferential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply]
  have h1 : ∀ i : Fin (q + 3),
      restriction f p (intersection_face_le U J i)
        (∑ j : Fin (q + 2), (-1 : A) ^ (j : ℕ) •
          restriction f p (intersection_face_le U (face J i) j) (x (face (face J i) j))) =
      ∑ j : Fin (q + 2), (-1 : A) ^ (j : ℕ) •
        restriction f p ((intersection_face_le U J i).trans (intersection_face_le U (face J i) j))
          (x (face (face J i) j)) := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, restriction_comp_restriction]
  simp_rw [h1, Finset.smul_sum, smul_smul]
  let T : Fin (q + 3) × Fin (q + 2) → localForms f (intersection U J) p := fun ij =>
    ((-1 : A) ^ (ij.1 : ℕ) * (-1 : A) ^ (ij.2 : ℕ)) •
      restriction f p
        ((intersection_face_le U J ij.1).trans (intersection_face_le U (face J ij.1) ij.2))
        (x (face (face J ij.1) ij.2))
  change ∑ i : Fin (q + 3), ∑ j : Fin (q + 2), T (i, j) = 0
  rw [← Fintype.sum_prod_type']
  let S₁ : Finset (Fin (q + 3) × Fin (q + 2)) := Finset.univ.filter fun ij => ij.1.val ≤ ij.2.val
  let S₂ : Finset (Fin (q + 3) × Fin (q + 2)) := Finset.univ.filter fun ij => ¬ ij.1.val ≤ ij.2.val
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ij => ij.1.val ≤ ij.2.val)]
  have hbij : ∑ ij ∈ S₂, T ij = ∑ ij ∈ S₁, -T ij := by
    refine Finset.sum_bij (fun ij h => (ij.2.castSucc, ij.1.pred (by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h
      intro h0; rw [h0] at h; simp at h))) ?_ ?_ ?_ ?_
    · intro ij h
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred]
      omega
    · intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      ext
      · have h1 := congrArg Fin.val hab.2
        simp only [Fin.val_pred] at h1
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha hb
        omega
      · have h2 := congrArg Fin.val hab.1
        simpa using h2
    · intro ab hab
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      refine ⟨(ab.2.succ, ab.1.castPred (by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega)), ?_, ?_⟩
      · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
          Fin.val_succ, Fin.coe_castPred]
        omega
      · ext <;> simp
    · intro ij h
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h
      let i' : Fin (q + 3) := ij.2.castSucc
      let j' : Fin (q + 2) := ij.1.pred (by intro h0; rw [h0] at h; simp at h)
      have hij' : i'.val ≤ j'.val := by
        simp only [i', j', Fin.val_castSucc, Fin.val_pred]; omega
      have hcomm := face_face_comm J i' j' hij'
      have hsucc : j'.succ = ij.1 := Fin.succ_pred _ _
      have hcast : i'.castPred (by
          intro h; have hv := congrArg Fin.val h; simp [i'] at hv; omega) = ij.2 := by
        ext; simp [i']
      rw [hsucc, hcast] at hcomm
      have hsign : (-1 : A) ^ (ij.1 : ℕ) * (-1 : A) ^ (ij.2 : ℕ) =
          -((-1 : A) ^ (i' : ℕ) * (-1 : A) ^ (j' : ℕ)) := by
        rw [← hsucc, Fin.val_succ, pow_succ]
        simp only [i', Fin.val_castSucc]
        ring
      change T ij = -T (i', j')
      simp only [T, hsign, neg_smul]
      congr 2
      have hrest : ∀ (K₁ K₂ : CechIndex N q) (e₁ : intersection U J ≤ intersection U K₁)
          (e₂ : intersection U J ≤ intersection U K₂), K₁ = K₂ →
          restriction f p e₁ (x K₁) = restriction f p e₂ (x K₂) := by
        rintro K₁ _ e₁ e₂ rfl; rfl
      exact hrest _ _ _ _ hcomm.symm
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

lemma modIdeal_bot (p q : ℕ) : modIdeal f U (⊥ : Ideal A) p q = ⊥ := by
  simp [modIdeal]

lemma map_mem_modIdeal {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (I : Ideal A) (L : M →ₗ[A] N) {x : M}
    (hx : x ∈ (I • ⊤ : Submodule A M)) : L x ∈ (I • ⊤ : Submodule A N) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha m _
    rw [map_smul]
    exact Submodule.smul_mem_smul ha trivial
  · intro x y hx' hy'
    rw [map_add]
    exact Submodule.add_mem _ hx' hy'

end DoubleComplex

section HomologicalAlgebra

variable {A : Type u} [CommRing A]
variable (C : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (C p q)] [∀ p q, Module A (C p q)]
variable (d : ∀ p q, C p q →ₗ[A] C (p + 1) q)
variable (δ : ∀ p q, C p q →ₗ[A] C p (q + 1))

abbrev absCycles (p q : ℕ) : Submodule A (C p q) := LinearMap.ker (δ p q)

def absBoundaries (p : ℕ) : (q : ℕ) → Submodule A (C p q)
  | 0 => ⊥
  | q + 1 => LinearMap.range (δ p q)

abbrev absMod (I : Ideal A) (p q : ℕ) : Submodule A (C p q) := I • ⊤

lemma mem_smul_top_of_mem_smul {M : Type*} [AddCommGroup M] [Module A M]
    (I : Ideal A) (S : Submodule A M) {x : M} (hx : x ∈ I • S) :
    (⟨x, Submodule.smul_le_right hx⟩ : S) ∈ (I • ⊤ : Submodule A S) := by
  have h : ∀ y, (hy : y ∈ I • S) → (⟨y, Submodule.smul_le_right hy⟩ : S) ∈ (I • ⊤ : Submodule A S) := by
    intro y hy
    refine Submodule.smul_induction_on'
      (p := fun y hy => (⟨y, Submodule.smul_le_right hy⟩ : S) ∈ (I • ⊤ : Submodule A S))
      hy ?_ ?_
    · intro a ha z hz
      exact Submodule.smul_mem_smul ha (show (⟨z, hz⟩ : S) ∈ ⊤ from trivial)
    · intro x hx y hy ihx ihy
      exact Submodule.add_mem _ ihx ihy
  exact h x hx

lemma mem_absBoundaries_of_forall_max
    (hJac : ∀ a : A, (∀ I : Ideal A, I.IsMaximal → a ∈ I) → a = 0)
    (hProj : ∀ p q, ∃ (n : ℕ) (embed : absCycles C δ p q →ₗ[A] (Fin n → A))
      (lift : (Fin n → A) →ₗ[A] absCycles C δ p q),
      (absBoundaries C δ p q).comap (absCycles C δ p q).subtype ≤ LinearMap.ker embed ∧
        ∀ z, lift (embed z) - z ∈ (absBoundaries C δ p q).comap (absCycles C δ p q).subtype)
    (hBC : ∀ I : Ideal A, I.IsMaximal → ∀ p q,
      (∀ z : C p q, δ p q z ∈ absMod C I p (q + 1) →
        ∃ x ∈ absCycles C δ p q, z - x ∈ absBoundaries C δ p q ⊔ absMod C I p q) ∧
      (∀ z ∈ absCycles C δ p q, z ∈ absBoundaries C δ p q ⊔ absMod C I p q →
        z ∈ absBoundaries C δ p q ⊔ I • absCycles C δ p q))
    {p q : ℕ} {w : C p q} (hw : w ∈ absCycles C δ p q)
    (hmod : ∀ I : Ideal A, I.IsMaximal → w ∈ absBoundaries C δ p q ⊔ absMod C I p q) :
    w ∈ absBoundaries C δ p q := by
  obtain ⟨n, embed, lift, hker, hlift⟩ := hProj p q
  have hembed : embed ⟨w, hw⟩ = 0 := by
    ext i
    apply hJac
    intro I hI
    have hwI : w ∈ absBoundaries C δ p q ⊔ I • absCycles C δ p q :=
      (hBC I hI p q).2 w hw (hmod I hI)
    rw [Submodule.mem_sup] at hwI
    obtain ⟨b, hb, c, hc, rfl⟩ := hwI
    have hc_cyc : c ∈ absCycles C δ p q := Submodule.smul_le_right hc
    have hb_cyc : b ∈ absCycles C δ p q := by
      have : b = (b + c) - c := by abel
      rw [this]
      exact Submodule.sub_mem _ hw hc_cyc
    have hsplit : (⟨b + c, hw⟩ : absCycles C δ p q) = ⟨b, hb_cyc⟩ + ⟨c, hc_cyc⟩ := rfl
    rw [hsplit, map_add]
    have hb_zero : embed ⟨b, hb_cyc⟩ = 0 := hker hb
    rw [hb_zero, zero_add]
    have hc_mem := mem_smul_top_of_mem_smul I (absCycles C δ p q) hc
    have himg : embed ⟨c, hc_cyc⟩ ∈ (I • ⊤ : Submodule A (Fin n → A)) :=
      map_mem_modIdeal I embed hc_mem
    refine Submodule.smul_induction_on himg ?_ ?_
    · intro a ha v _
      exact I.mul_mem_right (v i) ha
    · intro x y hx hy
      exact I.add_mem hx hy
  have hsub := hlift ⟨w, hw⟩
  rw [hembed, map_zero, zero_sub] at hsub
  have hneg : -w ∈ absBoundaries C δ p q := hsub
  simpa using Submodule.neg_mem _ hneg

def AbsModCocycle (I : Ideal A) (p q : ℕ) (z : ∀ a b : ℕ, C a b) : Prop :=
  (∀ a b, a < p → z a b = 0) ∧
  (∀ a b, a + (b + 1) = p + q →
    d a (b + 1) (z a (b + 1)) + (-1 : A) ^ (a + 1) • δ (a + 1) b (z (a + 1) b) ∈
      absMod C I (a + 1) (b + 1)) ∧
  d (p + q) 0 (z (p + q) 0) ∈ absMod C I (p + q + 1) 0

lemma absModCocycle_add {I : Ideal A} {p q : ℕ} {z₁ z₂ : ∀ a b : ℕ, C a b}
    (h₁ : AbsModCocycle C d δ I p q z₁) (h₂ : AbsModCocycle C d δ I p q z₂) :
    AbsModCocycle C d δ I p q (fun a b => z₁ a b + z₂ a b) := by
  refine ⟨fun a b ha => by dsimp only; rw [h₁.1 a b ha, h₂.1 a b ha, add_zero], fun a b hab => ?_, ?_⟩
  · have hadd := Submodule.add_mem (absMod C I (a + 1) (b + 1)) (h₁.2.1 a b hab) (h₂.2.1 a b hab)
    have heq : d a (b + 1) (z₁ a (b + 1) + z₂ a (b + 1)) +
        (-1 : A) ^ (a + 1) • δ (a + 1) b (z₁ (a + 1) b + z₂ (a + 1) b) =
        (d a (b + 1) (z₁ a (b + 1)) + (-1 : A) ^ (a + 1) • δ (a + 1) b (z₁ (a + 1) b)) +
        (d a (b + 1) (z₂ a (b + 1)) + (-1 : A) ^ (a + 1) • δ (a + 1) b (z₂ (a + 1) b)) := by
      rw [map_add, map_add, smul_add]
      abel
    rw [heq]
    exact hadd
  · rw [map_add]
    exact Submodule.add_mem _ h₁.2.2 h₂.2.2

lemma absModCocycle_of_exact_shift {I : Ideal A} {p q p' q' : ℕ}
    (hp : p ≤ p') (hpq : p' + q' = p + q)
    {z : ∀ a b : ℕ, C a b}
    (hz0 : ∀ a b, a < p' → z a b = 0)
    (hz_diag : ∀ a b, a + (b + 1) = p' + q' →
      d a (b + 1) (z a (b + 1)) + (-1 : A) ^ (a + 1) • δ (a + 1) b (z (a + 1) b) = 0)
    (hz_end : d (p' + q') 0 (z (p' + q') 0) = 0) :
    AbsModCocycle C d δ I p q z := by
  refine ⟨fun a b ha => hz0 a b (lt_of_lt_of_le ha hp), fun a b hab => ?_, ?_⟩
  · rw [← hpq] at hab
    rw [hz_diag a b hab]
    exact Submodule.zero_mem _
  · rw [← hpq, hz_end]
    exact Submodule.zero_mem _

def absCoboundaryCocycle (p' r : ℕ) (t : C p' r) : ∀ a b : ℕ, C a b := fun a b =>
  if h1 : a = p' ∧ b = r + 1 then
    h1.1 ▸ h1.2 ▸ δ p' r t
  else if h2 : a = p' + 1 ∧ b = r then
    h2.1 ▸ h2.2 ▸ ((-1 : A) ^ p' • d p' r t)
  else 0

lemma absCoboundaryCocycle_self (p' r : ℕ) (t : C p' r) :
    absCoboundaryCocycle C d δ p' r t p' (r + 1) = δ p' r t := by
  unfold absCoboundaryCocycle
  rw [dif_pos ⟨rfl, rfl⟩]

lemma absCoboundaryCocycle_next (p' r : ℕ) (t : C p' r) :
    absCoboundaryCocycle C d δ p' r t (p' + 1) r = (-1 : A) ^ p' • d p' r t := by
  unfold absCoboundaryCocycle
  have hne : ¬ (p' + 1 = p' ∧ r = r + 1) := by omega
  rw [dif_neg hne, dif_pos ⟨rfl, rfl⟩]

lemma absCoboundaryCocycle_of_ne (p' r : ℕ) (t : C p' r) {a b : ℕ}
    (h1 : ¬ (a = p' ∧ b = r + 1)) (h2 : ¬ (a = p' + 1 ∧ b = r)) :
    absCoboundaryCocycle C d δ p' r t a b = 0 := by
  unfold absCoboundaryCocycle
  rw [dif_neg h1, dif_neg h2]

lemma neg_one_pow_succ_mul (n : ℕ) : (-1 : A) ^ (n + 1) * (-1 : A) ^ n = -1 := by
  rw [pow_succ', mul_assoc, ← mul_pow]
  simp

lemma neg_one_pow_mul_self (n : ℕ) : (-1 : A) ^ n * (-1 : A) ^ n = 1 := by
  rw [← mul_pow]
  simp

lemma absCoboundaryCocycle_isModCocycle
    (hd2 : ∀ p q x, d (p + 1) q (d p q x) = 0)
    (hδ2 : ∀ p q x, δ p (q + 1) (δ p q x) = 0)
    (hcomm : ∀ p q x, δ (p + 1) q (d p q x) = d p (q + 1) (δ p q x))
    (I : Ideal A) {p q p' r : ℕ}
    (hp : p ≤ p') (hpq : p' + (r + 1) = p + q) (t : C p' r) :
    AbsModCocycle C d δ I p q (absCoboundaryCocycle C d δ p' r t) := by
  refine ⟨fun a b ha => absCoboundaryCocycle_of_ne C d δ p' r t (by omega) (by omega),
    fun a b hab => ?_, ?_⟩
  · have hzero : d a (b + 1) (absCoboundaryCocycle C d δ p' r t a (b + 1)) +
        (-1 : A) ^ (a + 1) • δ (a + 1) b (absCoboundaryCocycle C d δ p' r t (a + 1) b) = 0 := by
      by_cases h1 : a = p'
      · subst h1
        have hb : b = r := by omega
        subst hb
        rw [absCoboundaryCocycle_self, absCoboundaryCocycle_next, map_smul, smul_smul,
          hcomm, neg_one_pow_succ_mul, neg_one_smul, add_neg_cancel]
      · by_cases h2 : a = p' + 1
        · subst h2
          have hb : b + 1 = r := by omega
          have hsecond : absCoboundaryCocycle C d δ p' r t (p' + 1 + 1) b = 0 :=
            absCoboundaryCocycle_of_ne C d δ p' r t (by omega) (by omega)
          rw [hsecond, map_zero, smul_zero, add_zero]
          subst hb
          rw [absCoboundaryCocycle_next, map_smul, hd2, smul_zero]
        · by_cases h3 : a + 1 = p'
          · have hb : b = r + 1 := by omega
            subst hb
            have hfirst : absCoboundaryCocycle C d δ p' r t a (r + 1 + 1) = 0 :=
              absCoboundaryCocycle_of_ne C d δ p' r t (by omega) (by omega)
            rw [hfirst, map_zero, zero_add]
            subst h3
            rw [absCoboundaryCocycle_self, hδ2, smul_zero]
          · have hfirst : absCoboundaryCocycle C d δ p' r t a (b + 1) = 0 :=
              absCoboundaryCocycle_of_ne C d δ p' r t (by omega) (by omega)
            have hsecond : absCoboundaryCocycle C d δ p' r t (a + 1) b = 0 :=
              absCoboundaryCocycle_of_ne C d δ p' r t (by omega) (by omega)
            rw [hfirst, hsecond, map_zero, map_zero, smul_zero, add_zero]
    rw [hzero]
    exact Submodule.zero_mem _
  · by_cases hr : r = 0
    · subst hr
      have hpq' : p + q = p' + 1 := by omega
      rw [hpq', absCoboundaryCocycle_next, map_smul, hd2, smul_zero]
      exact Submodule.zero_mem _
    · have h0 : absCoboundaryCocycle C d δ p' r t (p + q) 0 = 0 :=
        absCoboundaryCocycle_of_ne C d δ p' r t (by omega) (by omega)
      rw [h0, map_zero]
      exact Submodule.zero_mem _

lemma abs_exact_lift
    (hd2 : ∀ p q x, d (p + 1) q (d p q x) = 0)
    (hδ2 : ∀ p q x, δ p (q + 1) (δ p q x) = 0)
    (hcomm : ∀ p q x, δ (p + 1) q (d p q x) = d p (q + 1) (δ p q x))
    (hJac : ∀ a : A, (∀ I : Ideal A, I.IsMaximal → a ∈ I) → a = 0)
    (hProj : ∀ p q, ∃ (n : ℕ) (embed : absCycles C δ p q →ₗ[A] (Fin n → A))
      (lift : (Fin n → A) →ₗ[A] absCycles C δ p q),
      (absBoundaries C δ p q).comap (absCycles C δ p q).subtype ≤ LinearMap.ker embed ∧
        ∀ z, lift (embed z) - z ∈ (absBoundaries C δ p q).comap (absCycles C δ p q).subtype)
    (hBC : ∀ I : Ideal A, I.IsMaximal → ∀ p q,
      (∀ z : C p q, δ p q z ∈ absMod C I p (q + 1) →
        ∃ x ∈ absCycles C δ p q, z - x ∈ absBoundaries C δ p q ⊔ absMod C I p q) ∧
      (∀ z ∈ absCycles C δ p q, z ∈ absBoundaries C δ p q ⊔ absMod C I p q →
        z ∈ absBoundaries C δ p q ⊔ I • absCycles C δ p q))
    (hDeg : ∀ I : Ideal A, I.IsMaximal → ∀ p q (x : C p q), δ p q x ∈ absMod C I p (q + 1) →
      ∃ z : ∀ a b : ℕ, C a b, z p q = x ∧ AbsModCocycle C d δ I p q z) :
    ∀ (q : ℕ), ∀ (p : ℕ) (x : C p q), δ p q x = 0 →
      ∃ z : ∀ a b : ℕ, C a b,
        z p q = x ∧
        (∀ a b, a < p → z a b = 0) ∧
        (∀ a b, a + (b + 1) = p + q →
          d a (b + 1) (z a (b + 1)) + (-1 : A) ^ (a + 1) • δ (a + 1) b (z (a + 1) b) = 0) ∧
        d (p + q) 0 (z (p + q) 0) = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p x hx
    have hstep : ∀ k r : ℕ, k + r = q →
        ∃ (z : ∀ a b : ℕ, C a b),
          z p q = x ∧
          (∀ a b, a < p → z a b = 0) ∧
          (∀ a b, a + (b + 1) = p + q → a < p + k →
            d a (b + 1) (z a (b + 1)) + (-1 : A) ^ (a + 1) • δ (a + 1) b (z (a + 1) b) = 0) ∧
          (∀ I : Ideal A, I.IsMaximal →
            ∃ zI : ∀ a b : ℕ, C a b,
              AbsModCocycle C d δ I p q zI ∧
              z (p + k) r - zI (p + k) r ∈ absMod C I (p + k) r) := by
      intro k
      induction k with
      | zero =>
        intro r hr
        have hrq : r = q := by omega
        subst hrq
        let z0 : ∀ a b : ℕ, C a b := fun a b =>
          if h : a = p ∧ b = r then h.1 ▸ h.2 ▸ x else 0
        have hz0_self : z0 p r = x := by
          dsimp only [z0]; rw [dif_pos ⟨rfl, rfl⟩]
        have hz0_lt : ∀ a b, a < p → z0 a b = 0 := fun a b ha => by
          dsimp only [z0]; rw [dif_neg (by omega)]
        refine ⟨z0, hz0_self, hz0_lt, fun a b hab ha => ?_, ?_⟩
        · rw [add_zero] at ha
          rw [hz0_lt a (b + 1) ha, map_zero, zero_add]
          by_cases ha1 : a + 1 < p
          · rw [hz0_lt (a + 1) b ha1, map_zero, smul_zero]
          · have ha' : a + 1 = p := by omega
            have hb' : b = r := by omega
            subst ha'; subst hb'
            rw [hz0_self, hx, smul_zero]
        · intro I hI
          have hxI : δ p r x ∈ absMod C I p (r + 1) := by
            rw [hx]; exact Submodule.zero_mem _
          obtain ⟨zI, hzIpq, hzI⟩ := hDeg I hI p r x hxI
          refine ⟨zI, hzI, ?_⟩
          rw [add_zero, hz0_self, hzIpq, sub_self]
          exact Submodule.zero_mem _
      | succ k ihk =>
        intro r hr
        obtain ⟨z, hzpq, hz0, hdiag_k, hmod_k⟩ := ihk (r + 1) (by omega)
        have hcyc_dz : d (p + k) (r + 1) (z (p + k) (r + 1)) ∈ absCycles C δ (p + k + 1) (r + 1) := by
          rw [LinearMap.mem_ker, hcomm]
          cases k with
          | zero =>
            have hrq : r + 1 = q := by omega
            subst hrq
            rw [add_zero, hzpq, hx, map_zero]
          | succ k' =>
            have hprev := hdiag_k (p + k') (r + 1) (by omega) (by omega)
            have hdelta := eq_neg_of_add_eq_zero_right hprev
            have h1 : (-1 : A) ^ (p + k' + 1) • ((-1 : A) ^ (p + k' + 1) •
                δ (p + k' + 1) (r + 1) (z (p + k' + 1) (r + 1))) =
                δ (p + k' + 1) (r + 1) (z (p + k' + 1) (r + 1)) := by
              rw [smul_smul, neg_one_pow_mul_self, one_smul]
            have hdelta' : δ (p + (k' + 1)) (r + 1) (z (p + (k' + 1)) (r + 1)) =
                (-1 : A) ^ (p + k' + 1) • (-d (p + k') (r + 1 + 1) (z (p + k') (r + 1 + 1))) :=
              h1.symm.trans (congrArg (fun v => (-1 : A) ^ (p + k' + 1) • v) hdelta)
            rw [hdelta', map_smul, map_neg]
            have hdd : d (p + (k' + 1)) (r + 1 + 1) (d (p + k') (r + 1 + 1) (z (p + k') (r + 1 + 1))) = 0 :=
              hd2 (p + k') (r + 1 + 1) (z (p + k') (r + 1 + 1))
            rw [hdd, neg_zero, smul_zero]
        have hbd_mod : ∀ I : Ideal A, I.IsMaximal →
            d (p + k) (r + 1) (z (p + k) (r + 1)) ∈
              absBoundaries C δ (p + k + 1) (r + 1) ⊔ absMod C I (p + k + 1) (r + 1) := by
          intro I hI
          obtain ⟨zI, hzI, hdiff_k⟩ := hmod_k I hI
          have hdh_diff : d (p + k) (r + 1) (z (p + k) (r + 1)) -
              d (p + k) (r + 1) (zI (p + k) (r + 1)) ∈ absMod C I (p + k + 1) (r + 1) := by
            rw [← map_sub]
            exact map_mem_modIdeal I (d (p + k) (r + 1)) hdiff_k
          have hdiag_I := hzI.2.1 (p + k) r (by omega)
          rw [Submodule.mem_sup]
          refine ⟨-((-1 : A) ^ (p + k + 1) • δ (p + k + 1) r (zI (p + k + 1) r)), ?_,
            (d (p + k) (r + 1) (z (p + k) (r + 1)) - d (p + k) (r + 1) (zI (p + k) (r + 1))) +
              (d (p + k) (r + 1) (zI (p + k) (r + 1)) +
                (-1 : A) ^ (p + k + 1) • δ (p + k + 1) r (zI (p + k + 1) r)),
            Submodule.add_mem _ hdh_diff hdiag_I, by abel⟩
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨zI (p + k + 1) r, rfl⟩)
        have hbd := mem_absBoundaries_of_forall_max C δ hJac hProj hBC hcyc_dz hbd_mod
        obtain ⟨u0, hu0⟩ := hbd
        let u : C (p + k + 1) r := -((-1 : A) ^ (p + k + 1) • u0)
        have hu_eq : d (p + k) (r + 1) (z (p + k) (r + 1)) +
            (-1 : A) ^ (p + k + 1) • δ (p + k + 1) r u = 0 := by
          have h1 : δ (p + k + 1) r u =
              -((-1 : A) ^ (p + k + 1) • d (p + k) (r + 1) (z (p + k) (r + 1))) := by
            simp only [u, map_neg, map_smul, hu0]
          rw [h1, smul_neg, smul_smul, neg_one_pow_mul_self, one_smul, add_neg_cancel]
        let z' : ∀ a b : ℕ, C a b := fun a b =>
          if h : a = p + k + 1 ∧ b = r then h.1 ▸ h.2 ▸ u else z a b
        have hz'_self : z' (p + k + 1) r = u := by
          dsimp only [z']; rw [dif_pos ⟨rfl, rfl⟩]
        have hz'_of_ne : ∀ a b, ¬ (a = p + k + 1 ∧ b = r) → z' a b = z a b := fun a b hne => by
          dsimp only [z']; rw [dif_neg hne]
        refine ⟨z', ?_, ?_, ?_, ?_⟩
        · rw [hz'_of_ne p q (by omega), hzpq]
        · intro a b ha
          rw [hz'_of_ne a b (by omega), hz0 a b ha]
        · intro a b hab ha
          by_cases hak : a < p + k
          · rw [hz'_of_ne a (b + 1) (by omega), hz'_of_ne (a + 1) b (by omega)]
            exact hdiag_k a b hab hak
          · have ha_eq : a = p + k := by omega
            have hb_eq : b = r := by omega
            subst a; subst b
            rw [hz'_of_ne (p + k) (r + 1) (by omega), hz'_self]
            exact hu_eq
        · intro I hI
          obtain ⟨zI, hzI, hdiff_k⟩ := hmod_k I hI
          have hdh_diff : d (p + k) (r + 1) (z (p + k) (r + 1)) -
              d (p + k) (r + 1) (zI (p + k) (r + 1)) ∈ absMod C I (p + k + 1) (r + 1) := by
            rw [← map_sub]
            exact map_mem_modIdeal I (d (p + k) (r + 1)) hdiff_k
          have hdiag_I := hzI.2.1 (p + k) r (by omega)
          have hdelta_diff : δ (p + k + 1) r (u - zI (p + k + 1) r) ∈
              absMod C I (p + k + 1) (r + 1) := by
            have hmul : (-1 : A) ^ (p + k + 1) • δ (p + k + 1) r (u - zI (p + k + 1) r) =
                -((d (p + k) (r + 1) (z (p + k) (r + 1)) -
                    d (p + k) (r + 1) (zI (p + k) (r + 1))) +
                  (d (p + k) (r + 1) (zI (p + k) (r + 1)) +
                    (-1 : A) ^ (p + k + 1) • δ (p + k + 1) r (zI (p + k + 1) r))) := by
              rw [map_sub, smul_sub, eq_neg_of_add_eq_zero_right hu_eq]
              abel
            have hmem1 : (-1 : A) ^ (p + k + 1) • δ (p + k + 1) r (u - zI (p + k + 1) r) ∈
                absMod C I (p + k + 1) (r + 1) := by
              rw [hmul]
              exact Submodule.neg_mem _ (Submodule.add_mem _ hdh_diff hdiag_I)
            have hmem2 := Submodule.smul_mem _ ((-1 : A) ^ (p + k + 1)) hmem1
            rw [smul_smul, neg_one_pow_mul_self, one_smul] at hmem2
            exact hmem2
          obtain ⟨y, hy_cyc, hy_mem⟩ := (hBC I hI (p + k + 1) r).1
            (u - zI (p + k + 1) r) hdelta_diff
          rw [Submodule.mem_sup] at hy_mem
          obtain ⟨b, hb_bd, m, hm_mod, hbm_eq⟩ := hy_mem
          obtain ⟨w, hwpq, hw0, hw_diag, hw_end⟩ :=
            ih r (by omega) (p + k + 1) y hy_cyc
          have hw_mod : AbsModCocycle C d δ I p q w :=
            absModCocycle_of_exact_shift C d δ (by omega) (by omega) hw0 hw_diag hw_end
          have hv_ex : ∃ v : ∀ a b : ℕ, C a b,
              AbsModCocycle C d δ I p q v ∧ v (p + k + 1) r = b := by
            cases r with
            | zero =>
              have hb0 : b = 0 := (Submodule.mem_bot A).mp hb_bd
              refine ⟨fun _ _ => 0,
                ⟨fun _ _ _ => rfl, fun _ _ _ => by simp, by simp⟩, hb0.symm⟩
            | succ r' =>
              obtain ⟨t, ht⟩ := hb_bd
              refine ⟨absCoboundaryCocycle C d δ (p + k + 1) r' t,
                absCoboundaryCocycle_isModCocycle C d δ hd2 hδ2 hcomm I (by omega) (by omega) t, ?_⟩
              rw [absCoboundaryCocycle_self, ht]
          obtain ⟨v, hv_mod, hv_eq⟩ := hv_ex
          refine ⟨fun a b => zI a b + w a b + v a b,
            absModCocycle_add C d δ (absModCocycle_add C d δ hzI hw_mod) hv_mod, ?_⟩
          change z' (p + k + 1) r - (zI (p + k + 1) r + w (p + k + 1) r + v (p + k + 1) r) ∈
            absMod C I (p + k + 1) r
          rw [hz'_self, hwpq, hv_eq]
          have heq : u - (zI (p + k + 1) r + y + b) = m := by
            have h1 : (u - zI (p + k + 1) r) - y = b + m := hbm_eq.symm
            calc u - (zI (p + k + 1) r + y + b)
                = ((u - zI (p + k + 1) r) - y) - b := by abel
              _ = (b + m) - b := by rw [h1]
              _ = m := by abel
          rw [heq]
          exact hm_mod
    obtain ⟨z, hzpq, hz0, hdiag_q, hmod_q⟩ := hstep q 0 (add_zero q)
    have hcyc_end : d (p + q) 0 (z (p + q) 0) ∈ absCycles C δ (p + q + 1) 0 := by
      rw [LinearMap.mem_ker, hcomm]
      cases q with
      | zero =>
        rw [add_zero, hzpq, hx, map_zero]
      | succ q' =>
        have hprev := hdiag_q (p + q') 0 (by omega) (by omega)
        have hdelta := eq_neg_of_add_eq_zero_right hprev
        have h1 : (-1 : A) ^ (p + q' + 1) • ((-1 : A) ^ (p + q' + 1) •
            δ (p + q' + 1) 0 (z (p + q' + 1) 0)) =
            δ (p + q' + 1) 0 (z (p + q' + 1) 0) := by
          rw [smul_smul, neg_one_pow_mul_self, one_smul]
        have hdelta' : δ (p + (q' + 1)) 0 (z (p + (q' + 1)) 0) =
            (-1 : A) ^ (p + q' + 1) • (-d (p + q') (0 + 1) (z (p + q') (0 + 1))) :=
          h1.symm.trans (congrArg (fun v => (-1 : A) ^ (p + q' + 1) • v) hdelta)
        rw [hdelta', map_smul, map_neg]
        have hdd : d (p + (q' + 1)) (0 + 1) (d (p + q') (0 + 1) (z (p + q') (0 + 1))) = 0 :=
          hd2 (p + q') (0 + 1) (z (p + q') (0 + 1))
        rw [hdd, neg_zero, smul_zero]
    have hbd_end : d (p + q) 0 (z (p + q) 0) ∈ absBoundaries C δ (p + q + 1) 0 := by
      apply mem_absBoundaries_of_forall_max C δ hJac hProj hBC hcyc_end
      intro I hI
      obtain ⟨zI, hzI, hdiff_q⟩ := hmod_q I hI
      have hdh := map_mem_modIdeal I (d (p + q) 0) hdiff_q
      rw [map_sub] at hdh
      have hmem := Submodule.add_mem _ hdh hzI.2.2
      have heq : (d (p + q) 0 (z (p + q) 0) - d (p + q) 0 (zI (p + q) 0)) +
          d (p + q) 0 (zI (p + q) 0) = d (p + q) 0 (z (p + q) 0) := by
        abel
      rw [heq] at hmem
      exact Submodule.mem_sup_right hmem
    have hend : d (p + q) 0 (z (p + q) 0) = 0 := (Submodule.mem_bot A).mp hbd_end
    exact ⟨z, hzpq, hz0, fun a b hab => hdiag_q a b hab (by omega), hend⟩

end HomologicalAlgebra

end OMA.P_mo_308117

theorem OMA.solution : type_of% @OMA.S_mo_308117.main := by
  intro A _ _ _ _ hSmooth X _ N j _ _ f U hProj hBC hDeg
  have hJac := OMA.P_mo_308117.eq_zero_of_forall_isMaximal_mem A hSmooth
  have hDeg' : ∀ I : Ideal A, I.IsMaximal → ∀ p q (x : Cech f U p q),
      cechDifferential f U p q x ∈ modIdeal f U I p (q + 1) →
      ∃ z : ∀ a b : ℕ, Cech f U a b,
        z p q = x ∧ OMA.P_mo_308117.AbsModCocycle (Cech f U) (OMA.P_mo_308117.horizDiff f U)
          (cechDifferential f U) I p q z := by
    intro I hI p q x hx
    obtain ⟨z, h, hzpq, hz0, hhor, hdiag, hend⟩ := hDeg I hI p q x hx
    have hh : ∀ a b, h a b = OMA.P_mo_308117.horizDiff f U a b (z a b) := fun a b =>
      (OMA.P_mo_308117.horizontal_iff f U a b (z a b) (h a b)).mp (hhor a b)
    exact ⟨z, hzpq, hz0, fun a b hab => by simpa [hh, modIdeal] using hdiag a b hab,
      by simpa [hh, modIdeal] using hend⟩
  intro p q x hx
  have hx0 : cechDifferential f U p q x = 0 := by
    rw [OMA.P_mo_308117.modIdeal_bot] at hx
    exact (Submodule.mem_bot A).mp hx
  obtain ⟨z, hzpq, hz0, hdiag, hend⟩ :=
    OMA.P_mo_308117.abs_exact_lift (Cech f U) (OMA.P_mo_308117.horizDiff f U)
      (cechDifferential f U)
      (OMA.P_mo_308117.horizDiff_comp_horizDiff f U)
      (OMA.P_mo_308117.cechDifferential_comp_cechDifferential f U)
      (OMA.P_mo_308117.cechDifferential_comp_horizDiff f U)
      hJac hProj hBC hDeg' q p x hx0
  refine ⟨z, fun a b => OMA.P_mo_308117.horizDiff f U a b (z a b), hzpq, hz0,
    fun a b => (OMA.P_mo_308117.horizontal_iff f U a b (z a b) _).mpr rfl,
    fun a b hab => ?_, ?_⟩
  · rw [OMA.P_mo_308117.modIdeal_bot, Submodule.mem_bot]
    exact hdiag a b hab
  · rw [OMA.P_mo_308117.modIdeal_bot, Submodule.mem_bot]
    exact hend
