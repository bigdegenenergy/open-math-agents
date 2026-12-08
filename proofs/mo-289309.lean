import OMAStatements.S_mo_289309
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_289309

namespace OMA.P_mo_289309

section General

variable {A : Type} [Ring A]

lemma isSimpleModule_simpleLeftModule [IsLocalRing A] :
    IsSimpleModule A (SimpleLeftModule A) := by
  rw [isSimpleModule_iff]
  haveI : Nontrivial (Submodule A (SimpleLeftModule A)) :=
    ⟨⟨⊥, ⊤, by
      intro h
      have h1 : (Submodule.Quotient.mk (1 : A) : SimpleLeftModule A) ∈ (⊥ : Submodule A _) := by
        rw [h]
        trivial
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at h1
      exact h1 isUnit_one⟩⟩
  refine ⟨fun N => ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    rw [eq_top_iff]
    have hne : ∃ q : SimpleLeftModule A, q ∈ N ∧ q ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hN
      ext q
      simp only [Submodule.mem_bot]
      exact ⟨fun hq => hall q hq, fun hq => hq ▸ N.zero_mem⟩
    rcases hne with ⟨q, hqN, hq0⟩
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      have ha : IsUnit a := by
        by_contra hnu
        exact hq0 ((Submodule.Quotient.mk_eq_zero _).mpr hnu)
      rcases ha with ⟨u, hu⟩
      have h1 : (Submodule.Quotient.mk (1 : A) : SimpleLeftModule A) ∈ N := by
        have hsmul : ((u⁻¹ : Aˣ) : A) • (Submodule.Quotient.mk a : SimpleLeftModule A) ∈ N :=
          N.smul_mem ((u⁻¹ : Aˣ) : A) hqN
        have heq : ((u⁻¹ : Aˣ) : A) • (Submodule.Quotient.mk a : SimpleLeftModule A) =
            Submodule.Quotient.mk (1 : A) := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← hu, Units.inv_mul]
        rwa [heq] at hsmul
      intro x _
      induction x using Submodule.Quotient.induction_on with
      | _ b =>
        have hsmul : b • (Submodule.Quotient.mk (1 : A) : SimpleLeftModule A) ∈ N :=
          N.smul_mem b h1
        have heq : b • (Submodule.Quotient.mk (1 : A) : SimpleLeftModule A) =
            Submodule.Quotient.mk b := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        rwa [heq] at hsmul

def leftDualEquivRightAnn [IsLocalRing A] :
    LeftDual A (SimpleLeftModule A) ≃ₗ[Aᵐᵒᵖ]
      rightAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f := ⟨f (Submodule.Quotient.mk 1), fun a ha => by
    have h0 : (Submodule.Quotient.mk a : SimpleLeftModule A) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ha
    calc a * f (Submodule.Quotient.mk 1)
        = a • f (Submodule.Quotient.mk 1) := rfl
      _ = f (a • Submodule.Quotient.mk 1) := (f.map_smul a _).symm
      _ = f (Submodule.Quotient.mk (a * 1)) := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = f (Submodule.Quotient.mk a) := by rw [mul_one]
      _ = f 0 := by rw [h0]
      _ = 0 := f.map_zero⟩
  map_add' f g := by ext; rfl
  map_smul' r f := by ext; rfl
  invFun y :=
    (nonunitsIdeal A).liftQ
      ({ toFun := fun a => a * y.val
         map_add' := fun a b => add_mul a b y.val
         map_smul' := fun r a => mul_assoc r a y.val } : A →ₗ[A] A)
      (fun a ha => by
        change a * y.val = 0
        exact y.property a ha)
  left_inv f := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      change a * f (Submodule.Quotient.mk 1) = f (Submodule.Quotient.mk a)
      calc a * f (Submodule.Quotient.mk 1)
          = a • f (Submodule.Quotient.mk 1) := rfl
        _ = f (a • Submodule.Quotient.mk 1) := (f.map_smul a _).symm
        _ = f (Submodule.Quotient.mk (a * 1)) := by
            rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
        _ = f (Submodule.Quotient.mk a) := by rw [mul_one]
  right_inv y := by
    ext
    change (1 : A) * y.val = y.val
    exact one_mul y.val

def homLeftEquivOfRightEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N] (e : M ≃ₗ[Aᵐᵒᵖ] N) :
    (M →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] (N →ₗ[Aᵐᵒᵖ] A) where
  toFun φ := φ.comp e.symm.toLinearMap
  map_add' φ ψ := by ext x; rfl
  map_smul' a φ := by ext x; rfl
  invFun ψ := ψ.comp e.toLinearMap
  left_inv φ := by ext x; simp
  right_inv ψ := by ext x; simp

def doubleDualEquivHomRightAnn [IsLocalRing A] :
    DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
      (rightAnnihilator A (nonunitsIdeal A : Set A) →ₗ[Aᵐᵒᵖ] A) :=
  homLeftEquivOfRightEquiv (leftDualEquivRightAnn (A := A))

def piHomEquiv {n : ℕ} {M : Fin n → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module Aᵐᵒᵖ (M i)] :
    (((i : Fin n) → M i) →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] ((i : Fin n) → (M i →ₗ[Aᵐᵒᵖ] A)) where
  toFun φ i := φ.comp (LinearMap.single Aᵐᵒᵖ M i)
  map_add' φ ψ := by ext i x; rfl
  map_smul' a φ := by ext i x; rfl
  invFun g :=
    { toFun := fun x => ∑ i : Fin n, g i (x i)
      map_add' := fun x y => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  left_inv φ := by
    apply LinearMap.ext
    intro x
    change ∑ i : Fin n, φ (LinearMap.single Aᵐᵒᵖ M i (x i)) = φ x
    rw [← map_sum]
    congr 1
    ext j
    simp only [Finset.sum_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.single_eq_of_ne (Ne.symm hij) _
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  right_inv g := by
    ext i m
    change ∑ j : Fin n, g j (LinearMap.single Aᵐᵒᵖ M i m j) = g i m
    rw [Finset.sum_eq_single i]
    · simp [LinearMap.single_apply]
    · intro j _ hji
      simp [LinearMap.single_apply, Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

noncomputable def cyclicCoeff (y : A) (z : cyclicRightIdeal A y) : A :=
  (Submodule.mem_span_singleton.mp z.property).choose.unop

lemma cyclicCoeff_spec (y : A) (z : cyclicRightIdeal A y) :
    y * cyclicCoeff y z = z.val :=
  (Submodule.mem_span_singleton.mp z.property).choose_spec

lemma doubleAnn_mul_eq (y : A) (a : doubleAnnihilatorIdeal A y) {b₁ b₂ : A}
    (h : y * b₁ = y * b₂) : a.val * b₁ = a.val * b₂ := by
  have hsub : y * (b₁ - b₂) = 0 := by rw [mul_sub, h, sub_self]
  have ha := a.property (b₁ - b₂) hsub
  rw [mul_sub] at ha
  exact sub_eq_zero.mp ha

noncomputable def homCyclicRightIdealEquivDoubleAnn (y : A) :
    (cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] doubleAnnihilatorIdeal A y where
  toFun φ :=
    ⟨φ ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩, fun b hb => by
      calc φ ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩ * b
          = MulOpposite.op b • φ ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩ := rfl
        _ = φ (MulOpposite.op b • ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩) :=
            (φ.map_smul _ _).symm
        _ = φ 0 := by
            congr 1
            ext
            exact hb
        _ = 0 := φ.map_zero⟩
  map_add' φ ψ := by ext; rfl
  map_smul' r φ := by ext; rfl
  invFun a :=
    { toFun := fun z => a.val * cyclicCoeff y z
      map_add' := fun z₁ z₂ => by
        rw [← mul_add]
        apply doubleAnn_mul_eq y a
        rw [cyclicCoeff_spec, mul_add, cyclicCoeff_spec, cyclicCoeff_spec]
        rfl
      map_smul' := fun r z => by
        change a.val * cyclicCoeff y (r • z) = (a.val * cyclicCoeff y z) * r.unop
        rw [mul_assoc]
        apply doubleAnn_mul_eq y a
        rw [cyclicCoeff_spec, ← mul_assoc, cyclicCoeff_spec]
        rfl }
  left_inv φ := by
    ext z
    change φ ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩ * cyclicCoeff y z = φ z
    calc φ ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩ * cyclicCoeff y z
        = MulOpposite.op (cyclicCoeff y z) •
            φ ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩ := rfl
      _ = φ (MulOpposite.op (cyclicCoeff y z) •
            ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩) := (φ.map_smul _ _).symm
      _ = φ z := by
          congr 1
          ext
          exact cyclicCoeff_spec y z
  right_inv a := by
    ext
    change a.val * cyclicCoeff y ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩ = a.val
    calc a.val * cyclicCoeff y ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩
        = a.val * 1 := doubleAnn_mul_eq y a (by rw [cyclicCoeff_spec, mul_one])
      _ = a.val := mul_one a.val

def homSimpleRightEquivLeftAnn [IsLocalRing A] :
    ((A ⧸ nonunitsRightIdeal A) →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A]
      leftAnnihilator A (nonunitsIdeal A : Set A) where
  toFun φ := ⟨φ (Submodule.Quotient.mk 1), fun b hb => by
    have hb' : b ∈ nonunitsRightIdeal A := hb
    have h0 : (Submodule.Quotient.mk b : A ⧸ nonunitsRightIdeal A) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hb'
    calc φ (Submodule.Quotient.mk 1) * b
        = MulOpposite.op b • φ (Submodule.Quotient.mk 1) := rfl
      _ = φ (MulOpposite.op b • Submodule.Quotient.mk 1) := (φ.map_smul _ _).symm
      _ = φ (Submodule.Quotient.mk (1 * b)) := by
          rw [← Submodule.Quotient.mk_smul]
          rfl
      _ = φ (Submodule.Quotient.mk b) := by rw [one_mul]
      _ = φ 0 := by rw [h0]
      _ = 0 := φ.map_zero⟩
  map_add' φ ψ := by ext; rfl
  map_smul' r φ := by ext; rfl
  invFun x :=
    (nonunitsRightIdeal A).liftQ
      ({ toFun := fun b => x.val * b
         map_add' := fun a b => mul_add x.val a b
         map_smul' := fun r b => (mul_assoc x.val b r.unop).symm } : A →ₗ[Aᵐᵒᵖ] A)
      (fun b hb => by
        change x.val * b = 0
        exact x.property b hb)
  left_inv φ := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ b =>
      change φ (Submodule.Quotient.mk 1) * b = φ (Submodule.Quotient.mk b)
      calc φ (Submodule.Quotient.mk 1) * b
          = MulOpposite.op b • φ (Submodule.Quotient.mk 1) := rfl
        _ = φ (MulOpposite.op b • Submodule.Quotient.mk 1) := (φ.map_smul _ _).symm
        _ = φ (Submodule.Quotient.mk (1 * b)) := by
            rw [← Submodule.Quotient.mk_smul]
            rfl
        _ = φ (Submodule.Quotient.mk b) := by rw [one_mul]
  right_inv x := by
    ext
    change x.val * 1 = x.val
    exact mul_one x.val

lemma isIndecomposable_of_linearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (e : M ≃ₗ[A] N) (h : IsIndecomposableModule A N) :
    IsIndecomposableModule A M := by
  haveI : Nontrivial N := h.1
  refine ⟨e.symm.injective.nontrivial, fun M₁ M₂ hcompl => ?_⟩
  have hcompl' : IsCompl (M₁.map e.toLinearMap) (M₂.map e.toLinearMap) := by
    constructor
    · rw [disjoint_iff, ← Submodule.map_inf _ e.injective, hcompl.inf_eq_bot, Submodule.map_bot]
    · rw [codisjoint_iff, ← Submodule.map_sup, hcompl.sup_eq_top,
        Submodule.map_top, LinearEquiv.range]
  rcases h.2 (M₁.map e.toLinearMap) (M₂.map e.toLinearMap) hcompl' with h1 | h2
  · left
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hmem : e x ∈ (⊥ : Submodule A N) := h1 ▸ ⟨x, hx, rfl⟩
      rw [Submodule.mem_bot] at hmem
      exact e.injective (hmem.trans e.map_zero.symm)
    · intro hx
      exact hx ▸ M₁.zero_mem
  · right
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hmem : e x ∈ (⊥ : Submodule A N) := h2 ▸ ⟨x, hx, rfl⟩
      rw [Submodule.mem_bot] at hmem
      exact e.injective (hmem.trans e.map_zero.symm)
    · intro hx
      exact hx ▸ M₂.zero_mem

lemma not_isIndecomposable_fin_pi {L : Type*} [AddCommGroup L] [Module A L]
    {t : ℕ} (ht : 2 ≤ t) (hnt : Nontrivial L) :
    ¬ IsIndecomposableModule A (Fin t → L) := by
  intro hind
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  let i0 : Fin t := ⟨0, by omega⟩
  let i1 : Fin t := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let M₁ : Submodule A (Fin t → L) :=
    { carrier := { f | ∀ i : Fin t, i ≠ i0 → f i = 0 }
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hf hg i hi => by simp [hf i hi, hg i hi]
      smul_mem' := fun r f hf i hi => by simp [hf i hi] }
  let M₂ : Submodule A (Fin t → L) :=
    { carrier := { f | f i0 = 0 }
      zero_mem' := rfl
      add_mem' := fun {f g} hf hg => by
        change f i0 + g i0 = 0
        change f i0 = 0 at hf
        change g i0 = 0 at hg
        rw [hf, hg, add_zero]
      smul_mem' := fun r {f} hf => by
        change r • f i0 = 0
        change f i0 = 0 at hf
        rw [hf, smul_zero] }
  have hcompl : IsCompl M₁ M₂ := by
    constructor
    · rw [disjoint_iff]
      ext f
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨hf1, hf2⟩
        ext i
        by_cases hi : i = i0
        · rw [hi]; exact hf2
        · exact hf1 i hi
      · intro hf
        rw [hf]
        exact ⟨M₁.zero_mem, M₂.zero_mem⟩
    · rw [codisjoint_iff]
      ext f
      simp only [Submodule.mem_top, iff_true]
      let f₁ : Fin t → L := fun i => if i = i0 then f i0 else 0
      let f₂ : Fin t → L := fun i => if i = i0 then 0 else f i
      have hf1 : f₁ ∈ M₁ := fun i hi => by simp [f₁, hi]
      have hf2 : f₂ ∈ M₂ := by simp [f₂, M₂]
      have hsum : f₁ + f₂ = f := by
        ext i
        by_cases hi : i = i0
        · simp [f₁, f₂, hi]
        · simp [f₁, f₂, hi]
      rw [← hsum]
      exact Submodule.add_mem_sup hf1 hf2
  rcases hind.2 M₁ M₂ hcompl with h1 | h2
  · let g : Fin t → L := fun i => if i = i0 then x else 0
    have hg : g ∈ M₁ := fun i hi => by simp [g, hi]
    rw [h1, Submodule.mem_bot] at hg
    have hgx : g i0 = 0 := congrFun hg i0
    simp [g] at hgx
    exact hx hgx
  · let g : Fin t → L := fun i => if i = i1 then x else 0
    have hg : g ∈ M₂ := by simp [g, M₂, hi01]
    rw [h2, Submodule.mem_bot] at hg
    have hgx : g i1 = 0 := congrFun hg i1
    simp [g] at hgx
    exact hx hgx

end General

section Example

structure ExAlg where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ

lemma ExAlg.ext {a b : ExAlg} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) : a = b := by
  cases a; cases b; congr

instance : Zero ExAlg where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

instance : One ExAlg where
  one := ⟨1, 0, 0, 0, 0, 0⟩

@[simp] lemma ExAlg.one_c0 : (1 : ExAlg).c0 = 1 := rfl
@[simp] lemma ExAlg.one_c1 : (1 : ExAlg).c1 = 0 := rfl
@[simp] lemma ExAlg.one_c2 : (1 : ExAlg).c2 = 0 := rfl
@[simp] lemma ExAlg.one_c3 : (1 : ExAlg).c3 = 0 := rfl
@[simp] lemma ExAlg.one_c4 : (1 : ExAlg).c4 = 0 := rfl
@[simp] lemma ExAlg.one_c5 : (1 : ExAlg).c5 = 0 := rfl

instance : Add ExAlg where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

@[simp] lemma ExAlg.add_c0 (a b : ExAlg) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma ExAlg.add_c1 (a b : ExAlg) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma ExAlg.add_c2 (a b : ExAlg) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma ExAlg.add_c3 (a b : ExAlg) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma ExAlg.add_c4 (a b : ExAlg) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] lemma ExAlg.add_c5 (a b : ExAlg) : (a + b).c5 = a.c5 + b.c5 := rfl

instance : Neg ExAlg where
  neg a := ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5⟩

instance : Sub ExAlg where
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5⟩

@[simp] lemma ExAlg.sub_c0 (a b : ExAlg) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma ExAlg.sub_c1 (a b : ExAlg) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma ExAlg.sub_c2 (a b : ExAlg) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma ExAlg.sub_c3 (a b : ExAlg) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma ExAlg.sub_c4 (a b : ExAlg) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] lemma ExAlg.sub_c5 (a b : ExAlg) : (a - b).c5 = a.c5 - b.c5 := rfl

instance : Mul ExAlg where
  mul a b :=
    ⟨a.c0 * b.c0,
     a.c0 * b.c1 + a.c1 * b.c0,
     a.c0 * b.c2 + a.c2 * b.c0,
     a.c0 * b.c3 + a.c1 * b.c2 + a.c3 * b.c0,
     a.c0 * b.c4 + a.c2 * b.c1 + a.c2 * b.c2 + a.c4 * b.c0,
     a.c0 * b.c5 + a.c1 * b.c4 + a.c3 * b.c1 + a.c3 * b.c2 + a.c5 * b.c0⟩

@[simp] lemma ExAlg.zero_c0 : (0 : ExAlg).c0 = 0 := rfl
@[simp] lemma ExAlg.zero_c1 : (0 : ExAlg).c1 = 0 := rfl
@[simp] lemma ExAlg.zero_c2 : (0 : ExAlg).c2 = 0 := rfl
@[simp] lemma ExAlg.zero_c3 : (0 : ExAlg).c3 = 0 := rfl
@[simp] lemma ExAlg.zero_c4 : (0 : ExAlg).c4 = 0 := rfl
@[simp] lemma ExAlg.zero_c5 : (0 : ExAlg).c5 = 0 := rfl

@[simp] lemma ExAlg.mul_c0 (a b : ExAlg) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma ExAlg.mul_c1 (a b : ExAlg) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma ExAlg.mul_c2 (a b : ExAlg) : (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl
@[simp] lemma ExAlg.mul_c3 (a b : ExAlg) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c3 * b.c0 := rfl
@[simp] lemma ExAlg.mul_c4 (a b : ExAlg) :
    (a * b).c4 = a.c0 * b.c4 + a.c2 * b.c1 + a.c2 * b.c2 + a.c4 * b.c0 := rfl
@[simp] lemma ExAlg.mul_c5 (a b : ExAlg) :
    (a * b).c5 = a.c0 * b.c5 + a.c1 * b.c4 + a.c3 * b.c1 + a.c3 * b.c2 + a.c5 * b.c0 := rfl

instance : SMul ℚ ExAlg where
  smul q a := ⟨q * a.c0, q * a.c1, q * a.c2, q * a.c3, q * a.c4, q * a.c5⟩

@[simp] lemma ExAlg.smul_c0 (q : ℚ) (a : ExAlg) : (q • a).c0 = q * a.c0 := rfl
@[simp] lemma ExAlg.smul_c1 (q : ℚ) (a : ExAlg) : (q • a).c1 = q * a.c1 := rfl
@[simp] lemma ExAlg.smul_c2 (q : ℚ) (a : ExAlg) : (q • a).c2 = q * a.c2 := rfl
@[simp] lemma ExAlg.smul_c3 (q : ℚ) (a : ExAlg) : (q • a).c3 = q * a.c3 := rfl
@[simp] lemma ExAlg.smul_c4 (q : ℚ) (a : ExAlg) : (q • a).c4 = q * a.c4 := rfl
@[simp] lemma ExAlg.smul_c5 (q : ℚ) (a : ExAlg) : (q • a).c5 = q * a.c5 := rfl

instance : Ring ExAlg where
  add_assoc a b c := by apply ExAlg.ext <;> exact add_assoc _ _ _
  zero_add a := by apply ExAlg.ext <;> exact zero_add _
  add_zero a := by apply ExAlg.ext <;> exact add_zero _
  nsmul := nsmulRec
  add_comm a b := by apply ExAlg.ext <;> exact add_comm _ _
  zsmul := zsmulRec
  neg_add_cancel a := by apply ExAlg.ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by apply ExAlg.ext <;> exact sub_eq_add_neg _ _
  mul_assoc a b c := by
    apply ExAlg.ext <;> simp <;> ring
  one_mul a := by
    apply ExAlg.ext <;> simp
  mul_one a := by
    apply ExAlg.ext <;> simp
  zero_mul a := by
    apply ExAlg.ext <;> simp
  mul_zero a := by
    apply ExAlg.ext <;> simp
  left_distrib a b c := by
    apply ExAlg.ext <;> simp <;> ring
  right_distrib a b c := by
    apply ExAlg.ext <;> simp <;> ring

instance : Algebra ℚ ExAlg where
  algebraMap :=
    { toFun := fun q => ⟨q, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by apply ExAlg.ext <;> simp
      map_zero' := rfl
      map_add' := fun x y => by apply ExAlg.ext <;> simp }
  commutes' q a := by apply ExAlg.ext <;> simp <;> ring
  smul_def' q a := by apply ExAlg.ext <;> simp

lemma exAlg_isUnit_iff (a : ExAlg) : IsUnit a ↔ a.c0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hmul := congrArg ExAlg.c0 u.mul_inv
    change u.val.c0 * u.inv.c0 = 1 at hmul
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro h0
    let s : ℚ := a.c0⁻¹
    let n : ExAlg := ⟨0, -s * a.c1, -s * a.c2, -s * a.c3, -s * a.c4, -s * a.c5⟩
    let p : ExAlg := 1 + n + n * n + n * n * n
    let b : ExAlg := s • p
    have ha : a = a.c0 • (1 - n) := by
      apply ExAlg.ext <;> simp [n, s] <;> field_simp [h0]
    have hn4 : n * n * n * n = 0 := by
      apply ExAlg.ext <;> simp [n] <;> ring
    have hmul1 : (1 - n) * p = 1 := by
      calc (1 - n) * (1 + n + n * n + n * n * n)
          = 1 - n * n * n * n := by
            simp only [sub_mul, one_mul, mul_add, mul_one, mul_assoc]
            abel
        _ = 1 := by rw [hn4, sub_zero]
    have hmul2 : p * (1 - n) = 1 := by
      calc (1 + n + n * n + n * n * n) * (1 - n)
          = 1 - n * n * n * n := by
            simp only [mul_sub, mul_one, add_mul, one_mul, mul_assoc]
            abel
        _ = 1 := by rw [hn4, sub_zero]
    refine ⟨⟨a, b, ?_, ?_⟩, rfl⟩
    · calc a * b = (a.c0 • (1 - n)) * (s • p) := congrArg (· * b) ha
        _ = (a.c0 * s) • ((1 - n) * p) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = (1 : ℚ) • (1 : ExAlg) := by rw [mul_inv_cancel₀ h0, hmul1]
        _ = 1 := one_smul ℚ 1
    · calc b * a = (s • p) * (a.c0 • (1 - n)) := congrArg (b * ·) ha
        _ = (s * a.c0) • (p * (1 - n)) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = (1 : ℚ) • (1 : ExAlg) := by rw [inv_mul_cancel₀ h0, hmul2]
        _ = 1 := one_smul ℚ 1

instance : Nontrivial ExAlg :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg ExAlg.c0 h)⟩⟩

instance : IsLocalRing ExAlg :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self (R := ExAlg)
    (fun a => by
      rw [exAlg_isUnit_iff, exAlg_isUnit_iff]
      by_cases h : a.c0 = 0
      · right
        change (1 : ℚ) - a.c0 ≠ 0
        rw [h, sub_zero]
        exact one_ne_zero
      · exact Or.inl h)

def exAlgEquivFin6 : ExAlg ≃ₗ[ℚ] (Fin 6 → ℚ) where
  toFun a i :=
    match i with
    | ⟨0, _⟩ => a.c0
    | ⟨1, _⟩ => a.c1
    | ⟨2, _⟩ => a.c2
    | ⟨3, _⟩ => a.c3
    | ⟨4, _⟩ => a.c4
    | ⟨5, _⟩ => a.c5
  map_add' a b := by
    ext i
    fin_cases i <;> rfl
  map_smul' q a := by
    ext i
    fin_cases i <;> rfl
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩
  left_inv a := by cases a; rfl
  right_inv f := by
    ext i
    fin_cases i <;> rfl

lemma exAlg_finite : Module.Finite ℚ ExAlg :=
  Module.Finite.equiv exAlgEquivFin6.symm

lemma exAlg_artinian : IsArtinianRing ExAlg :=
  haveI : Module.Finite ℚ ExAlg := exAlg_finite
  IsArtinianRing.of_finite ℚ ExAlg

lemma exAlg_op_artinian : IsArtinianRing ExAlgᵐᵒᵖ :=
  haveI : Module.Finite ℚ ExAlg := exAlg_finite
  haveI : Module.Finite ℚ ExAlgᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv ℚ (M := ExAlg))
  IsArtinianRing.of_finite ℚ ExAlgᵐᵒᵖ

lemma exAlg_not_left_injective : ¬ Module.Injective ExAlg ExAlg := by
  intro hinj
  let I : Ideal ExAlg :=
    { carrier := { a | a.c0 = 0 ∧ a.c1 = 0 ∧ a.c2 = 0 ∧ a.c3 = 0 ∧ a.c4 = 0 }
      zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
      add_mem' := fun ⟨h0, h1, h2, h3, h4⟩ ⟨g0, g1, g2, g3, g4⟩ =>
        ⟨by change _ + _ = 0; rw [h0, g0, add_zero],
         by change _ + _ = 0; rw [h1, g1, add_zero],
         by change _ + _ = 0; rw [h2, g2, add_zero],
         by change _ + _ = 0; rw [h3, g3, add_zero],
         by change _ + _ = 0; rw [h4, g4, add_zero]⟩
      smul_mem' := fun r a ⟨h0, h1, h2, h3, h4⟩ =>
        ⟨by change r.c0 * a.c0 = 0; rw [h0, mul_zero],
         by change r.c0 * a.c1 + r.c1 * a.c0 = 0; rw [h0, h1]; ring,
         by change r.c0 * a.c2 + r.c2 * a.c0 = 0; rw [h0, h2]; ring,
         by change r.c0 * a.c3 + r.c1 * a.c2 + r.c3 * a.c0 = 0; rw [h0, h2, h3]; ring,
         by change r.c0 * a.c4 + r.c2 * a.c1 + r.c2 * a.c2 + r.c4 * a.c0 = 0; rw [h0, h1, h2, h4]; ring⟩ }
  let g : I →ₗ[ExAlg] ExAlg :=
    { toFun := fun a => ⟨0, 0, 0, a.val.c5, 0, 0⟩
      map_add' := fun a b => by apply ExAlg.ext <;> simp
      map_smul' := fun r a => by
        rcases a.property with ⟨h0, h1, h2, h3, h4⟩
        apply ExAlg.ext <;> simp [h0, h1, h2, h3, h4] }
  obtain ⟨f, hf⟩ := hinj.out I.subtype Subtype.val_injective g
  let x : I := ⟨⟨0, 0, 0, 0, 0, 1⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have h1 : f x.val = ⟨0, 0, 0, 1, 0, 0⟩ := hf x
  have h2 : f x.val = x.val * f 1 := by
    calc f x.val = f (x.val • (1 : ExAlg)) := by rw [smul_eq_mul, mul_one]
      _ = x.val • f 1 := f.map_smul x.val 1
      _ = x.val * f 1 := rfl
  have h3 := congrArg ExAlg.c3 (h1.symm.trans h2)
  change (1 : ℚ) = 0 * (f 1).c3 + 0 * (f 1).c2 + 0 * (f 1).c0 at h3
  ring_nf at h3
  exact one_ne_zero h3

lemma exAlg_not_right_injective : ¬ Module.Injective ExAlgᵐᵒᵖ ExAlgᵐᵒᵖ := by
  intro hinj
  let I : Ideal ExAlgᵐᵒᵖ :=
    { carrier := { a | a.unop.c0 = 0 ∧ a.unop.c1 = 0 ∧ a.unop.c2 = 0 ∧ a.unop.c3 = 0 ∧ a.unop.c4 = 0 }
      zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
      add_mem' := fun ⟨h0, h1, h2, h3, h4⟩ ⟨g0, g1, g2, g3, g4⟩ =>
        ⟨by change _ + _ = 0; rw [h0, g0, add_zero],
         by change _ + _ = 0; rw [h1, g1, add_zero],
         by change _ + _ = 0; rw [h2, g2, add_zero],
         by change _ + _ = 0; rw [h3, g3, add_zero],
         by change _ + _ = 0; rw [h4, g4, add_zero]⟩
      smul_mem' := fun r a ⟨h0, h1, h2, h3, h4⟩ =>
        ⟨by change a.unop.c0 * r.unop.c0 = 0; rw [h0, zero_mul],
         by change a.unop.c0 * r.unop.c1 + a.unop.c1 * r.unop.c0 = 0; rw [h0, h1]; ring,
         by change a.unop.c0 * r.unop.c2 + a.unop.c2 * r.unop.c0 = 0; rw [h0, h2]; ring,
         by change a.unop.c0 * r.unop.c3 + a.unop.c1 * r.unop.c2 + a.unop.c3 * r.unop.c0 = 0;
            rw [h0, h1, h3]; ring,
         by change a.unop.c0 * r.unop.c4 + a.unop.c2 * r.unop.c1 + a.unop.c2 * r.unop.c2 +
              a.unop.c4 * r.unop.c0 = 0;
            rw [h0, h2, h4]; ring⟩ }
  let g : I →ₗ[ExAlgᵐᵒᵖ] ExAlgᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op ⟨0, 0, 0, 0, a.val.unop.c5, 0⟩
      map_add' := fun a b => by
        apply MulOpposite.unop_injective
        apply ExAlg.ext <;> simp
      map_smul' := fun r a => by
        rcases a.property with ⟨h0, h1, h2, h3, h4⟩
        apply MulOpposite.unop_injective
        apply ExAlg.ext <;> simp [h0, h1, h3] }
  obtain ⟨f, hf⟩ := hinj.out I.subtype Subtype.val_injective g
  let x : I := ⟨MulOpposite.op ⟨0, 0, 0, 0, 0, 1⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have h1 : (f x.val).unop = ⟨0, 0, 0, 0, 1, 0⟩ := congrArg MulOpposite.unop (hf x)
  have h2 : f x.val = x.val * f 1 := by
    calc f x.val = f (x.val • (1 : ExAlgᵐᵒᵖ)) := by rw [smul_eq_mul, mul_one]
      _ = x.val • f 1 := f.map_smul x.val 1
      _ = x.val * f 1 := rfl
  have h2' : (f x.val).unop = (f 1).unop * x.val.unop := congrArg MulOpposite.unop h2
  have h3 := congrArg ExAlg.c4 (h1.symm.trans h2')
  change (1 : ℚ) = (f 1).unop.c0 * 0 + (f 1).unop.c2 * 0 + (f 1).unop.c2 * 0 +
    (f 1).unop.c4 * 0 at h3
  ring_nf at h3
  exact one_ne_zero h3

def exXZ : ExAlg := ⟨0, 0, 0, 1, 0, 0⟩

lemma mem_rightAnn_exAlg_iff (b : ExAlg) :
    b ∈ rightAnnihilator ExAlg (nonunitsIdeal ExAlg : Set ExAlg) ↔
      b.c0 = 0 ∧ b.c1 = 0 ∧ b.c2 = 0 ∧ b.c4 = 0 := by
  constructor
  · intro hb
    have hx : (⟨0, 1, 0, 0, 0, 0⟩ : ExAlg) ∈ (nonunitsIdeal ExAlg : Set ExAlg) := by
      change ¬ IsUnit (⟨0, 1, 0, 0, 0, 0⟩ : ExAlg)
      rw [exAlg_isUnit_iff]
      simp
    have hz : (⟨0, 0, 1, 0, 0, 0⟩ : ExAlg) ∈ (nonunitsIdeal ExAlg : Set ExAlg) := by
      change ¬ IsUnit (⟨0, 0, 1, 0, 0, 0⟩ : ExAlg)
      rw [exAlg_isUnit_iff]
      simp
    have hxb := hb _ hx
    have hzb := hb _ hz
    have hc0 : b.c0 = 0 := by
      have := congrArg ExAlg.c1 hxb
      change 0 * b.c1 + 1 * b.c0 = 0 at this
      linarith
    have hc2 : b.c2 = 0 := by
      have := congrArg ExAlg.c3 hxb
      change 0 * b.c3 + 1 * b.c2 + 0 * b.c0 = 0 at this
      linarith
    have hc4 : b.c4 = 0 := by
      have := congrArg ExAlg.c5 hxb
      change 0 * b.c5 + 1 * b.c4 + 0 * b.c1 + 0 * b.c2 + 0 * b.c0 = 0 at this
      linarith
    have hc1 : b.c1 = 0 := by
      have := congrArg ExAlg.c4 hzb
      change 0 * b.c4 + 1 * b.c1 + 1 * b.c2 + 0 * b.c0 = 0 at this
      linarith
    exact ⟨hc0, hc1, hc2, hc4⟩
  · rintro ⟨h0, h1, h2, h4⟩ a ha
    have ha0 : a.c0 = 0 := by
      change ¬ IsUnit a at ha
      rw [exAlg_isUnit_iff] at ha
      push_neg at ha
      exact ha
    apply ExAlg.ext <;> change _ = _ <;> simp [ha0, h0, h1, h2, h4]

lemma mem_cyclicRightIdeal_exXZ_iff (b : ExAlg) :
    b ∈ cyclicRightIdeal ExAlg exXZ ↔ b.c0 = 0 ∧ b.c1 = 0 ∧ b.c2 = 0 ∧ b.c4 = 0 := by
  rw [cyclicRightIdeal, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg ExAlg.c0 hr
    have h1 := congrArg ExAlg.c1 hr
    have h2 := congrArg ExAlg.c2 hr
    have h4 := congrArg ExAlg.c4 hr
    change 0 * r.unop.c0 = b.c0 at h0
    change 0 * r.unop.c1 + 0 * r.unop.c0 = b.c1 at h1
    change 0 * r.unop.c2 + 0 * r.unop.c0 = b.c2 at h2
    change 0 * r.unop.c4 + 0 * r.unop.c1 + 0 * r.unop.c2 + 0 * r.unop.c0 = b.c4 at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h4⟩
    refine ⟨MulOpposite.op ⟨b.c3, b.c5, 0, 0, 0, 0⟩, ?_⟩
    apply ExAlg.ext <;> change _ = _ <;> simp [exXZ, h0, h1, h2, h4]

lemma rightAnn_eq_cyclicRightIdeal_exXZ :
    rightAnnihilator ExAlg (nonunitsIdeal ExAlg : Set ExAlg) = cyclicRightIdeal ExAlg exXZ := by
  ext b
  rw [mem_rightAnn_exAlg_iff, mem_cyclicRightIdeal_exXZ_iff]

lemma mem_doubleAnn_exXZ_iff (a : ExAlg) :
    a ∈ doubleAnnihilatorIdeal ExAlg exXZ ↔ a.c0 = 0 ∧ a.c1 = 0 := by
  constructor
  · intro ha
    have h0 : a.c0 = 0 := by
      have hb : exXZ * ⟨0, 0, 0, 0, 0, 1⟩ = 0 := by
        apply ExAlg.ext <;> change _ = _ <;> simp [exXZ]
      have hab := congrArg ExAlg.c5 (ha _ hb)
      change a.c0 * 1 + a.c1 * 0 + a.c3 * 0 + a.c3 * 0 + a.c5 * 0 = 0 at hab
      linarith
    have h1 : a.c1 = 0 := by
      have hb : exXZ * ⟨0, 0, 0, 0, 1, 0⟩ = 0 := by
        apply ExAlg.ext <;> change _ = _ <;> simp [exXZ]
      have hab := congrArg ExAlg.c5 (ha _ hb)
      change a.c0 * 0 + a.c1 * 1 + a.c3 * 0 + a.c3 * 0 + a.c5 * 0 = 0 at hab
      linarith
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ b hb
    have hb0 : b.c0 = 0 := by
      have := congrArg ExAlg.c3 hb
      change 0 * b.c3 + 0 * b.c2 + 1 * b.c0 = 0 at this
      linarith
    have hb12 : b.c1 + b.c2 = 0 := by
      have := congrArg ExAlg.c5 hb
      change 0 * b.c5 + 0 * b.c4 + 1 * b.c1 + 1 * b.c2 + 0 * b.c0 = 0 at this
      linarith
    apply ExAlg.ext
    · change a.c0 * b.c0 = 0; rw [h0, zero_mul]
    · change a.c0 * b.c1 + a.c1 * b.c0 = 0; rw [h0, h1]; ring
    · change a.c0 * b.c2 + a.c2 * b.c0 = 0; rw [h0, hb0]; ring
    · change a.c0 * b.c3 + a.c1 * b.c2 + a.c3 * b.c0 = 0; rw [h0, h1, hb0]; ring
    · change a.c0 * b.c4 + a.c2 * b.c1 + a.c2 * b.c2 + a.c4 * b.c0 = 0
      rw [h0, hb0]
      calc 0 * b.c4 + a.c2 * b.c1 + a.c2 * b.c2 + a.c4 * 0
          = a.c2 * (b.c1 + b.c2) := by ring
        _ = 0 := by rw [hb12, mul_zero]
    · change a.c0 * b.c5 + a.c1 * b.c4 + a.c3 * b.c1 + a.c3 * b.c2 + a.c5 * b.c0 = 0
      rw [h0, h1, hb0]
      calc 0 * b.c5 + 0 * b.c4 + a.c3 * b.c1 + a.c3 * b.c2 + a.c5 * 0
          = a.c3 * (b.c1 + b.c2) := by ring
        _ = 0 := by rw [hb12, mul_zero]

lemma exAlg_doubleAnn_eq_top_of_c2_ne_zero (M : Submodule ExAlg (doubleAnnihilatorIdeal ExAlg exXZ))
    {m : doubleAnnihilatorIdeal ExAlg exXZ} (hm : m ∈ M) (hc : m.val.c2 ≠ 0) : M = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hm01 := (mem_doubleAnn_exXZ_iff m.val).mp m.property
  have hw01 := (mem_doubleAnn_exXZ_iff w.val).mp w.property
  let c : ℚ := m.val.c2
  have hc' : c ≠ 0 := hc
  let d : ℚ := m.val.c3
  let e : ℚ := m.val.c4
  let f : ℚ := m.val.c5
  let r0 : ℚ := w.val.c2 / c
  let r1 : ℚ := (w.val.c3 - r0 * d) / c
  let r2 : ℚ := (w.val.c4 - r0 * e) / c
  let r3 : ℚ := (w.val.c5 - r0 * f - r1 * e) / c
  let r : ExAlg := ⟨r0, r1, r2, r3, 0, 0⟩
  have hrm : r • m = w := by
    ext
    apply ExAlg.ext
    · change r.c0 * m.val.c0 = w.val.c0
      rw [hm01.1, hw01.1, mul_zero]
    · change r.c0 * m.val.c1 + r.c1 * m.val.c0 = w.val.c1
      rw [hm01.1, hm01.2, hw01.2]; ring
    · change r.c0 * m.val.c2 + r.c2 * m.val.c0 = w.val.c2
      rw [hm01.1]
      change r0 * c + r2 * 0 = w.val.c2
      simp only [r0, mul_zero, add_zero]
      exact div_mul_cancel₀ _ hc'
    · change r.c0 * m.val.c3 + r.c1 * m.val.c2 + r.c3 * m.val.c0 = w.val.c3
      rw [hm01.1]
      change r0 * d + r1 * c + r3 * 0 = w.val.c3
      simp only [r1, mul_zero, add_zero]
      rw [div_mul_cancel₀ _ hc']
      ring
    · change r.c0 * m.val.c4 + r.c2 * m.val.c1 + r.c2 * m.val.c2 + r.c4 * m.val.c0 = w.val.c4
      rw [hm01.1, hm01.2]
      change r0 * e + r2 * 0 + r2 * c + 0 * 0 = w.val.c4
      simp only [r2, mul_zero, add_zero]
      rw [div_mul_cancel₀ _ hc']
      ring
    · change r.c0 * m.val.c5 + r.c1 * m.val.c4 + r.c3 * m.val.c1 + r.c3 * m.val.c2 +
        r.c5 * m.val.c0 = w.val.c5
      rw [hm01.1, hm01.2]
      change r0 * f + r1 * e + r3 * 0 + r3 * c + 0 * 0 = w.val.c5
      simp only [r3, mul_zero, add_zero]
      rw [div_mul_cancel₀ _ hc']
      ring
  rw [← hrm]
  exact M.smul_mem r hm

lemma exAlg_doubleAnn_indecomposable :
    IsIndecomposableModule ExAlg (doubleAnnihilatorIdeal ExAlg exXZ) := by
  constructor
  · let z : doubleAnnihilatorIdeal ExAlg exXZ :=
      ⟨⟨0, 0, 1, 0, 0, 0⟩, (mem_doubleAnn_exXZ_iff _).mpr ⟨rfl, rfl⟩⟩
    refine ⟨⟨z, 0, ?_⟩⟩
    intro h
    have h2 := congrArg (fun a : doubleAnnihilatorIdeal ExAlg exXZ => a.val.c2) h
    exact one_ne_zero h2
  · intro M₁ M₂ hcompl
    let z : doubleAnnihilatorIdeal ExAlg exXZ :=
      ⟨⟨0, 0, 1, 0, 0, 0⟩, (mem_doubleAnn_exXZ_iff _).mpr ⟨rfl, rfl⟩⟩
    have hz : z ∈ M₁ ⊔ M₂ := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hz with ⟨m₁, hm₁, m₂, hm₂, hsum⟩
    have hc2 : m₁.val.c2 + m₂.val.c2 = 1 :=
      congrArg (fun a : doubleAnnihilatorIdeal ExAlg exXZ => a.val.c2) hsum
    by_cases h1 : m₁.val.c2 ≠ 0
    · right
      have htop : M₁ = ⊤ := exAlg_doubleAnn_eq_top_of_c2_ne_zero M₁ hm₁ h1
      have hinf := hcompl.inf_eq_bot
      rw [htop, top_inf_eq] at hinf
      exact hinf
    · left
      push_neg at h1
      have h2 : m₂.val.c2 ≠ 0 := by linarith
      have htop : M₂ = ⊤ := exAlg_doubleAnn_eq_top_of_c2_ne_zero M₂ hm₂ h2
      have hinf := hcompl.inf_eq_bot
      rw [htop, inf_top_eq] at hinf
      exact hinf

noncomputable def exAlg_doubleDual_equiv_doubleAnn :
    DoubleDual ExAlg (SimpleLeftModule ExAlg) ≃ₗ[ExAlg] doubleAnnihilatorIdeal ExAlg exXZ :=
  (doubleDualEquivHomRightAnn (A := ExAlg)).trans
    ((homLeftEquivOfRightEquiv (LinearEquiv.ofEq _ _ rightAnn_eq_cyclicRightIdeal_exXZ)).trans
      (homCyclicRightIdealEquivDoubleAnn exXZ))

lemma exAlg_doubleDual_indecomposable :
    IsIndecomposableModule ExAlg (DoubleDual ExAlg (SimpleLeftModule ExAlg)) :=
  isIndecomposable_of_linearEquiv exAlg_doubleDual_equiv_doubleAnn exAlg_doubleAnn_indecomposable

def exLocalQAlgebra : LocalQAlgebra where
  carrier := ExAlg
  ring := inferInstance
  algebra := inferInstance
  localRing := inferInstance

end Example

end OMA.P_mo_289309

theorem OMA.solution : type_of% @OMA.S_mo_289309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨OMA.P_mo_289309.exLocalQAlgebra, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_289309.exAlg_finite
    · exact OMA.P_mo_289309.exAlg_artinian
    · exact OMA.P_mo_289309.exAlg_op_artinian
    · exact OMA.P_mo_289309.exAlg_not_left_injective
    · exact OMA.P_mo_289309.exAlg_not_right_injective
    · exact OMA.P_mo_289309.isSimpleModule_simpleLeftModule
    · exact OMA.P_mo_289309.exAlg_doubleDual_indecomposable
  · intro A _ _
    exact ⟨⟨OMA.P_mo_289309.leftDualEquivRightAnn⟩,
      ⟨OMA.P_mo_289309.doubleDualEquivHomRightAnn⟩⟩
  · intro A _ _ n y ⟨e⟩
    refine ⟨(OMA.P_mo_289309.doubleDualEquivHomRightAnn (A := A)).trans
      ((OMA.P_mo_289309.homLeftEquivOfRightEquiv e).trans
        (OMA.P_mo_289309.piHomEquiv.trans
          (LinearEquiv.piCongrRight fun i =>
            OMA.P_mo_289309.homCyclicRightIdealEquivDoubleAnn (y i))))⟩
  · intro A _ _ t ⟨e⟩
    let equiv : DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        (Fin t → leftAnnihilator A (nonunitsIdeal A : Set A)) :=
      (OMA.P_mo_289309.doubleDualEquivHomRightAnn (A := A)).trans
        ((OMA.P_mo_289309.homLeftEquivOfRightEquiv e).trans
          (OMA.P_mo_289309.piHomEquiv.trans
            (LinearEquiv.piCongrRight fun _ =>
              OMA.P_mo_289309.homSimpleRightEquivLeftAnn (A := A))))
    refine ⟨⟨equiv⟩, fun ht hnt hind => ?_⟩
    exact OMA.P_mo_289309.not_isIndecomposable_fin_pi ht hnt
      (OMA.P_mo_289309.isIndecomposable_of_linearEquiv equiv.symm hind)
