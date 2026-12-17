import OMAStatements.S_mo_295443

open OMA.S_mo_295443
open CategoryTheory ModuleCat.Algebra

namespace OMA.P_mo_295443

universe u

section Model

variable (K : Type u) [Field K] (n : ℕ)

/-- Explicit 2n+2-dimensional K-algebra model of FermatAlg K n. -/
structure Model where
  c0 : K
  c1 : Fin n → K
  c2 : Fin n → K
  c3 : K

variable {K n}

lemma Model.ext_iff {a b : Model K n} :
    a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 ∧ a.c2 = b.c2 ∧ a.c3 = b.c3 := by
  cases a; cases b; simp

lemma Model.ext {a b : Model K n} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b :=
  Model.ext_iff.mpr ⟨h0, h1, h2, h3⟩

instance : Zero (Model K n) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Model K n) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Model K n) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance : Neg (Model K n) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance : Sub (Model K n) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩

instance : Mul (Model K n) :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0,
     fun i => a.c0 * b.c1 i + b.c0 * a.c1 i,
     fun i => a.c0 * b.c2 i + b.c0 * a.c2 i + a.c1 i * b.c1 i,
     a.c0 * b.c3 + b.c0 * a.c3 + ∑ i : Fin n, (a.c1 i * b.c2 i + a.c2 i * b.c1 i)⟩⟩

instance : SMul K (Model K n) :=
  ⟨fun r a => ⟨r * a.c0, fun i => r * a.c1 i, fun i => r * a.c2 i, r * a.c3⟩⟩

@[simp] lemma Model.zero_c0 : (0 : Model K n).c0 = 0 := rfl
@[simp] lemma Model.zero_c1 : (0 : Model K n).c1 = 0 := rfl
@[simp] lemma Model.zero_c2 : (0 : Model K n).c2 = 0 := rfl
@[simp] lemma Model.zero_c3 : (0 : Model K n).c3 = 0 := rfl
@[simp] lemma Model.one_c0 : (1 : Model K n).c0 = 1 := rfl
@[simp] lemma Model.one_c1 : (1 : Model K n).c1 = 0 := rfl
@[simp] lemma Model.one_c2 : (1 : Model K n).c2 = 0 := rfl
@[simp] lemma Model.one_c3 : (1 : Model K n).c3 = 0 := rfl
@[simp] lemma Model.add_c0 (a b : Model K n) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma Model.add_c1 (a b : Model K n) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma Model.add_c2 (a b : Model K n) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma Model.add_c3 (a b : Model K n) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma Model.neg_c0 (a : Model K n) : (-a).c0 = -a.c0 := rfl
@[simp] lemma Model.neg_c1 (a : Model K n) : (-a).c1 = -a.c1 := rfl
@[simp] lemma Model.neg_c2 (a : Model K n) : (-a).c2 = -a.c2 := rfl
@[simp] lemma Model.neg_c3 (a : Model K n) : (-a).c3 = -a.c3 := rfl
@[simp] lemma Model.sub_c0 (a b : Model K n) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma Model.sub_c1 (a b : Model K n) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma Model.sub_c2 (a b : Model K n) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma Model.sub_c3 (a b : Model K n) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma Model.mul_c0 (a b : Model K n) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma Model.mul_c1 (a b : Model K n) (i : Fin n) :
    (a * b).c1 i = a.c0 * b.c1 i + b.c0 * a.c1 i := rfl
@[simp] lemma Model.mul_c2 (a b : Model K n) (i : Fin n) :
    (a * b).c2 i = a.c0 * b.c2 i + b.c0 * a.c2 i + a.c1 i * b.c1 i := rfl
@[simp] lemma Model.mul_c3 (a b : Model K n) :
    (a * b).c3 = a.c0 * b.c3 + b.c0 * a.c3 +
      ∑ i : Fin n, (a.c1 i * b.c2 i + a.c2 i * b.c1 i) := rfl
@[simp] lemma Model.smul_c0 (r : K) (a : Model K n) : (r • a).c0 = r * a.c0 := rfl
@[simp] lemma Model.smul_c1 (r : K) (a : Model K n) (i : Fin n) : (r • a).c1 i = r * a.c1 i := rfl
@[simp] lemma Model.smul_c2 (r : K) (a : Model K n) (i : Fin n) : (r • a).c2 i = r * a.c2 i := rfl
@[simp] lemma Model.smul_c3 (r : K) (a : Model K n) : (r • a).c3 = r * a.c3 := rfl

instance : CommRing (Model K n) where
  add_assoc a b c := Model.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Model.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero a := Model.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm a b := Model.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := Model.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := Model.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    apply Model.ext
    · simp [mul_assoc]
    · funext i; simp; ring
    · funext i; simp; ring
    · simp only [Model.mul_c0, Model.mul_c1, Model.mul_c2, Model.mul_c3]
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      have hsum :
          ∑ i : Fin n, (a.c0 * b.c1 i * c.c2 i + b.c0 * a.c1 i * c.c2 i +
            (a.c0 * b.c2 i * c.c1 i + b.c0 * a.c2 i * c.c1 i + a.c1 i * b.c1 i * c.c1 i)) +
          ∑ i : Fin n, (c.c0 * a.c1 i * b.c2 i + c.c0 * a.c2 i * b.c1 i) =
          ∑ i : Fin n, (a.c0 * (b.c1 i * c.c2 i) + a.c0 * (b.c2 i * c.c1 i)) +
          ∑ i : Fin n, (a.c1 i * (b.c0 * c.c2 i) + a.c1 i * (c.c0 * b.c2 i) +
            a.c1 i * (b.c1 i * c.c1 i) +
            (a.c2 i * (b.c0 * c.c1 i) + a.c2 i * (c.c0 * b.c1 i))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      simp only [mul_assoc] at hsum ⊢
      linear_combination hsum
  one_mul a := by
    apply Model.ext
    · simp
    · funext i; simp
    · funext i; simp
    · simp
  mul_one a := by
    apply Model.ext
    · simp
    · funext i; simp
    · funext i; simp
    · simp
  left_distrib a b c := by
    apply Model.ext
    · simp [mul_add]
    · funext i; simp; ring
    · funext i; simp; ring
    · simp only [Model.mul_c0, Model.mul_c1, Model.mul_c2, Model.mul_c3,
        Model.add_c0, Model.add_c1, Model.add_c2, Model.add_c3, Pi.add_apply]
      have hsum :
          ∑ i : Fin n, (a.c1 i * (b.c2 i + c.c2 i) + a.c2 i * (b.c1 i + c.c1 i)) =
          ∑ i : Fin n, (a.c1 i * b.c2 i + a.c2 i * b.c1 i) +
          ∑ i : Fin n, (a.c1 i * c.c2 i + a.c2 i * c.c1 i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      linear_combination hsum
  right_distrib a b c := by
    apply Model.ext
    · simp [add_mul]
    · funext i; simp; ring
    · funext i; simp; ring
    · simp only [Model.mul_c0, Model.mul_c1, Model.mul_c2, Model.mul_c3,
        Model.add_c0, Model.add_c1, Model.add_c2, Model.add_c3, Pi.add_apply]
      have hsum :
          ∑ i : Fin n, ((a.c1 i + b.c1 i) * c.c2 i + (a.c2 i + b.c2 i) * c.c1 i) =
          ∑ i : Fin n, (a.c1 i * c.c2 i + a.c2 i * c.c1 i) +
          ∑ i : Fin n, (b.c1 i * c.c2 i + b.c2 i * c.c1 i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      linear_combination hsum
  zero_mul a := by
    apply Model.ext
    · simp
    · funext i; simp
    · funext i; simp
    · simp
  mul_zero a := by
    apply Model.ext
    · simp
    · funext i; simp
    · funext i; simp
    · simp
  mul_comm a b := by
    apply Model.ext
    · simp [mul_comm]
    · funext i; simp; ring
    · funext i; simp; ring
    · simp only [Model.mul_c0, Model.mul_c1, Model.mul_c2, Model.mul_c3]
      have hsum :
          ∑ i : Fin n, (a.c1 i * b.c2 i + a.c2 i * b.c1 i) =
          ∑ i : Fin n, (b.c1 i * a.c2 i + b.c2 i * a.c1 i) := by
        apply Finset.sum_congr rfl; intro i _; ring
      linear_combination hsum

instance : Algebra K (Model K n) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by
        apply Model.ext
        · simp
        · funext i; simp
        · funext i; simp
        · simp
      map_zero' := rfl
      map_add' := fun r s => by apply Model.ext <;> simp }
  commutes' := fun r a => mul_comm _ _
  smul_def' := fun r a => by
    apply Model.ext
    · simp
    · funext i; simp
    · funext i; simp
    · simp

/-- The generator x_i in Model K n. -/
def Model.x (i : Fin n) : Model K n := ⟨0, Pi.single i 1, 0, 0⟩

lemma Model.x_mul_x_of_ne {i j : Fin n} (h : i ≠ j) :
    Model.x (K := K) i * Model.x j = 0 := by
  apply Model.ext
  · simp [Model.x]
  · funext k; simp [Model.x]
  · funext k
    simp only [Model.mul_c2, Model.x, zero_mul, add_zero, zero_add, Model.zero_c2, Pi.zero_apply]
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne h]
    · simp [Pi.single_eq_of_ne hki]
  · simp [Model.x]

lemma Model.x_sq (i : Fin n) :
    Model.x (K := K) i ^ 2 = ⟨0, 0, Pi.single i 1, 0⟩ := by
  rw [sq]
  apply Model.ext
  · simp [Model.x]
  · funext k; simp [Model.x]
  · funext k
    simp only [Model.mul_c2, Model.x, zero_mul, add_zero, zero_add]
    by_cases hki : k = i
    · subst hki; simp
    · simp [Pi.single_eq_of_ne hki]
  · simp [Model.x]

lemma Model.x_cube (i : Fin n) :
    Model.x (K := K) i ^ 3 = ⟨0, 0, 0, 1⟩ := by
  rw [pow_succ, Model.x_sq]
  apply Model.ext
  · simp [Model.x]
  · funext k; simp [Model.x]
  · funext k; simp [Model.x]
  · simp only [Model.mul_c3, Model.x, zero_mul, add_zero, zero_add, Pi.zero_apply, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The generator x_i in FermatAlg K n. -/
noncomputable def xElem (K : Type u) [Field K] (n : ℕ) (i : Fin n) : FermatAlg K n :=
  Ideal.Quotient.mk (fermatIdeal K n) (MvPolynomial.X i)

/-- The socle generator s = x_0^3 in FermatAlg K n. -/
noncomputable def sElem (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) : FermatAlg K n :=
  xElem K n ⟨0, by omega⟩ ^ 3

lemma xElem_mul_xElem_of_ne (K : Type u) [Field K] (n : ℕ) {i j : Fin n} (h : i ≠ j) :
    xElem K n i * xElem K n j = 0 := by
  change Ideal.Quotient.mk (fermatIdeal K n) (MvPolynomial.X i * MvPolynomial.X j) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨i, j, h, rfl⟩)

lemma xElem_cube_eq (K : Type u) [Field K] (n : ℕ) (i j : Fin n) :
    xElem K n i ^ 3 = xElem K n j ^ 3 := by
  rw [← sub_eq_zero]
  change Ideal.Quotient.mk (fermatIdeal K n) (MvPolynomial.X i ^ 3 - MvPolynomial.X j ^ 3) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr ⟨i, j, rfl⟩)

lemma xElem_cube_eq_sElem (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    xElem K n i ^ 3 = sElem K n hn :=
  xElem_cube_eq K n i ⟨0, by omega⟩

lemma xElem_pow_four (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    xElem K n i ^ 4 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, i ≠ j := by
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by subst h0; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  calc xElem K n i ^ 4
      = xElem K n i * xElem K n i ^ 3 := by ring
    _ = xElem K n i * xElem K n j ^ 3 := by rw [xElem_cube_eq K n i j]
    _ = (xElem K n i * xElem K n j) * xElem K n j ^ 2 := by ring
    _ = 0 := by rw [xElem_mul_xElem_of_ne K n hj, zero_mul]

/-- The K-algebra homomorphism FermatAlg K n →ₐ[K] Model K n. -/
noncomputable def toModel (K : Type u) [Field K] (n : ℕ) : FermatAlg K n →ₐ[K] Model K n :=
  Ideal.Quotient.liftₐ (fermatIdeal K n) (MvPolynomial.aeval (Model.x (K := K) (n := n))) <| by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro q (⟨i, j, h, rfl⟩ | ⟨i, j, rfl⟩)
      · simp [Model.x_mul_x_of_ne h]
      · simp [Model.x_cube]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]

@[simp] lemma toModel_xElem (K : Type u) [Field K] (n : ℕ) (i : Fin n) :
    toModel K n (xElem K n i) = Model.x i :=
  MvPolynomial.aeval_X _ _

@[simp] lemma toModel_sElem (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    toModel K n (sElem K n hn) = ⟨0, 0, 0, 1⟩ := by
  simp [sElem, Model.x_cube]

lemma toModel_algebraMap (K : Type u) [Field K] (n : ℕ) (r : K) :
    toModel K n (algebraMap K (FermatAlg K n) r) = ⟨r, 0, 0, 0⟩ := by
  rw [AlgHom.commutes]
  rfl

lemma toModel_algebraMap_c0 (K : Type u) [Field K] (n : ℕ) (r : K) :
    (toModel K n (algebraMap K (FermatAlg K n) r)).c0 = r := by
  rw [toModel_algebraMap]

/-- The inverse K-linear map Model K n → FermatAlg K n. -/
noncomputable def ofModel (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (m : Model K n) :
    FermatAlg K n :=
  algebraMap K (FermatAlg K n) m.c0 +
    ∑ i : Fin n, algebraMap K (FermatAlg K n) (m.c1 i) * xElem K n i +
    ∑ i : Fin n, algebraMap K (FermatAlg K n) (m.c2 i) * xElem K n i ^ 2 +
    algebraMap K (FermatAlg K n) m.c3 * sElem K n hn

lemma toModel_ofModel (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (m : Model K n) :
    toModel K n (ofModel K n hn m) = m := by
  have h1 := toModel_algebraMap K n
  have hsum_c0 : ∀ f : Fin n → Model K n, (∑ i, f i).c0 = ∑ i, (f i).c0 := by
    intro f; induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum_c1 : ∀ (f : Fin n → Model K n) (j : Fin n), (∑ i, f i).c1 j = ∑ i, (f i).c1 j := by
    intro f j; induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum_c2 : ∀ (f : Fin n → Model K n) (j : Fin n), (∑ i, f i).c2 j = ∑ i, (f i).c2 j := by
    intro f j; induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum_c3 : ∀ f : Fin n → Model K n, (∑ i, f i).c3 = ∑ i, (f i).c3 := by
    intro f; induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [ofModel, map_add, map_sum, map_mul, map_pow, toModel_xElem, toModel_sElem, h1,
    Model.x_sq]
  apply Model.ext
  · simp only [Model.add_c0, hsum_c0, Model.mul_c0, Model.x, mul_zero, zero_mul, add_zero,
      Finset.sum_const_zero]
  · funext j
    simp only [Model.add_c1, Pi.add_apply, hsum_c1, Model.mul_c1, Model.x,
      Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · funext j
    simp only [Model.add_c2, Pi.add_apply, hsum_c2, Model.mul_c2, Model.x,
      Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [Model.add_c3, hsum_c3, Model.mul_c3, Model.x,
      Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, mul_one]

/-- Every element of FermatAlg K n is in the range of ofModel. -/
lemma exists_ofModel (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (a : FermatAlg K n) :
    ∃ m : Model K n, ofModel K n hn m = a := by
  have hmem : ∀ b : FermatAlg K n, (∃ m, ofModel K n hn m = b) →
      ∀ i : Fin n, ∃ m', ofModel K n hn m' = b * xElem K n i := by
    rintro b ⟨m, rfl⟩ i
    refine ⟨⟨0, Pi.single i m.c0, Pi.single i (m.c1 i), m.c2 i⟩, ?_⟩
    simp only [ofModel, map_zero, zero_add, add_mul, Finset.sum_mul, mul_assoc]
    have h1 : ∑ j : Fin n, algebraMap K (FermatAlg K n) (m.c1 j) * (xElem K n j * xElem K n i) =
        algebraMap K (FermatAlg K n) (m.c1 i) * xElem K n i ^ 2 := by
      rw [Finset.sum_eq_single i]
      · rw [sq]
      · intro j _ hji; rw [xElem_mul_xElem_of_ne K n hji, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∑ j : Fin n, algebraMap K (FermatAlg K n) (m.c2 j) * (xElem K n j ^ 2 * xElem K n i) =
        algebraMap K (FermatAlg K n) (m.c2 i) * sElem K n hn := by
      rw [Finset.sum_eq_single i]
      · rw [← pow_succ, xElem_cube_eq_sElem K n hn i]
      · intro j _ hji
        have : xElem K n j ^ 2 * xElem K n i = xElem K n j * (xElem K n j * xElem K n i) := by ring
        rw [this, xElem_mul_xElem_of_ne K n hji, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h3 : sElem K n hn * xElem K n i = 0 := by
      rw [← xElem_cube_eq_sElem K n hn i, ← pow_succ, xElem_pow_four K n hn i]
    have h4 : ∑ j : Fin n, algebraMap K (FermatAlg K n)
          (Pi.single (M := fun _ : Fin n => K) i m.c0 j) * xElem K n j =
        algebraMap K (FermatAlg K n) m.c0 * xElem K n i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h5 : ∑ j : Fin n, algebraMap K (FermatAlg K n)
          (Pi.single (M := fun _ : Fin n => K) i (m.c1 i) j) * xElem K n j ^ 2 =
        algebraMap K (FermatAlg K n) (m.c1 i) * xElem K n i ^ 2 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2, h3, mul_zero, add_zero, h4, h5]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨⟨r, 0, 0, 0⟩, ?_⟩
    simp [ofModel]
    rfl
  | add p q hp hq =>
    obtain ⟨mp, hmp⟩ := hp
    obtain ⟨mq, hmq⟩ := hq
    refine ⟨mp + mq, ?_⟩
    rw [map_add, ← hmp, ← hmq]
    simp only [ofModel, Model.add_c0, Model.add_c1, Model.add_c2, Model.add_c3,
      Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    rw [map_mul]
    exact hmem _ hp i

lemma ofModel_toModel (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (a : FermatAlg K n) :
    ofModel K n hn (toModel K n a) = a := by
  obtain ⟨m, rfl⟩ := exists_ofModel K n hn a
  rw [toModel_ofModel]

lemma toModel_injective (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (toModel K n) :=
  Function.LeftInverse.injective (ofModel_toModel K n hn)

lemma mem_maxIdeal_iff (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (a : FermatAlg K n) :
    a ∈ maxIdeal K n ↔ (toModel K n a).c0 = 0 := by
  constructor
  · intro ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      change (toModel K n (xElem K n i)).c0 = 0
      simp [Model.x]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro b x _ hx; simp [hx]
  · intro h0
    rw [← ofModel_toModel K n hn a, ofModel, h0, map_zero, zero_add]
    have hx : ∀ i : Fin n, xElem K n i ∈ maxIdeal K n := fun i =>
      Ideal.subset_span ⟨i, rfl⟩
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)
    · exact Ideal.sum_mem _ fun i _ => by
        rw [sq]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hx i))
    · rw [sElem, pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hx ⟨0, by omega⟩))

/-- The square of the maximal ideal, characterized by c0 = 0 and c1 = 0. -/
def inM2 (K : Type u) [Field K] (n : ℕ) (a : FermatAlg K n) : Prop :=
  (toModel K n a).c0 = 0 ∧ (toModel K n a).c1 = 0

lemma inM2_zero (K : Type u) [Field K] (n : ℕ) : inM2 K n 0 := ⟨by simp, by simp⟩

lemma inM2_add (K : Type u) [Field K] (n : ℕ) {a b : FermatAlg K n}
    (ha : inM2 K n a) (hb : inM2 K n b) : inM2 K n (a + b) :=
  ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩

lemma inM2_neg (K : Type u) [Field K] (n : ℕ) {a : FermatAlg K n}
    (ha : inM2 K n a) : inM2 K n (-a) :=
  ⟨by simp [ha.1], by simp [ha.2]⟩

lemma inM2_mul_left (K : Type u) [Field K] (n : ℕ) (b : FermatAlg K n) {a : FermatAlg K n}
    (ha : inM2 K n a) : inM2 K n (b * a) := by
  refine ⟨by simp [ha.1], ?_⟩
  funext i; simp [ha.1, ha.2]

lemma inM2_sum (K : Type u) [Field K] (n : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → FermatAlg K n) (hf : ∀ i ∈ s, inM2 K n (f i)) :
    inM2 K n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inM2_zero K n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inM2_add K n (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma inM2_xElem_sq (K : Type u) [Field K] (n : ℕ) (i : Fin n) :
    inM2 K n (xElem K n i ^ 2) := by
  simp [inM2, Model.x_sq]

lemma inM2_mem_maxIdeal (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) {a : FermatAlg K n}
    (ha : inM2 K n a) : a ∈ maxIdeal K n :=
  (mem_maxIdeal_iff K n hn a).mpr ha.1

lemma mul_inM2_eq_smul_sElem (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n)
    {a b : FermatAlg K n} (ha : a ∈ maxIdeal K n) (hb : inM2 K n b) :
    a * b = algebraMap K (FermatAlg K n) (toModel K n (a * b)).c3 * sElem K n hn := by
  have ha0 : (toModel K n a).c0 = 0 := (mem_maxIdeal_iff K n hn a).mp ha
  apply toModel_injective K n hn
  have h1 := toModel_algebraMap K n
  apply Model.ext
  · simp [ha0, hb.1, h1]
  · funext i; simp [ha0, hb.1, hb.2, h1]
  · funext i; simp [ha0, hb.1, hb.2, h1]
  · simp only [map_mul, toModel_sElem, h1, Model.mul_c3, Pi.zero_apply, mul_zero,
      add_zero, Finset.sum_const_zero, mul_one]

lemma inM2_mul_inM2 (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n)
    {a b : FermatAlg K n} (ha : inM2 K n a) (hb : inM2 K n b) :
    a * b = 0 := by
  apply toModel_injective K n hn
  apply Model.ext
  · simp [ha.1, hb.1]
  · funext i; simp [ha.1, hb.1, ha.2, hb.2]
  · funext i; simp [ha.1, hb.1, ha.2, hb.2]
  · simp [ha.1, hb.1, ha.2, hb.2]

lemma mul_xElem_eq_zero_iff (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n)
    (i : Fin n) (a : FermatAlg K n) :
    a * xElem K n i = 0 ↔
      (toModel K n a).c0 = 0 ∧ (toModel K n a).c1 i = 0 ∧ (toModel K n a).c2 i = 0 := by
  have hsingle : ∑ x : Fin n, (toModel K n a).c2 x * Pi.single (M := fun _ : Fin n => K) i 1 x =
      (toModel K n a).c2 i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro h
    have hm := congrArg (toModel K n) h
    simp only [map_mul, toModel_xElem, map_zero, Model.ext_iff] at hm
    rcases hm with ⟨_, h1, h2, h3⟩
    have hc0 : (toModel K n a).c0 = 0 := by
      have := congrFun h1 i
      simpa [Model.x] using this
    have hc1 : (toModel K n a).c1 i = 0 := by
      have := congrFun h2 i
      simpa [Model.x, hc0] using this
    have hc2 : (toModel K n a).c2 i = 0 := by
      simpa [Model.x, hc0, hsingle] using h3
    exact ⟨hc0, hc1, hc2⟩
  · rintro ⟨hc0, hc1, hc2⟩
    apply toModel_injective K n hn
    apply Model.ext
    · simp [Model.x, hc0]
    · funext j; simp [Model.x, hc0]
    · funext j
      simp only [map_mul, toModel_xElem, map_zero, Model.mul_c2, Model.x, Model.zero_c2,
        Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
      by_cases hji : j = i
      · subst hji; simp [hc1]
      · simp [Pi.single_eq_of_ne hji]
    · simp [Model.x, hc0, hsingle, hc2]

lemma sum_mul_xElem_eq_zero_iff (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n)
    (T : Finset (Fin n)) (a : T → FermatAlg K n) :
    (∑ i : T, a i * xElem K n i.1 = 0) ↔
      (∀ i : T, (toModel K n (a i)).c0 = 0 ∧ (toModel K n (a i)).c1 i.1 = 0) ∧
        ∑ i : T, (toModel K n (a i)).c2 i.1 = 0 := by
  have hsum_c1 : ∀ (f : T → Model K n) (j : Fin n), (∑ i : T, f i).c1 j = ∑ i : T, (f i).c1 j := by
    intro f j; induction (Finset.univ : Finset T) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum_c2 : ∀ (f : T → Model K n) (j : Fin n), (∑ i : T, f i).c2 j = ∑ i : T, (f i).c2 j := by
    intro f j; induction (Finset.univ : Finset T) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum_c3 : ∀ (f : T → Model K n), (∑ i : T, f i).c3 = ∑ i : T, (f i).c3 := by
    intro f; induction (Finset.univ : Finset T) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsingle : ∀ (i : T),
      ∑ x : Fin n, (toModel K n (a i)).c2 x * Pi.single (M := fun _ : Fin n => K) i.1 1 x =
        (toModel K n (a i)).c2 i.1 := by
    intro i
    rw [Finset.sum_eq_single i.1]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro h
    have hm := congrArg (toModel K n) h
    simp only [map_sum, map_mul, toModel_xElem, map_zero, Model.ext_iff] at hm
    rcases hm with ⟨_, h1, h2, h3⟩
    have hc0 : ∀ i : T, (toModel K n (a i)).c0 = 0 := by
      intro i
      have := congrFun h1 i.1
      rw [hsum_c1] at this
      simp only [Model.mul_c1, Model.x, zero_mul, add_zero, Model.zero_c1, Pi.zero_apply] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun heq => hji (Subtype.ext heq.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hc1 : ∀ i : T, (toModel K n (a i)).c1 i.1 = 0 := by
      intro i
      have := congrFun h2 i.1
      rw [hsum_c2] at this
      simp only [Model.mul_c2, Model.x, zero_mul, add_zero, zero_add, Model.zero_c2,
        Pi.zero_apply, hc0] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun heq => hji (Subtype.ext heq.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hc2 : ∑ i : T, (toModel K n (a i)).c2 i.1 = 0 := by
      rw [hsum_c3] at h3
      simpa [Model.x, hc0, hsingle] using h3
    exact ⟨fun i => ⟨hc0 i, hc1 i⟩, hc2⟩
  · rintro ⟨h01, h2⟩
    apply toModel_injective K n hn
    apply Model.ext
    · have hsum_c0 : ∀ (f : T → Model K n), (∑ i : T, f i).c0 = ∑ i : T, (f i).c0 := by
        intro f; induction (Finset.univ : Finset T) using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => simp [Finset.sum_insert ha, ih]
      simp only [map_sum, map_mul, toModel_xElem, map_zero, hsum_c0, Model.mul_c0, Model.x,
        mul_zero, Finset.sum_const_zero, Model.zero_c0]
    · funext j
      rw [map_sum, hsum_c1]
      simp [Model.x, fun i => (h01 i).1]
    · funext j
      rw [map_sum, hsum_c2]
      simp only [map_mul, toModel_xElem, Model.mul_c2, Model.x, zero_mul, add_zero, zero_add,
        map_zero, Model.zero_c2, Pi.zero_apply, fun i => (h01 i).1]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hji : j = i.1
      · subst hji; simp [(h01 i).2]
      · simp [Pi.single_eq_of_ne hji]
    · rw [map_sum, hsum_c3]
      simpa [Model.x, fun i => (h01 i).1, hsingle] using h2

/-- The residue field A / m is K-linearly equivalent to K. -/
noncomputable def simpleEquivK (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) :
    (FermatAlg K n ⧸ maxIdeal K n) ≃ₗ[K] K := by
  let f : FermatAlg K n →ₗ[K] K :=
    { toFun := fun a => (toModel K n a).c0
      map_add' := fun a b => by simp
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Algebra.smul_def (r := r) (x := a), map_mul, Model.mul_c0, toModel_algebraMap_c0] }
  have hker : (maxIdeal K n).restrictScalars K ≤ LinearMap.ker f := by
    intro a ha; exact (mem_maxIdeal_iff K n hn a).mp ha
  let g : (FermatAlg K n ⧸ maxIdeal K n) →ₗ[K] K :=
    Submodule.liftQ ((maxIdeal K n).restrictScalars K) f hker
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have ha : (toModel K n a).c0 = 0 := hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_maxIdeal_iff K n hn a).mpr ha)
  · intro r
    refine ⟨Submodule.Quotient.mk (algebraMap K (FermatAlg K n) r), ?_⟩
    exact toModel_algebraMap_c0 K n r

end Model

section ExtTools

variable {K : Type u} [Field K] {n : ℕ}

/-- Given a short exact sequence 0 → K' → P → M → 0 in ModuleCat A with P projective
and every map P → S vanishing on K', we get Ext^0(M, S) ≃ (P ⟶ S) and
Ext^j(K', S) ≃ Ext^(j+1)(M, S) for all j. -/
noncomputable def extZeroEquivOfMinStep
    {K' P M : ModuleCat.{u} (FermatAlg K n)}
    (f : K' ⟶ P) (g : P ⟶ M)
    (hfg : f ≫ g = 0)
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hmin : ∀ φ : P ⟶ simpleMod K n, f ≫ φ = 0) :
    Abelian.Ext M (simpleMod K n) 0 ≃ₗ[K] (P ⟶ simpleMod K n) := by
  let S := simpleMod K n
  haveI : Epi g := hS.epi_g
  let e1 : Abelian.Ext M S 0 →ₗ[K] Abelian.Ext P S 0 :=
    (Abelian.Ext.mk₀ g).precompOfLinear K S (zero_add 0)
  have h1_bij : Function.Bijective e1 := by
    refine ⟨Abelian.Ext.precomp_mk₀_injective_of_epi S g, ?_⟩
    intro x
    have hx : (Abelian.Ext.mk₀ f).comp x (zero_add 0) = 0 := by
      obtain ⟨φ, rfl⟩ := (Abelian.Ext.linearEquiv₀ (R := K)).symm.surjective x
      change (Abelian.Ext.mk₀ f).comp (Abelian.Ext.mk₀ φ) (zero_add 0) = 0
      rw [Abelian.Ext.mk₀_comp_mk₀, hmin φ, Abelian.Ext.mk₀_zero]
    exact Abelian.Ext.contravariant_sequence_exact₂ hS S x hx
  let e2' : Abelian.Ext P S 0 ≃ₗ[K] (P ⟶ S) :=
    { toFun := Abelian.Ext.addEquiv₀
      invFun := Abelian.Ext.addEquiv₀.symm
      left_inv := Abelian.Ext.addEquiv₀.left_inv
      right_inv := Abelian.Ext.addEquiv₀.right_inv
      map_add' := Abelian.Ext.addEquiv₀.map_add
      map_smul' := fun r x => by
        apply Abelian.Ext.addEquiv₀.symm.injective
        simp only [AddEquiv.symm_apply_apply, RingHom.id_apply]
        change r • x = Abelian.Ext.mk₀ (r • Abelian.Ext.addEquiv₀ x)
        have hx : Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ x) = x :=
          Abelian.Ext.addEquiv₀.symm_apply_apply x
        conv_lhs => rw [Abelian.Ext.smul_eq_comp_mk₀, ← hx, Abelian.Ext.mk₀_comp_mk₀]
        congr 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro p
        simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id,
          LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
        exact IsScalarTower.algebraMap_smul (FermatAlg K n) r _ }
  exact (LinearEquiv.ofBijective e1 h1_bij).trans e2'

noncomputable def extSuccEquivOfMinStep
    {K' P M : ModuleCat.{u} (FermatAlg K n)} [Projective P]
    (f : K' ⟶ P) (g : P ⟶ M)
    (hfg : f ≫ g = 0)
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hmin : ∀ φ : P ⟶ simpleMod K n, f ≫ φ = 0)
    (j : ℕ) :
    Abelian.Ext K' (simpleMod K n) j ≃ₗ[K] Abelian.Ext M (simpleMod K n) (j + 1) := by
  let S := simpleMod K n
  let δ : Abelian.Ext K' S j →ₗ[K] Abelian.Ext M S (j + 1) :=
    hS.extClass.precompOfLinear K S (by omega : 1 + j = j + 1)
  refine LinearEquiv.ofBijective δ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS S x (by omega : 1 + j = j + 1) hx
    rw [← hy]
    cases j with
    | zero =>
      obtain ⟨φ, rfl⟩ := (Abelian.Ext.linearEquiv₀ (R := K)).symm.surjective y
      change (Abelian.Ext.mk₀ f).comp (Abelian.Ext.mk₀ φ) (zero_add 0) = 0
      rw [Abelian.Ext.mk₀_comp_mk₀, hmin φ, Abelian.Ext.mk₀_zero]
    | succ j' =>
      have hy0 : y = 0 := Abelian.Ext.eq_zero_of_projective y
      rw [hy0, Abelian.Ext.comp_zero]
  · intro z
    have hz : (Abelian.Ext.mk₀ g).comp z (zero_add (j + 1)) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    exact Abelian.Ext.contravariant_sequence_exact₃ hS S z hz (by omega : 1 + j = j + 1)

/-- Morphisms from a finite free A-module (ι → A) to S are K-linearly equivalent to (ι → K). -/
noncomputable def homFreeSimpleEquiv (hn : 3 ≤ n) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ModuleCat.of (FermatAlg K n) (ι → FermatAlg K n) ⟶ simpleMod K n) ≃ₗ[K] (ι → K) := by
  let A := FermatAlg K n
  let e1 : (ModuleCat.of A (ι → A) ⟶ simpleMod K n) ≃ₗ[K]
      ((ι → A) →ₗ[A] (A ⧸ maxIdeal K n)) :=
    { toFun := fun φ => φ.hom
      invFun := fun f => ModuleCat.ofHom f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e2 : ((ι → A) →ₗ[A] (A ⧸ maxIdeal K n)) ≃ₗ[K] (ι → (A ⧸ maxIdeal K n)) :=
    { toFun := fun f i => f (Pi.single i 1)
      invFun := fun v =>
        { toFun := fun q => ∑ i : ι, q i • v i
          map_add' := fun q₁ q₂ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a q => by
            simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro x _; exact mul_smul a (q x) (v x) }
      left_inv := fun f => by
        apply LinearMap.ext
        intro q
        have hq : q = ∑ i : ι, q i • Pi.single i (1 : A) := by
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hq]
        simp [map_sum, map_smul]
      right_inv := fun v => by
        funext i
        simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e3 : (ι → (A ⧸ maxIdeal K n)) ≃ₗ[K] (ι → K) :=
    { toFun := fun f i => simpleEquivK K n hn (f i)
      invFun := fun f i => (simpleEquivK K n hn).symm (f i)
      left_inv := fun f => by funext i; exact (simpleEquivK K n hn).symm_apply_apply _
      right_inv := fun f => by funext i; exact (simpleEquivK K n hn).apply_symm_apply _
      map_add' := fun f g => by funext i; exact (simpleEquivK K n hn).map_add _ _
      map_smul' := fun r f => by funext i; exact (simpleEquivK K n hn).map_smul _ _ }
  exact e1.trans (e2.trans e3)

end ExtTools

section GoodRes

variable (K : Type u) [Field K] (n : ℕ)

/-- An A-linear map (ι → A) →ₗ[A] N determined by its values on the standard basis. -/
noncomputable def piLinearMap {ι : Type} [Fintype ι] {N : Type u} [AddCommGroup N] [Module (FermatAlg K n) N]
    (v : ι → N) : (ι → FermatAlg K n) →ₗ[FermatAlg K n] N where
  toFun q := ∑ i : ι, q i • v i
  map_add' q₁ q₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a q := by simp [Finset.smul_sum, mul_smul]

@[simp] lemma piLinearMap_single {ι : Type} [Fintype ι] [DecidableEq ι]
    {N : Type u} [AddCommGroup N] [Module (FermatAlg K n) N]
    (v : ι → N) (i : ι) :
    piLinearMap K n v (Pi.single i 1) = v i := by
  simp [piLinearMap]

lemma piLinearMap_ext {ι : Type} [Fintype ι] [DecidableEq ι]
    {N : Type u} [AddCommGroup N] [Module (FermatAlg K n) N]
    {f g : (ι → FermatAlg K n) →ₗ[FermatAlg K n] N}
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  apply LinearMap.ext
  intro q
  have hq : q = ∑ i : ι, q i • Pi.single i (1 : FermatAlg K n) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hq]
  simp [map_sum, map_smul, h]

/-- A truncated minimal free resolution of M of length L with Property (star). -/
structure GoodResUpTo (hn : 3 ≤ n) (M : Type u) [AddCommGroup M] [Module (FermatAlg K n) M]
    (L : ℕ) where
  idx : Fin (L + 1) → Type
  instFintype : ∀ k : Fin (L + 1), Fintype (idx k)
  instDecEq : ∀ k : Fin (L + 1), DecidableEq (idx k)
  eps : (idx 0 → FermatAlg K n) →ₗ[FermatAlg K n] M
  eps_surj : Function.Surjective eps
  d : ∀ (l : ℕ) (hl : l < L),
    (idx ⟨l + 1, by omega⟩ → FermatAlg K n) →ₗ[FermatAlg K n]
      (idx ⟨l, by omega⟩ → FermatAlg K n)
  exact_zero : ∀ (h0 : 0 < L), LinearMap.range (d 0 h0) = LinearMap.ker eps
  exact_succ : ∀ (l : ℕ) (hl : l + 1 < L),
    LinearMap.range (d (l + 1) hl) = LinearMap.ker (d l (by omega))
  minimal : ∀ (l : ℕ) (hl : l < L) (x : idx ⟨l + 1, by omega⟩ → FermatAlg K n)
    (i : idx ⟨l, by omega⟩), d l hl x i ∈ maxIdeal K n
  star : ∀ (l : ℕ) (hl : l < L) (p : idx ⟨l, by omega⟩ → FermatAlg K n),
    ∃ y : idx ⟨l + 1, by omega⟩ → FermatAlg K n,
      (∀ j, inM2 K n (y j)) ∧ d l hl y = sElem K n hn • p

/-- Compute Ext^j(M, S) from a GoodResUpTo M (j + 1). -/
noncomputable def extEquivOfGoodRes {hn : 3 ≤ n} {M : Type u} [AddCommGroup M]
    [Module (FermatAlg K n) M] {L : ℕ} (R : GoodResUpTo K n hn M L) :
    ∀ (l j : ℕ) (hlj : l + j < L),
      letI := R.instFintype ⟨l + j, by omega⟩
      letI := R.instDecEq ⟨l + j, by omega⟩
      Abelian.Ext
        (if h : l = 0 then ModuleCat.of (FermatAlg K n) M
         else ModuleCat.of (FermatAlg K n) (LinearMap.range (R.d (l - 1) (by omega))))
        (simpleMod K n) j ≃ₗ[K]
        (R.idx ⟨l + j, by omega⟩ → K) := by
  intro l j
  induction j generalizing l with
  | zero =>
    intro hl
    have hlt : l < L + 1 := by omega
    letI := R.instFintype ⟨l, hlt⟩
    letI := R.instDecEq ⟨l, hlt⟩
    let A := FermatAlg K n
    let P := ModuleCat.of A (R.idx ⟨l, hlt⟩ → A)
    let K' := ModuleCat.of A (LinearMap.range (R.d l hl))
    let f : K' ⟶ P := ModuleCat.ofHom (LinearMap.range (R.d l hl)).subtype
    have hf_inj : Function.Injective f := Subtype.val_injective
    have hmin : ∀ φ : P ⟶ simpleMod K n, f ≫ φ = 0 := by
      intro φ
      ext ⟨_, ⟨x, rfl⟩⟩
      change φ.hom (R.d l hl x) = 0
      have hx : R.d l hl x = ∑ i : R.idx ⟨l, hlt⟩, (R.d l hl x i) • Pi.single i (1 : A) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul]
      have hm : R.d l hl x i ∈ maxIdeal K n := R.minimal l hl x i
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (maxIdeal K n) (φ.hom (Pi.single i 1))
      rw [← hb]
      change Submodule.Quotient.mk (R.d l hl x i * b) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right b _ hm
    by_cases hl0 : l = 0
    · subst hl0
      rw [dif_pos rfl]
      let g : P ⟶ ModuleCat.of A M := ModuleCat.ofHom R.eps
      have hker : LinearMap.range f.hom = LinearMap.ker g.hom := by
        change LinearMap.range (LinearMap.range (R.d 0 hl)).subtype = LinearMap.ker R.eps
        rw [Submodule.range_subtype]
        exact R.exact_zero hl
      have hfg : f ≫ g = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨_, ⟨x, rfl⟩⟩
        have : R.d 0 hl x ∈ LinearMap.ker R.eps := by
          rw [← R.exact_zero hl]; exact ⟨x, rfl⟩
        exact this
      have hS : (ShortComplex.mk f g hfg).ShortExact :=
        { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hker
          mono_f := (ModuleCat.mono_iff_injective f).mpr hf_inj
          epi_g := (ModuleCat.epi_iff_surjective g).mpr R.eps_surj }
      exact (extZeroEquivOfMinStep f g hfg hS hmin).trans (homFreeSimpleEquiv hn _)
    · rw [dif_neg hl0]
      cases l with
      | zero => exact absurd rfl hl0
      | succ m =>
      let g_lin : (R.idx ⟨m + 1, hlt⟩ → A) →ₗ[A] LinearMap.range (R.d m (by omega)) :=
        (R.d m (by omega)).rangeRestrict
      let g : P ⟶ ModuleCat.of A (LinearMap.range (R.d m (by omega))) :=
        ModuleCat.ofHom g_lin
      have hg_surj : Function.Surjective g := fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩
      have hker : LinearMap.range f.hom = LinearMap.ker g.hom := by
        change LinearMap.range (LinearMap.range (R.d (m + 1) hl)).subtype = LinearMap.ker g_lin
        rw [Submodule.range_subtype]
        have h1 : LinearMap.ker g_lin = LinearMap.ker (R.d m (by omega)) := by
          ext x
          simp only [LinearMap.mem_ker, g_lin, Subtype.ext_iff, ZeroMemClass.coe_zero]
          exact Iff.rfl
        rw [h1]
        exact R.exact_succ m hl
      have hfg : f ≫ g = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hx : f.hom x ∈ LinearMap.ker g.hom := by rw [← hker]; exact ⟨x, rfl⟩
        exact hx
      have hS : (ShortComplex.mk f g hfg).ShortExact :=
        { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hker
          mono_f := (ModuleCat.mono_iff_injective f).mpr hf_inj
          epi_g := (ModuleCat.epi_iff_surjective g).mpr hg_surj }
      exact (extZeroEquivOfMinStep f g hfg hS hmin).trans (homFreeSimpleEquiv hn _)
  | succ j ih =>
    intro hlj
    have hlt : l < L + 1 := by omega
    have hlL : l < L := by omega
    letI := R.instFintype ⟨l, hlt⟩
    letI := R.instDecEq ⟨l, hlt⟩
    let A := FermatAlg K n
    let P := ModuleCat.of A (R.idx ⟨l, hlt⟩ → A)
    let K' := ModuleCat.of A (LinearMap.range (R.d l hlL))
    let f : K' ⟶ P := ModuleCat.ofHom (LinearMap.range (R.d l hlL)).subtype
    have hf_inj : Function.Injective f := Subtype.val_injective
    have hmin : ∀ φ : P ⟶ simpleMod K n, f ≫ φ = 0 := by
      intro φ
      ext ⟨_, ⟨x, rfl⟩⟩
      change φ.hom (R.d l hlL x) = 0
      have hx : R.d l hlL x =
          ∑ i : R.idx ⟨l, hlt⟩, (R.d l hlL x i) • Pi.single i (1 : A) := by
        funext j'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul]
      have hm : R.d l (by omega) x i ∈ maxIdeal K n := R.minimal l (by omega) x i
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (maxIdeal K n) (φ.hom (Pi.single i 1))
      rw [← hb]
      change Submodule.Quotient.mk (R.d l (by omega) x i * b) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right b _ hm
    have hstep := ih (l + 1) (by omega)
    have hne : l + 1 ≠ 0 := Nat.succ_ne_zero l
    rw [dif_neg hne] at hstep
    have hidx_eq : (⟨l + 1 + j, by omega⟩ : Fin (L + 1)) = ⟨l + (j + 1), by omega⟩ :=
      Fin.ext (by show l + 1 + j = l + (j + 1); omega)
    have hstep' : Abelian.Ext K' (simpleMod K n) j ≃ₗ[K] (R.idx ⟨l + (j + 1), by omega⟩ → K) := by
      rw [← hidx_eq]; exact hstep
    by_cases hl0 : l = 0
    · subst hl0
      rw [dif_pos rfl]
      let g : P ⟶ ModuleCat.of A M := ModuleCat.ofHom R.eps
      have hker : LinearMap.range f.hom = LinearMap.ker g.hom := by
        change LinearMap.range (LinearMap.range (R.d 0 hlL)).subtype = LinearMap.ker R.eps
        rw [Submodule.range_subtype]
        exact R.exact_zero hlL
      have hfg : f ≫ g = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨_, ⟨x, rfl⟩⟩
        have : R.d 0 hlL x ∈ LinearMap.ker R.eps := by
          rw [← R.exact_zero hlL]; exact ⟨x, rfl⟩
        exact this
      have hS : (ShortComplex.mk f g hfg).ShortExact :=
        { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hker
          mono_f := (ModuleCat.mono_iff_injective f).mpr hf_inj
          epi_g := (ModuleCat.epi_iff_surjective g).mpr R.eps_surj }
      exact (extSuccEquivOfMinStep f g hfg hS hmin j).symm.trans hstep'
    · rw [dif_neg hl0]
      cases l with
      | zero => exact absurd rfl hl0
      | succ m =>
      let g_lin : (R.idx ⟨m + 1, hlt⟩ → A) →ₗ[A] LinearMap.range (R.d m (by omega)) :=
        (R.d m (by omega)).rangeRestrict
      let g : P ⟶ ModuleCat.of A (LinearMap.range (R.d m (by omega))) :=
        ModuleCat.ofHom g_lin
      have hg_surj : Function.Surjective g := fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩
      have hker : LinearMap.range f.hom = LinearMap.ker g.hom := by
        change LinearMap.range (LinearMap.range (R.d (m + 1) hlL)).subtype = LinearMap.ker g_lin
        rw [Submodule.range_subtype]
        have h1 : LinearMap.ker g_lin = LinearMap.ker (R.d m (by omega)) := by
          ext x
          simp only [LinearMap.mem_ker, g_lin, Subtype.ext_iff, ZeroMemClass.coe_zero]
          exact Iff.rfl
        rw [h1]
        exact R.exact_succ m hlL
      have hfg : f ≫ g = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hx : f.hom x ∈ LinearMap.ker g.hom := by rw [← hker]; exact ⟨x, rfl⟩
        exact hx
      have hS : (ShortComplex.mk f g hfg).ShortExact :=
        { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hker
          mono_f := (ModuleCat.mono_iff_injective f).mpr hf_inj
          epi_g := (ModuleCat.epi_iff_surjective g).mpr hg_surj }
      exact (extSuccEquivOfMinStep f g hfg hS hmin j).symm.trans hstep'

/-- Indexed direct sum of GoodResUpTo over a finite type ι. -/
noncomputable abbrev GoodResUpTo.pi {hn : 3 ≤ n} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module (FermatAlg K n) (M i)]
    {L : ℕ} (R : ∀ i, GoodResUpTo K n hn (M i) L) :
    GoodResUpTo K n hn (∀ i, M i) L where
  idx k := Σ i : ι, (R i).idx k
  instFintype k := by
    letI : ∀ i : ι, Fintype ((R i).idx k) := fun i => (R i).instFintype k
    exact inferInstance
  instDecEq k := by
    letI : ∀ i : ι, DecidableEq ((R i).idx k) := fun i => (R i).instDecEq k
    exact inferInstance
  eps :=
    { toFun := fun q i => (R i).eps (fun j => q ⟨i, j⟩)
      map_add' := fun q₁ q₂ => by funext i; exact (R i).eps.map_add _ _
      map_smul' := fun a q => by funext i; exact (R i).eps.map_smul _ _ }
  eps_surj := by
    intro m
    choose q hq using fun i => (R i).eps_surj (m i)
    exact ⟨fun x => q x.1 x.2, funext hq⟩
  d l hl :=
    { toFun := fun q x => (R x.1).d l hl (fun j' => q ⟨x.1, j'⟩) x.2
      map_add' := fun q₁ q₂ => by
        funext x; exact congrFun (((R x.1).d l hl).map_add _ _) x.2
      map_smul' := fun a q => by
        funext x; exact congrFun (((R x.1).d l hl).map_smul _ _) x.2 }
  exact_zero h0 := by
    ext q
    simp only [LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨x, rfl⟩
      funext i
      have : (R i).d 0 h0 (fun j' => x ⟨i, j'⟩) ∈ LinearMap.ker (R i).eps := by
        rw [← (R i).exact_zero h0]; exact ⟨_, rfl⟩
      exact this
    · intro hq
      have hi : ∀ i, ∃ x, (R i).d 0 h0 x = fun j => q ⟨i, j⟩ := by
        intro i
        have : (fun j => q ⟨i, j⟩) ∈ LinearMap.range ((R i).d 0 h0) := by
          rw [(R i).exact_zero h0]; exact congrFun hq i
        exact this
      choose x hx using hi
      refine ⟨fun p => x p.1 p.2, ?_⟩
      funext p; exact congrFun (hx p.1) p.2
  exact_succ l hl := by
    ext q
    simp only [LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨x, rfl⟩
      funext p
      have : (R p.1).d (l + 1) hl (fun j' => x ⟨p.1, j'⟩) ∈ LinearMap.ker ((R p.1).d l (by omega)) := by
        rw [← (R p.1).exact_succ l hl]; exact ⟨_, rfl⟩
      exact congrFun this p.2
    · intro hq
      have hi : ∀ i, ∃ x, (R i).d (l + 1) hl x = fun j => q ⟨i, j⟩ := by
        intro i
        have : (fun j => q ⟨i, j⟩) ∈ LinearMap.range ((R i).d (l + 1) hl) := by
          rw [(R i).exact_succ l hl]
          funext j; exact congrFun hq ⟨i, j⟩
        exact this
      choose x hx using hi
      refine ⟨fun p => x p.1 p.2, ?_⟩
      funext p; exact congrFun (hx p.1) p.2
  minimal l hl x p := (R p.1).minimal l hl (fun j' => x ⟨p.1, j'⟩) p.2
  star l hl p := by
    choose y hy1 hy2 using fun i => (R i).star l hl (fun j => p ⟨i, j⟩)
    refine ⟨fun x => y x.1 x.2, fun x => hy1 x.1 x.2, ?_⟩
    funext x
    exact congrFun (hy2 x.1) x.2

/-- One inductive step of the Horseshoe Lemma lift: given prev at l, build h at l+1. -/
noncomputable def horseshoeStep {hn : 3 ≤ n} {X Z : Type u}
    [AddCommGroup X] [Module (FermatAlg K n) X]
    [AddCommGroup Z] [Module (FermatAlg K n) Z]
    {L : ℕ} (P : GoodResUpTo K n hn X L) (Q : GoodResUpTo K n hn Z L)
    (l : ℕ) (hl : l + 1 < L)
    (prev : (Q.idx ⟨l + 1, Nat.lt_succ_of_lt hl⟩ → FermatAlg K n) →ₗ[FermatAlg K n]
      (P.idx ⟨l, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hl)⟩ → FermatAlg K n))
    (hprev_m2 : ∀ q i, inM2 K n (prev q i)) :
    { hmap : (Q.idx ⟨l + 2, Nat.succ_lt_succ hl⟩ → FermatAlg K n) →ₗ[FermatAlg K n]
        (P.idx ⟨l + 1, Nat.lt_succ_of_lt hl⟩ → FermatAlg K n) //
      (∀ q i, inM2 K n (hmap q i)) ∧
        ∀ q, P.d l (Nat.lt_of_succ_lt hl) (hmap q) + prev (Q.d (l + 1) hl q) = 0 } := by
  have hl2 : l + 2 < L + 1 := by omega
  have hl1 : l + 1 < L + 1 := by omega
  have hl0 : l < L + 1 := by omega
  letI := Q.instFintype ⟨l + 2, hl2⟩
  letI := Q.instDecEq ⟨l + 2, hl2⟩
  letI := Q.instFintype ⟨l + 1, hl1⟩
  letI := Q.instDecEq ⟨l + 1, hl1⟩
  letI := P.instFintype ⟨l, hl0⟩
  letI := P.instDecEq ⟨l, hl0⟩
  letI := P.instFintype ⟨l + 1, hl1⟩
  letI := P.instDecEq ⟨l + 1, hl1⟩
  have hex : ∀ j : Q.idx ⟨l + 2, hl2⟩,
      ∃ y : P.idx ⟨l + 1, hl1⟩ → FermatAlg K n,
        (∀ i, inM2 K n (y i)) ∧
          P.d l (Nat.lt_of_succ_lt hl) y = -prev (Q.d (l + 1) hl (Pi.single j 1)) := by
    intro j
    let v := Q.d (l + 1) hl (Pi.single j 1)
    have hv_eq : v = ∑ k : Q.idx ⟨l + 1, hl1⟩, v k • Pi.single k (1 : FermatAlg K n) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    have hprev_v : ∀ i, ∃ c : K,
        -(prev v i) = algebraMap K (FermatAlg K n) c * sElem K n hn := by
      intro i
      have h1 : prev v i = ∑ k : Q.idx ⟨l + 1, hl1⟩, v k * prev (Pi.single k 1) i := by
        conv_lhs => rw [hv_eq]
        simp [map_sum, map_smul, Finset.sum_apply]
      have h2 : ∀ k, v k * prev (Pi.single k 1) i =
          algebraMap K (FermatAlg K n) (toModel K n (v k * prev (Pi.single k 1) i)).c3 *
            sElem K n hn := fun k =>
        mul_inM2_eq_smul_sElem K n hn (Q.minimal (l + 1) hl (Pi.single j 1) k)
          (hprev_m2 (Pi.single k 1) i)
      refine ⟨-(∑ k : Q.idx ⟨l + 1, hl1⟩,
        (toModel K n (v k * prev (Pi.single k 1) i)).c3), ?_⟩
      rw [h1, map_neg, map_sum]
      rw [neg_mul (∑ k : Q.idx ⟨l + 1, hl1⟩,
        algebraMap K (FermatAlg K n) (toModel K n (v k * prev (Pi.single k 1) i)).c3) (sElem K n hn)]
      rw [Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl; intro k _; exact h2 k
    choose c hc using hprev_v
    obtain ⟨y, hy_m2, hy_eq⟩ := P.star l (by omega) (fun i => algebraMap K (FermatAlg K n) (c i))
    refine ⟨y, hy_m2, ?_⟩
    rw [hy_eq]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    rw [hc i, mul_comm]
  choose liftVal hlift_m2 hlift_eq using hex
  refine ⟨piLinearMap K n liftVal, ?_, ?_⟩
  · intro q i
    have h2lt : l + 2 < L + 1 := by omega
    change inM2 K n ((∑ j : Q.idx ⟨l + 2, h2lt⟩, q j • liftVal j) i)
    rw [Finset.sum_apply]
    exact inM2_sum K n _ _ fun j _ => inM2_mul_left K n (q j) (hlift_m2 j i)
  · have hlin : (P.d l (by omega)).comp (piLinearMap K n liftVal) +
        prev.comp (Q.d (l + 1) hl) = 0 := by
      apply piLinearMap_ext K n
      intro j
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        piLinearMap_single, hlift_eq j, neg_add_cancel]
    intro q
    exact LinearMap.congr_fun hlin q

/-- Recursive builder for the Horseshoe Lemma lift maps h_l. -/
noncomputable def horseshoeBuildH {hn : 3 ≤ n} {X Y Z : Type u}
    [AddCommGroup X] [Module (FermatAlg K n) X]
    [AddCommGroup Y] [Module (FermatAlg K n) Y]
    [AddCommGroup Z] [Module (FermatAlg K n) Z]
    {L : ℕ} (P : GoodResUpTo K n hn X L) (Q : GoodResUpTo K n hn Z L)
    (f : X →ₗ[FermatAlg K n] Y) (σ : (Q.idx 0 → FermatAlg K n) →ₗ[FermatAlg K n] Y)
    (h0_fn : ∀ (h0 : 0 < L),
      { h0map : (Q.idx ⟨1, by omega⟩ → FermatAlg K n) →ₗ[FermatAlg K n] (P.idx 0 → FermatAlg K n) //
        (∀ q i, inM2 K n (h0map q i)) ∧ ∀ q, f (P.eps (h0map q)) + σ (Q.d 0 h0 q) = 0 }) :
    ∀ (l : ℕ) (hl : l < L),
      { hmap : (Q.idx ⟨l + 1, by omega⟩ → FermatAlg K n) →ₗ[FermatAlg K n]
          (P.idx ⟨l, by omega⟩ → FermatAlg K n) //
        ∀ q i, inM2 K n (hmap q i) }
  | 0, h0 => ⟨(h0_fn h0).1, (h0_fn h0).2.1⟩
  | l + 1, hl =>
    let prev := horseshoeBuildH P Q f σ h0_fn l (by omega)
    let step := horseshoeStep K n P Q l hl prev.1 prev.2
    ⟨step.1, step.2.1⟩

/-- Horseshoe Lemma for GoodResUpTo: given 0 → X → Y → Z → 0 and a base lifting (σ, h0),
constructs GoodResUpTo Y L with idx k = P.idx k ⊕ Q.idx k. -/
noncomputable def GoodResUpTo.horseshoe {hn : 3 ≤ n} {X Y Z : Type u}
    [AddCommGroup X] [Module (FermatAlg K n) X]
    [AddCommGroup Y] [Module (FermatAlg K n) Y]
    [AddCommGroup Z] [Module (FermatAlg K n) Z]
    {L : ℕ} (P : GoodResUpTo K n hn X L) (Q : GoodResUpTo K n hn Z L)
    (f : X →ₗ[FermatAlg K n] Y) (g : Y →ₗ[FermatAlg K n] Z)
    (hf_inj : Function.Injective f) (hker : LinearMap.range f = LinearMap.ker g)
    (σ : (Q.idx 0 → FermatAlg K n) →ₗ[FermatAlg K n] Y)
    (hσ : ∀ q, g (σ q) = Q.eps q)
    (h0_fn : ∀ (h0 : 0 < L),
      { h0map : (Q.idx ⟨1, by omega⟩ → FermatAlg K n) →ₗ[FermatAlg K n] (P.idx 0 → FermatAlg K n) //
        (∀ q i, inM2 K n (h0map q i)) ∧ ∀ q, f (P.eps (h0map q)) + σ (Q.d 0 h0 q) = 0 }) :
    GoodResUpTo K n hn Y L := by
  let buildH := horseshoeBuildH K n P Q f σ h0_fn
  have hcomm_zero : ∀ (h0 : 0 < L) (q : Q.idx ⟨1, by omega⟩ → FermatAlg K n),
      f (P.eps ((buildH 0 h0).1 q)) + σ (Q.d 0 h0 q) = 0 :=
    fun h0 q => (h0_fn h0).2.2 q
  have hcomm_succ : ∀ (l : ℕ) (hl : l + 1 < L) (q : Q.idx ⟨l + 2, by omega⟩ → FermatAlg K n),
      P.d l (by omega) ((buildH (l + 1) hl).1 q) + (buildH l (by omega)).1 (Q.d (l + 1) hl q) = 0 :=
    fun l hl q => (horseshoeStep K n P Q l hl (buildH l (by omega)).1 (buildH l (by omega)).2).2.2 q
  exact
    { idx := fun k => P.idx k ⊕ Q.idx k
      instFintype := fun k => by
        letI := P.instFintype k; letI := Q.instFintype k; exact inferInstance
      instDecEq := fun k => by
        letI := P.instDecEq k; letI := Q.instDecEq k; exact inferInstance
      eps :=
        { toFun := fun pq => f (P.eps (fun i => pq (Sum.inl i))) + σ (fun j => pq (Sum.inr j))
          map_add' := fun x y => by
            simp only [Pi.add_apply]
            have h1 : (fun i => x (Sum.inl i) + y (Sum.inl i)) =
                (fun i => x (Sum.inl i)) + (fun i => y (Sum.inl i)) := rfl
            have h2 : (fun j => x (Sum.inr j) + y (Sum.inr j)) =
                (fun j => x (Sum.inr j)) + (fun j => y (Sum.inr j)) := rfl
            rw [h1, h2, map_add, map_add, map_add]; abel
          map_smul' := fun a x => by
            simp only [Pi.smul_apply, RingHom.id_apply]
            have h1 : (fun i => a • x (Sum.inl i)) = a • (fun i => x (Sum.inl i)) := rfl
            have h2 : (fun j => a • x (Sum.inr j)) = a • (fun j => x (Sum.inr j)) := rfl
            rw [h1, h2, map_smul, map_smul, map_smul, smul_add] }
      eps_surj := by
        intro y
        obtain ⟨q, hq⟩ := Q.eps_surj (g y)
        have hgy : y - σ q ∈ LinearMap.ker g := by
          simp [LinearMap.mem_ker, hσ, hq]
        rw [← hker] at hgy
        obtain ⟨x, hx⟩ := hgy
        obtain ⟨p, hp⟩ := P.eps_surj x
        refine ⟨Sum.elim p q, ?_⟩
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, hp, hx]
        abel
      d := fun l hl =>
        { toFun := fun pq =>
            Sum.elim
              (P.d l hl (fun i => pq (Sum.inl i)) + (buildH l hl).1 (fun j => pq (Sum.inr j)))
              (Q.d l hl (fun j => pq (Sum.inr j)))
          map_add' := fun x y => by
            funext k; cases k with
            | inl i =>
              change (P.d l hl ((fun i => x (Sum.inl i)) + (fun i => y (Sum.inl i))) +
                (buildH l hl).1 ((fun j => x (Sum.inr j)) + (fun j => y (Sum.inr j)))) i = _
              simp [map_add]; abel
            | inr j =>
              change Q.d l hl ((fun j => x (Sum.inr j)) + (fun j => y (Sum.inr j))) j = _
              simp [map_add]
          map_smul' := fun a x => by
            funext k; cases k with
            | inl i =>
              change (P.d l hl (a • (fun i => x (Sum.inl i))) +
                (buildH l hl).1 (a • (fun j => x (Sum.inr j)))) i = _
              simp [map_smul]; ring
            | inr j =>
              change Q.d l hl (a • (fun j => x (Sum.inr j))) j = _
              simp [map_smul] }
      exact_zero := fun h0 => by
        ext pq
        simp only [LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · rintro ⟨x, rfl⟩
          let a0 : P.idx 0 → FermatAlg K n := P.d 0 h0 (fun i => x (Sum.inl i))
          let b0 : P.idx 0 → FermatAlg K n := (buildH 0 h0).1 (fun j => x (Sum.inr j))
          change f (P.eps (a0 + b0)) + σ (Q.d 0 h0 (fun j => x (Sum.inr j))) = 0
          have hp0 : P.eps a0 = 0 := by
            have : P.d 0 h0 (fun i => x (Sum.inl i)) ∈ LinearMap.ker P.eps := by
              rw [← P.exact_zero h0]; exact ⟨_, rfl⟩
            exact this
          have h1 : P.eps (a0 + b0) = P.eps b0 := by
            rw [map_add, hp0, zero_add]
          rw [h1]
          exact hcomm_zero h0 (fun j => x (Sum.inr j))
        · intro hpq
          change f (P.eps (fun i => pq (Sum.inl i))) + σ (fun j => pq (Sum.inr j)) = 0 at hpq
          have hq0 : Q.eps (fun j => pq (Sum.inr j)) = 0 := by
            have h1 : g (f (P.eps (fun i => pq (Sum.inl i)))) +
                Q.eps (fun j => pq (Sum.inr j)) = 0 := by
              have h0' := congrArg g hpq
              rw [map_add, map_zero, hσ] at h0'
              exact h0'
            have hgf : g (f (P.eps (fun i => pq (Sum.inl i)))) = 0 := by
              have : f (P.eps (fun i => pq (Sum.inl i))) ∈ LinearMap.ker g := by
                rw [← hker]; exact ⟨_, rfl⟩
              exact this
            rw [hgf, zero_add] at h1
            exact h1
          have hq_mem : (fun j => pq (Sum.inr j)) ∈ LinearMap.range (Q.d 0 h0) := by
            rw [Q.exact_zero h0]; exact hq0
          obtain ⟨q1, hq1⟩ := hq_mem
          let p0 : P.idx 0 → FermatAlg K n := fun i => pq (Sum.inl i)
          let b0 : P.idx 0 → FermatAlg K n := (buildH 0 h0).1 q1
          have hp_ker : p0 - b0 ∈ LinearMap.ker P.eps := by
            apply hf_inj
            rw [map_zero, map_sub, map_sub]
            have hc : f (P.eps b0) + σ (fun j => pq (Sum.inr j)) = 0 := by
              have hc0 := hcomm_zero h0 q1
              rw [hq1] at hc0
              exact hc0
            have h1 : f (P.eps p0) + σ (fun j => pq (Sum.inr j)) =
                f (P.eps b0) + σ (fun j => pq (Sum.inr j)) := hpq.trans hc.symm
            exact sub_eq_zero.mpr (add_right_cancel h1)
          rw [← P.exact_zero h0] at hp_ker
          obtain ⟨p1, hp1⟩ := hp_ker
          refine ⟨Sum.elim p1 q1, ?_⟩
          funext k; cases k with
          | inl i =>
            simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
            have := congrFun hp1 i
            change P.d 0 h0 p1 i = pq (Sum.inl i) - (buildH 0 h0).1 q1 i at this
            linear_combination this
          | inr j =>
            simp only [Sum.elim_inl, Sum.elim_inr]
            exact congrFun hq1 j
      exact_succ := fun l hl => by
        ext pq
        simp only [LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · rintro ⟨x, rfl⟩
          funext k; cases k with
          | inl i =>
            simp only [Pi.zero_apply]
            have hp0 : P.d l (by omega) (P.d (l + 1) hl (fun i => x (Sum.inl i))) = 0 := by
              have : P.d (l + 1) hl (fun i => x (Sum.inl i)) ∈ LinearMap.ker (P.d l (by omega)) := by
                rw [← P.exact_succ l hl]; exact ⟨_, rfl⟩
              exact this
            have hc := congrFun (hcomm_succ l hl (fun j => x (Sum.inr j))) i
            simp only [Pi.add_apply, Pi.zero_apply] at hc
            change (P.d l (by omega) (P.d (l + 1) hl (fun i => x (Sum.inl i)) +
              (buildH (l + 1) hl).1 (fun j => x (Sum.inr j)))) i +
              (buildH l (by omega)).1 (Q.d (l + 1) hl (fun j => x (Sum.inr j))) i = 0
            rw [map_add, Pi.add_apply, congrFun hp0 i, Pi.zero_apply, zero_add]; exact hc
          | inr j =>
            simp only [Pi.zero_apply]
            have : Q.d (l + 1) hl (fun j => x (Sum.inr j)) ∈ LinearMap.ker (Q.d l (by omega)) := by
              rw [← Q.exact_succ l hl]; exact ⟨_, rfl⟩
            exact congrFun this j
        · intro hpq
          have hq0 : Q.d l (by omega) (fun j => pq (Sum.inr j)) = 0 := by
            funext j; exact congrFun hpq (Sum.inr j)
          have hq_mem : (fun j => pq (Sum.inr j)) ∈ LinearMap.range (Q.d (l + 1) hl) := by
            rw [Q.exact_succ l hl]; exact hq0
          obtain ⟨q1, hq1⟩ := hq_mem
          have hp_ker : (fun i => pq (Sum.inl i)) - (buildH (l + 1) hl).1 q1 ∈
              LinearMap.ker (P.d l (by omega)) := by
            rw [LinearMap.mem_ker, map_sub]
            have hc := hcomm_succ l hl q1
            rw [hq1] at hc
            funext i
            have hpqi : P.d l (by omega) (fun i => pq (Sum.inl i)) i +
                (buildH l (by omega)).1 (fun j => pq (Sum.inr j)) i = 0 :=
              congrFun hpq (Sum.inl i)
            have hci := congrFun hc i
            simp only [Pi.add_apply, Pi.zero_apply] at hci
            simp only [Pi.sub_apply, Pi.zero_apply]
            linear_combination hpqi - hci
          rw [← P.exact_succ l hl] at hp_ker
          obtain ⟨p1, hp1⟩ := hp_ker
          refine ⟨Sum.elim p1 q1, ?_⟩
          funext k; cases k with
          | inl i =>
            simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
            have := congrFun hp1 i
            simp only [Pi.sub_apply] at this
            linear_combination this
          | inr j =>
            simp only [Sum.elim_inl, Sum.elim_inr]
            exact congrFun hq1 j
      minimal := fun l hl x k => by
        cases k with
        | inl i =>
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.add_apply]
          exact Ideal.add_mem _ (P.minimal l hl _ i)
            (inM2_mem_maxIdeal K n hn ((buildH l hl).2 _ i))
        | inr j =>
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
          exact Q.minimal l hl _ j
      star := fun l hl pq => by
        obtain ⟨p', hp'_m2, hp'_eq⟩ := P.star l hl (fun i => pq (Sum.inl i))
        obtain ⟨q', hq'_m2, hq'_eq⟩ := Q.star l hl (fun j => pq (Sum.inr j))
        have hlt : l + 1 < L + 1 := by omega
        let _ := Q.instFintype ⟨l + 1, hlt⟩
        let _ := Q.instDecEq ⟨l + 1, hlt⟩
        have hq'_vanish : (buildH l hl).1 q' = 0 := by
          have hq'decomp : q' = ∑ j : Q.idx ⟨l + 1, hlt⟩, q' j • Pi.single j (1 : FermatAlg K n) := by
            funext r; simp [Finset.sum_apply, Pi.single_apply]
          rw [hq'decomp, map_sum]
          funext i
          rw [Finset.sum_apply]
          apply Finset.sum_eq_zero
          intro j _
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          exact inM2_mul_inM2 K n hn (hq'_m2 j) ((buildH l hl).2 (Pi.single j 1) i)
        refine ⟨Sum.elim p' q', fun k => by cases k <;> simp [hp'_m2, hq'_m2], ?_⟩
        funext k; cases k with
        | inl i =>
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
            hq'_vanish, add_zero, hp'_eq, Pi.smul_apply]
        | inr j =>
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
            hq'_eq, Pi.smul_apply] }

/-- Prepend a single minimal free step ε0 : (ι0 → A) →ₗ[A] M with kernel resolved by R. -/
noncomputable def GoodResUpTo.prepend {hn : 3 ≤ n} {M : Type u} [AddCommGroup M]
    [Module (FermatAlg K n) M] {L : ℕ}
    (ι0 : Type) [Fintype ι0] [DecidableEq ι0]
    (ε0 : (ι0 → FermatAlg K n) →ₗ[FermatAlg K n] M) (hε0_surj : Function.Surjective ε0)
    (R : GoodResUpTo K n hn (LinearMap.ker ε0) L)
    (hmin0 : ∀ (x : R.idx 0 → FermatAlg K n) (i : ι0), (R.eps x).1 i ∈ maxIdeal K n)
    (hstar0 : ∀ p : ι0 → FermatAlg K n,
      ∃ y : R.idx 0 → FermatAlg K n,
        (∀ j, inM2 K n (y j)) ∧ (R.eps y).1 = sElem K n hn • p) :
    GoodResUpTo K n hn M (L + 1) where
  idx k := match k with
    | ⟨0, _⟩ => ι0
    | ⟨l + 1, hl⟩ => R.idx ⟨l, by omega⟩
  instFintype k := match k with
    | ⟨0, _⟩ => inferInstance
    | ⟨l + 1, hl⟩ => R.instFintype ⟨l, by omega⟩
  instDecEq k := match k with
    | ⟨0, _⟩ => inferInstance
    | ⟨l + 1, hl⟩ => R.instDecEq ⟨l, by omega⟩
  eps := ε0
  eps_surj := hε0_surj
  d l hl := match l with
    | 0 => (LinearMap.ker ε0).subtype.comp R.eps
    | l' + 1 => R.d l' (by omega)
  exact_zero _ := by
    ext x
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩; exact (R.eps y).2
    · intro hx
      obtain ⟨y, hy⟩ := R.eps_surj ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  exact_succ l hl := match l with
    | 0 => by
      have h1 : LinearMap.ker ((LinearMap.ker ε0).subtype.comp R.eps) = LinearMap.ker R.eps := by
        ext y
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.coe_eq_zero]
      exact (R.exact_zero (by omega)).trans h1.symm
    | l' + 1 => R.exact_succ l' (by omega)
  minimal l hl := match l with
    | 0 => fun x i => hmin0 x i
    | l' + 1 => R.minimal l' (by omega)
  star l hl := match l with
    | 0 => hstar0
    | l' + 1 => R.star l' (by omega)

end GoodRes

section MainConstruction

variable (K : Type u) [Field K] (n : ℕ)

/-- Mutually recursive Betti number sequences a_l (for S) and u_l (for ann_A(x_j)). -/
def seqPair (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, n - 1)
  | 1 => (n, (n - 1) * (n - 1) + (n - 2))
  | l + 2 =>
    let p0 := seqPair n l
    let p1 := seqPair n (l + 1)
    (n * p0.2 + (n - 1) * p0.1, (n - 1) * p1.2 + (n - 2) * p1.1)

def seqA (n l : ℕ) : ℕ := (seqPair n l).1
def seqU (n l : ℕ) : ℕ := (seqPair n l).2

lemma seqA_zero (n : ℕ) : seqA n 0 = 1 := rfl
lemma seqA_one (n : ℕ) : seqA n 1 = n := rfl
lemma seqU_zero (n : ℕ) : seqU n 0 = n - 1 := rfl
lemma seqU_succ (n l : ℕ) : seqU n (l + 1) = (n - 1) * seqU n l + (n - 2) * seqA n l := by
  cases l with
  | zero => simp [seqU, seqA, seqPair]
  | succ l' => rfl
lemma seqA_add_two (n l : ℕ) : seqA n (l + 2) = n * seqU n l + (n - 1) * seqA n l := rfl

lemma seqA_rec (n : ℕ) (hn : 3 ≤ n) : ∀ l : ℕ,
    (seqA n (l + 2) : ℤ) = (n : ℤ) * (seqA n (l + 1) : ℤ) - (seqA n l : ℤ) := by
  intro l
  induction l with
  | zero =>
    rw [seqA_add_two, seqU_zero, seqA_zero, seqA_one]
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    push_cast
    rw [h1]
    ring
  | succ l ih =>
    have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have ha3 : (seqA n (l + 3) : ℤ) = (n : ℤ) * (seqU n (l + 1) : ℤ) + ((n : ℤ) - 1) * (seqA n (l + 1) : ℤ) := by
      have := seqA_add_two n (l + 1)
      have hcast : (seqA n (l + 3) : ℤ) = (n : ℤ) * (seqU n (l + 1) : ℤ) + ((n - 1 : ℕ) : ℤ) * (seqA n (l + 1) : ℤ) := by
        exact_mod_cast this
      rw [h1] at hcast; exact hcast
    have ha2 : (seqA n (l + 2) : ℤ) = (n : ℤ) * (seqU n l : ℤ) + ((n : ℤ) - 1) * (seqA n l : ℤ) := by
      have := seqA_add_two n l
      have hcast : (seqA n (l + 2) : ℤ) = (n : ℤ) * (seqU n l : ℤ) + ((n - 1 : ℕ) : ℤ) * (seqA n l : ℤ) := by
        exact_mod_cast this
      rw [h1] at hcast; exact hcast
    have hu1 : (seqU n (l + 1) : ℤ) = ((n : ℤ) - 1) * (seqU n l : ℤ) + ((n : ℤ) - 2) * (seqA n l : ℤ) := by
      have := seqU_succ n l
      have hcast : (seqU n (l + 1) : ℤ) = ((n - 1 : ℕ) : ℤ) * (seqU n l : ℤ) + ((n - 2 : ℕ) : ℤ) * (seqA n l : ℤ) := by
        exact_mod_cast this
      rw [h1, h2] at hcast; exact hcast
    linear_combination ha3 + (n : ℤ) * hu1 - ((n : ℤ) - 1) * ha2 - ih

/-- Pick an index in Fin n distinct from j (valid for n ≥ 3). -/
def pickNe (n : ℕ) (hn : 3 ≤ n) (j : Fin n) : {k : Fin n // k ≠ j} :=
  if h : j = ⟨0, by omega⟩ then
    ⟨⟨1, by omega⟩, by subst h; simp [Fin.ext_iff]⟩
  else
    ⟨⟨0, by omega⟩, Ne.symm h⟩

/-- The annihilator submodule ann_A(x_j) ⊆ A. -/
noncomputable def annX (j : Fin n) : Submodule (FermatAlg K n) (FermatAlg K n) where
  carrier := {a | a * xElem K n j = 0}
  add_mem' {a b} ha hb := by change (a + b) * xElem K n j = 0; rw [add_mul, ha, hb, add_zero]
  zero_mem' := zero_mul _
  smul_mem' c {a} ha := by change (c * a) * xElem K n j = 0; rw [mul_assoc, ha, mul_zero]

/-- Standard augmentation (Unit → A) →ₗ[A] (A ⧸ m). -/
noncomputable def epsS : (Unit → FermatAlg K n) →ₗ[FermatAlg K n] (FermatAlg K n ⧸ maxIdeal K n) where
  toFun q := Submodule.Quotient.mk (q ())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma epsS_surj : Function.Surjective (epsS K n) := by
  intro x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨fun _ => a, rfl⟩

/-- Standard first differential (Fin n → A) →ₗ[A] (Unit → A) for S. -/
noncomputable def d0S : (Fin n → FermatAlg K n) →ₗ[FermatAlg K n] (Unit → FermatAlg K n) where
  toFun q _ := ∑ i : Fin n, q i * xElem K n i
  map_add' q₁ q₂ := by funext _; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a q := by funext _; simp [Finset.mul_sum, mul_assoc]

/-- Standard augmentation ({k : Fin n // k ≠ j} → A) →ₗ[A] annX j. -/
noncomputable def epsU (j : Fin n) :
    ({k : Fin n // k ≠ j} → FermatAlg K n) →ₗ[FermatAlg K n] annX K n j where
  toFun q :=
    ⟨∑ k : {k : Fin n // k ≠ j}, q k * xElem K n k.1, by
      change (∑ k : {k : Fin n // k ≠ j}, q k * xElem K n k.1) * xElem K n j = 0
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro k _
      rw [mul_assoc, xElem_mul_xElem_of_ne K n k.2, mul_zero]⟩
  map_add' q₁ q₂ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a q := by ext; simp [Finset.mul_sum, mul_assoc]

lemma epsU_surj (hn : 3 ≤ n) (j : Fin n) : Function.Surjective (epsU K n j) := by
  intro ⟨a, ha⟩
  have h012 := (mul_xElem_eq_zero_iff K n hn j a).mp ha
  let k0 := pickNe n hn j
  let q : {k : Fin n // k ≠ j} → FermatAlg K n := fun k =>
    algebraMap K (FermatAlg K n) ((toModel K n a).c1 k.1) +
    algebraMap K (FermatAlg K n) ((toModel K n a).c2 k.1) * xElem K n k.1 +
    if k = k0 then algebraMap K (FermatAlg K n) (toModel K n a).c3 * xElem K n k0.1 ^ 2 else 0
  refine ⟨q, Subtype.ext ?_⟩
  change ∑ k : {k : Fin n // k ≠ j}, q k * xElem K n k.1 = a
  rw [← ofModel_toModel K n hn a, ofModel, h012.1, map_zero, zero_add]
  simp only [q, add_mul, Finset.sum_add_distrib]
  have hs1 : ∑ k : {k : Fin n // k ≠ j},
      algebraMap K (FermatAlg K n) ((toModel K n a).c1 k.1) * xElem K n k.1 =
      ∑ i : Fin n, algebraMap K (FermatAlg K n) ((toModel K n a).c1 i) * xElem K n i := by
    rw [← Finset.sum_subtype (Finset.univ.erase j) (fun _ => by simp)
      (fun i => algebraMap K (FermatAlg K n) ((toModel K n a).c1 i) * xElem K n i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), h012.2.1, map_zero, zero_mul, zero_add]
  have hs2 : ∑ k : {k : Fin n // k ≠ j},
      algebraMap K (FermatAlg K n) ((toModel K n a).c2 k.1) * xElem K n k.1 * xElem K n k.1 =
      ∑ i : Fin n, algebraMap K (FermatAlg K n) ((toModel K n a).c2 i) * xElem K n i ^ 2 := by
    simp only [mul_assoc, ← sq]
    rw [← Finset.sum_subtype (Finset.univ.erase j) (fun _ => by simp)
      (fun i => algebraMap K (FermatAlg K n) ((toModel K n a).c2 i) * xElem K n i ^ 2)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), h012.2.2, map_zero, zero_mul, zero_add]
  have hs3 : ∑ k : {k : Fin n // k ≠ j},
      (if k = k0 then algebraMap K (FermatAlg K n) (toModel K n a).c3 * xElem K n k0.1 ^ 2 else 0) *
        xElem K n k.1 =
      algebraMap K (FermatAlg K n) (toModel K n a).c3 * sElem K n hn := by
    rw [Finset.sum_eq_single k0]
    · simp only [↓reduceIte, mul_assoc, ← pow_succ, xElem_cube_eq_sElem K n hn]
    · intro k _ hk; simp [hk]
    · intro hk; exact absurd (Finset.mem_univ k0) hk
  rw [hs1, hs2, hs3]

/-- Bundled GoodResUpTo for S with fixed degree-0 and degree-1 presentations and exact rank counts. -/
structure GoodResS (hn : 3 ≤ n) (L : ℕ) where
  res : GoodResUpTo K n hn (FermatAlg K n ⧸ maxIdeal K n) L
  e0 : res.idx 0 ≃ Unit
  heps : ∀ q, res.eps q = epsS K n (fun u => q (e0.symm u))
  e1 : ∀ (h0 : 0 < L), res.idx ⟨1, by omega⟩ ≃ Fin n
  hd0 : ∀ (h0 : 0 < L) (q : res.idx ⟨1, by omega⟩ → FermatAlg K n) (i : res.idx 0),
    res.d 0 h0 q i = d0S K n (fun j => q ((e1 h0).symm j)) (e0 i)
  card_eq : ∀ k : Fin (L + 1),
    letI := res.instFintype k
    Fintype.card (res.idx k) = seqA n k.1

/-- Bundled GoodResUpTo for annX j with fixed degree-0 presentation and exact rank counts. -/
structure GoodResU (hn : 3 ≤ n) (j : Fin n) (L : ℕ) where
  res : GoodResUpTo K n hn (annX K n j) L
  e0 : res.idx 0 ≃ {k : Fin n // k ≠ j}
  heps : ∀ q, res.eps q = epsU K n j (fun k => q (e0.symm k))
  card_eq : ∀ k : Fin (L + 1),
    letI := res.instFintype k
    Fintype.card (res.idx k) = seqU n k.1

/-- The kernel K_T = ker (q ↦ ∑ i : T, q i * x_i) for a nonempty subset T ⊆ Fin n. -/
noncomputable def phiT (T : Finset (Fin n)) : (T → FermatAlg K n) →ₗ[FermatAlg K n] FermatAlg K n where
  toFun q := ∑ i : T, q i * xElem K n i.1
  map_add' q₁ q₂ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a q := by simp [Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 800000 in
/-- Build GoodResUpTo for ker (phiT T) of length L from GoodResS L and GoodResU j L. -/
noncomputable def buildResKerT (hn : 3 ≤ n) (T : Finset (Fin n)) (hT : 2 ≤ T.card)
    (L : ℕ) (RS : GoodResS K n hn L) (RU : ∀ j : Fin n, GoodResU K n hn j L) :
    { R : GoodResUpTo K n hn (LinearMap.ker (phiT K n T)) L //
      (∀ k : Fin (L + 1),
        letI := R.instFintype k
        Fintype.card (R.idx k) = T.card * seqU n k.1 + (T.card - 1) * seqA n k.1) ∧
      (∀ (p : T → FermatAlg K n),
        ∃ y : R.idx 0 → FermatAlg K n,
          (∀ j, inM2 K n (y j)) ∧ (R.eps y).1 = sElem K n hn • p) } := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let i0 : T := ⟨hTne.choose, hTne.choose_spec⟩
  let T' := {i : T // i ≠ i0}
  let P : GoodResUpTo K n hn (∀ i : T, annX K n i.1) L :=
    GoodResUpTo.pi K n (fun i : T => (RU i.1).res)
  let Q : GoodResUpTo K n hn (T' → (FermatAlg K n ⧸ maxIdeal K n)) L :=
    GoodResUpTo.pi K n (fun _ : T' => RS.res)
  let f : (∀ i : T, annX K n i.1) →ₗ[FermatAlg K n] LinearMap.ker (phiT K n T) :=
    { toFun := fun a =>
        ⟨fun i => (a i).1, by
          change ∑ i : T, (a i).1 * xElem K n i.1 = 0
          apply Finset.sum_eq_zero; intro i _; exact (a i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf_inj : Function.Injective f := by
    intro a b hab
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val hab) i)
  let g : LinearMap.ker (phiT K n T) →ₗ[FermatAlg K n] (T' → (FermatAlg K n ⧸ maxIdeal K n)) :=
    { toFun := fun a i =>
        Submodule.Quotient.mk (algebraMap K (FermatAlg K n) ((toModel K n (a.1 i.1)).c2 i.1.1))
      map_add' := fun a b => by
        funext i; simp only [Submodule.coe_add, Pi.add_apply, map_add, Model.add_c2]; rfl
      map_smul' := fun b a => by
        funext i
        have ha01 := ((sum_mul_xElem_eq_zero_iff K n hn T a.1).mp a.2).1 i.1
        change Submodule.Quotient.mk (p := maxIdeal K n) (algebraMap K (FermatAlg K n)
          ((toModel K n (b * a.1 i.1)).c2 i.1.1)) =
          b • Submodule.Quotient.mk (p := maxIdeal K n) (algebraMap K (FermatAlg K n)
            ((toModel K n (a.1 i.1)).c2 i.1.1))
        simp only [map_mul, Model.mul_c2, ha01.1, ha01.2, mul_zero, zero_mul, add_zero]
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_maxIdeal_iff K n hn]
        simp only [map_sub, map_mul, smul_eq_mul, Model.sub_c0, Model.mul_c0,
          toModel_algebraMap_c0]
        ring }
  have hker : LinearMap.range f = LinearMap.ker g := by
    ext ⟨a, ha⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, hu⟩
      funext i
      have hui : a i.1 = (u i.1).1 := congrFun (congrArg Subtype.val hu.symm) i.1
      have h012 := (mul_xElem_eq_zero_iff K n hn i.1.1 (u i.1).1).mp (u i.1).2
      change Submodule.Quotient.mk (algebraMap K (FermatAlg K n) ((toModel K n (a i.1)).c2 i.1.1)) = 0
      rw [hui, h012.2.2, map_zero]; rfl
    · intro hga
      have h01_sum := (sum_mul_xElem_eq_zero_iff K n hn T a).mp ha
      have hc2_ne : ∀ i : T, i ≠ i0 → (toModel K n (a i)).c2 i.1 = 0 := by
        intro i hi
        have hgi := congrFun hga ⟨i, hi⟩
        change Submodule.Quotient.mk (algebraMap K (FermatAlg K n) ((toModel K n (a i)).c2 i.1)) = 0 at hgi
        rw [Submodule.Quotient.mk_eq_zero, mem_maxIdeal_iff K n hn] at hgi
        rw [toModel_algebraMap_c0] at hgi
        exact hgi
      have hc2_all : ∀ i : T, (toModel K n (a i)).c2 i.1 = 0 := by
        intro i
        by_cases hi : i = i0
        · subst hi
          have hsum := h01_sum.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
          have hrest : ∑ j ∈ Finset.univ.erase i0, (toModel K n (a j)).c2 j.1 = 0 :=
            Finset.sum_eq_zero fun j hj => hc2_ne j (Finset.ne_of_mem_erase hj)
          rw [hrest, add_zero] at hsum; exact hsum
        · exact hc2_ne i hi
      refine ⟨fun i => ⟨a i, (mul_xElem_eq_zero_iff K n hn i.1 (a i)).mpr
        ⟨(h01_sum.1 i).1, (h01_sum.1 i).2, hc2_all i⟩⟩, rfl⟩
  letI := Q.instFintype 0
  letI := Q.instDecEq 0
  let sigmaVec : Q.idx 0 → LinearMap.ker (phiT K n T) := fun ⟨i, _⟩ =>
    ⟨fun k =>
      if k = i.1 then xElem K n i.1.1 ^ 2
      else if k = i0 then -(xElem K n i0.1 ^ 2)
      else 0, by
      change ∑ k : T, (if k = i.1 then xElem K n i.1.1 ^ 2
        else if k = i0 then -(xElem K n i0.1 ^ 2) else 0) * xElem K n k.1 = 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.1)]
      have hi0_mem : i0 ∈ Finset.univ.erase i.1 :=
        Finset.mem_erase.mpr ⟨Ne.symm i.2, Finset.mem_univ i0⟩
      rw [← Finset.add_sum_erase _ _ hi0_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase i.1).erase i0,
          (if k = i.1 then xElem K n i.1.1 ^ 2
           else if k = i0 then -(xElem K n i0.1 ^ 2) else 0) * xElem K n k.1 = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 : k ≠ i0 := Finset.ne_of_mem_erase hk
        have hk2 : k ≠ i.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [hk1, hk2]
      rw [hrest, add_zero]
      simp only [↓reduceIte, Ne.symm i.2, ← pow_succ, xElem_cube_eq_sElem K n hn]
      linear_combination -xElem_cube_eq_sElem K n hn i0.1⟩
  let σ : (Q.idx 0 → FermatAlg K n) →ₗ[FermatAlg K n] LinearMap.ker (phiT K n T) :=
    piLinearMap K n sigmaVec
  have hσ : ∀ q, g (σ q) = Q.eps q := by
    have hlin : g.comp σ = Q.eps := by
      apply piLinearMap_ext K n
      intro ⟨i, u⟩
      simp only [LinearMap.comp_apply, σ, piLinearMap_single]
      funext i'
      change Submodule.Quotient.mk (algebraMap K (FermatAlg K n)
        ((toModel K n ((sigmaVec ⟨i, u⟩).1 i'.1)).c2 i'.1.1)) =
        RS.res.eps (fun j => Pi.single (M := fun _ : Q.idx 0 => FermatAlg K n) ⟨i, u⟩ (1 : FermatAlg K n) ⟨i', j⟩)
      rw [RS.heps]
      change Submodule.Quotient.mk (algebraMap K (FermatAlg K n)
        ((toModel K n ((sigmaVec ⟨i, u⟩).1 i'.1)).c2 i'.1.1)) =
        Submodule.Quotient.mk (Pi.single (M := fun _ : Q.idx 0 => FermatAlg K n) ⟨i, u⟩ (1 : FermatAlg K n) ⟨i', RS.e0.symm ()⟩)
      have hu : RS.e0.symm () = u := by
        have := RS.e0.symm_apply_apply u
        have hunit : RS.e0 u = () := Subsingleton.elim _ _
        rwa [hunit] at this
      by_cases hii : i' = i
      · subst hii
        have h1 : (sigmaVec ⟨i', u⟩).1 i'.1 = xElem K n i'.1.1 ^ 2 := by simp [sigmaVec]
        rw [h1, map_pow, toModel_xElem, Model.x_sq]
        simp [hu]
      · have hne1 : i'.1 ≠ i.1 := fun h => hii (Subtype.ext h)
        have hne2 : i'.1 ≠ i0 := i'.2
        have h0 : (sigmaVec ⟨i, u⟩).1 i'.1 = 0 := by simp [sigmaVec, hne1, hne2]
        rw [h0, map_zero, Model.zero_c2, Pi.zero_apply, map_zero]
        have hne_sig : (⟨i', RS.e0.symm ()⟩ : Q.idx 0) ≠ ⟨i, u⟩ := by
          intro heq; exact hii (congrArg Sigma.fst heq)
        rw [Pi.single_eq_of_ne hne_sig]
    intro q; exact LinearMap.congr_fun hlin q
  let h0_fn : ∀ (h0 : 0 < L),
      { h0map : (Q.idx ⟨1, by omega⟩ → FermatAlg K n) →ₗ[FermatAlg K n] (P.idx 0 → FermatAlg K n) //
        (∀ q i, inM2 K n (h0map q i)) ∧ ∀ q, f (P.eps (h0map q)) + σ (Q.d 0 h0 q) = 0 } := by
    intro h0
    have h1lt : 1 < L + 1 := by omega
    letI := Q.instFintype ⟨1, h1lt⟩
    letI := Q.instDecEq ⟨1, h1lt⟩
    letI := P.instFintype 0
    letI := P.instDecEq 0
    let h0Vec : Q.idx ⟨1, h1lt⟩ → (P.idx 0 → FermatAlg K n) := fun ⟨i, v⟩ =>
      let r : Fin n := RS.e1 h0 v
      if r = i.1.1 then
        let ki := pickNe n hn i.1.1
        Pi.single (⟨i.1, (RU i.1.1).e0.symm ki⟩ : P.idx 0) (-(xElem K n ki.1 ^ 2))
      else if r = i0.1 then
        let k0 := pickNe n hn i0.1
        Pi.single (⟨i0, (RU i0.1).e0.symm k0⟩ : P.idx 0) (xElem K n k0.1 ^ 2)
      else 0
    have hh0_m2 : ∀ j p, inM2 K n (h0Vec j p) := by
      rintro ⟨i, v⟩ p
      simp only [h0Vec]
      split_ifs
      · by_cases hp : p = ⟨i.1, (RU i.1.1).e0.symm (pickNe n hn i.1.1)⟩
        · subst hp; simp [inM2_neg, inM2_xElem_sq]
        · simp [Pi.single_eq_of_ne hp, inM2_zero]
      · by_cases hp : p = ⟨i0, (RU i0.1).e0.symm (pickNe n hn i0.1)⟩
        · subst hp; simp [inM2_xElem_sq]
        · simp [Pi.single_eq_of_ne hp, inM2_zero]
      · exact inM2_zero K n
    refine ⟨piLinearMap K n h0Vec, ?_, ?_⟩
    · intro q p
      change inM2 K n ((∑ j : Q.idx ⟨1, h1lt⟩, q j • h0Vec j) p)
      rw [Finset.sum_apply]
      exact inM2_sum K n _ _ fun j _ => inM2_mul_left K n (q j) (hh0_m2 j p)
    · have hbasis : ∀ (j : Q.idx ⟨1, h1lt⟩),
          f (P.eps (h0Vec j)) + σ (Q.d 0 h0 (Pi.single j 1)) = 0 := by
        rintro ⟨i, v⟩
        let r : Fin n := RS.e1 h0 v
        have hQd : (Q.d 0 h0 (Pi.single (⟨i, v⟩ : Q.idx ⟨1, h1lt⟩) 1) : Q.idx 0 → FermatAlg K n) =
            xElem K n r • Pi.single (⟨i, RS.e0.symm ()⟩ : Q.idx 0) (1 : FermatAlg K n) := by
          funext x
          rcases x with ⟨i', u⟩
          refine (RS.hd0 h0
            (fun v' => Pi.single (M := fun _ : Q.idx ⟨1, h1lt⟩ => FermatAlg K n)
              ⟨i, v⟩ (1 : FermatAlg K n) ⟨i', v'⟩) u).trans ?_
          by_cases hii : i' = i
          · subst hii
            have hu : u = RS.e0.symm () := by
              have := RS.e0.symm_apply_apply u
              have hunit : RS.e0 u = () := Subsingleton.elim _ _
              rw [hunit] at this
              exact this.symm
            subst hu
            simp only [d0S, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single r]
            · have hv : (RS.e1 h0).symm r = v := (RS.e1 h0).symm_apply_apply v
              simp [hv]
            · intro j _ hjr
              have hne : (⟨i', (RS.e1 h0).symm j⟩ : Q.idx ⟨1, by omega⟩) ≠ ⟨i', v⟩ := by
                intro heq
                have := congrArg (fun x => RS.e1 h0 x) (eq_of_heq (Sigma.mk.inj heq).2)
                simp at this
                exact hjr this
              simp [Pi.single_eq_of_ne hne]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          · have hne_sig : (⟨i', u⟩ : Q.idx 0) ≠ ⟨i, RS.e0.symm ()⟩ := fun heq =>
              hii (congrArg Sigma.fst heq)
            have hrhs : (xElem K n r • Pi.single (M := fun _ : Q.idx 0 => FermatAlg K n)
                ⟨i, RS.e0.symm ()⟩ (1 : FermatAlg K n)) ⟨i', u⟩ = 0 := by
              simp [Pi.smul_apply, Pi.single_eq_of_ne hne_sig]
            refine Eq.trans ?_ hrhs.symm
            change ∑ j : Fin n, Pi.single (M := fun _ : Q.idx ⟨1, h1lt⟩ => FermatAlg K n)
              ⟨i, v⟩ (1 : FermatAlg K n) ⟨i', (RS.e1 h0).symm j⟩ * xElem K n j = 0
            apply Finset.sum_eq_zero
            intro j _
            have hne : (⟨i', (RS.e1 h0).symm j⟩ : Q.idx ⟨1, by omega⟩) ≠ ⟨i, v⟩ := fun heq =>
              hii (congrArg Sigma.fst heq)
            simp [Pi.single_eq_of_ne hne]
        have hσQd : σ (Q.d 0 h0 (Pi.single ⟨i, v⟩ 1)) =
            xElem K n r • sigmaVec ⟨i, RS.e0.symm ()⟩ :=
          (congrArg σ hQd).trans ((σ.map_smul _ _).trans
            (congrArg (xElem K n r • ·) (piLinearMap_single K n sigmaVec _)))
        rw [hσQd]
        apply Subtype.ext
        funext t
        simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply,
          Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
        change ((RU t.1).res.eps (fun w => h0Vec ⟨i, v⟩ ⟨t, w⟩)).1 +
          xElem K n r * (sigmaVec ⟨i, RS.e0.symm ()⟩).1 t = 0
        rw [(RU t.1).heps]
        change (∑ k : {k : Fin n // k ≠ t.1}, h0Vec ⟨i, v⟩ ⟨t, (RU t.1).e0.symm k⟩ * xElem K n k.1) +
          xElem K n r * (if t = i.1 then xElem K n i.1.1 ^ 2
            else if t = i0 then -(xElem K n i0.1 ^ 2) else 0) = 0
        by_cases hri : r = i.1.1
        · have hri0 : r ≠ i0.1 := by rw [hri]; exact fun h => i.2 (Subtype.ext h)
          have hh : h0Vec ⟨i, v⟩ =
              Pi.single (⟨i.1, (RU i.1.1).e0.symm (pickNe n hn i.1.1)⟩ : P.idx 0)
                (-(xElem K n (pickNe n hn i.1.1).1 ^ 2)) := by
            simp [h0Vec, r, hri]
          rw [hh]
          by_cases hti : t = i.1
          · subst hti
            rw [if_pos rfl]
            rw [Finset.sum_eq_single (pickNe n hn i.1.1)]
            · simp only [Pi.single_eq_same, hri]
              linear_combination xElem_cube_eq_sElem K n hn i.1.1 -
                xElem_cube_eq_sElem K n hn (pickNe n hn i.1.1).1
            · intro k _ hk
              have hne : (⟨i.1, (RU i.1.1).e0.symm k⟩ : P.idx 0) ≠
                  ⟨i.1, (RU i.1.1).e0.symm (pickNe n hn i.1.1)⟩ := by
                intro heq
                exact hk ((RU i.1.1).e0.symm.injective (eq_of_heq (Sigma.mk.inj heq).2))
              simp [Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hti]
            have hsum0 : ∑ k : {k : Fin n // k ≠ t.1},
                Pi.single (M := fun _ : P.idx 0 => FermatAlg K n)
                  ⟨i.1, (RU i.1.1).e0.symm (pickNe n hn i.1.1)⟩
                  (-(xElem K n (pickNe n hn i.1.1).1 ^ 2)) ⟨t, (RU t.1).e0.symm k⟩ *
                  xElem K n k.1 = 0 := by
              apply Finset.sum_eq_zero; intro k _
              have hne : (⟨t, (RU t.1).e0.symm k⟩ : P.idx 0) ≠
                  ⟨i.1, (RU i.1.1).e0.symm (pickNe n hn i.1.1)⟩ := fun heq =>
                hti (congrArg Sigma.fst heq)
              simp [Pi.single_eq_of_ne hne]
            rw [hsum0, zero_add]
            split_ifs
            · calc xElem K n r * -(xElem K n i0.1 ^ 2)
                  = -((xElem K n r * xElem K n i0.1) * xElem K n i0.1) := by ring
                _ = 0 := by rw [xElem_mul_xElem_of_ne K n hri0, zero_mul, neg_zero]
            · rw [mul_zero]
        · by_cases hri0 : r = i0.1
          · have hh : h0Vec ⟨i, v⟩ =
                Pi.single (⟨i0, (RU i0.1).e0.symm (pickNe n hn i0.1)⟩ : P.idx 0)
                  (xElem K n (pickNe n hn i0.1).1 ^ 2) := by
              simp [h0Vec, r, hri0]
              intro h; exact absurd h.symm i.2
            rw [hh]
            by_cases hti0 : t = i0
            · subst hti0
              rw [if_neg (Ne.symm i.2), if_pos rfl]
              rw [Finset.sum_eq_single (pickNe n hn i0.1)]
              · simp only [Pi.single_eq_same, ← pow_succ, hri0,
                  xElem_cube_eq_sElem K n hn]
                linear_combination -xElem_cube_eq_sElem K n hn i0.1
              · intro k _ hk
                have hne : (⟨i0, (RU i0.1).e0.symm k⟩ : P.idx 0) ≠
                    ⟨i0, (RU i0.1).e0.symm (pickNe n hn i0.1)⟩ := by
                  intro heq
                  exact hk ((RU i0.1).e0.symm.injective (eq_of_heq (Sigma.mk.inj heq).2))
                simp [Pi.single_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hsum0 : ∑ k : {k : Fin n // k ≠ t.1},
                  Pi.single (M := fun _ : P.idx 0 => FermatAlg K n)
                    ⟨i0, (RU i0.1).e0.symm (pickNe n hn i0.1)⟩
                    (xElem K n (pickNe n hn i0.1).1 ^ 2) ⟨t, (RU t.1).e0.symm k⟩ *
                    xElem K n k.1 = 0 := by
                apply Finset.sum_eq_zero; intro k _
                have hne : (⟨t, (RU t.1).e0.symm k⟩ : P.idx 0) ≠
                    ⟨i0, (RU i0.1).e0.symm (pickNe n hn i0.1)⟩ := fun heq =>
                  hti0 (congrArg Sigma.fst heq)
                simp [Pi.single_eq_of_ne hne]
              rw [hsum0, zero_add]
              rw [if_neg hti0]
              split_ifs
              · rw [sq, ← mul_assoc, xElem_mul_xElem_of_ne K n hri, zero_mul]
              · rw [mul_zero]
          · have hh : h0Vec ⟨i, v⟩ = 0 := by simp [h0Vec, r, hri, hri0]
            rw [hh]
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
            split_ifs
            · rw [sq, ← mul_assoc, xElem_mul_xElem_of_ne K n hri, zero_mul]
            · calc xElem K n r * -(xElem K n i0.1 ^ 2)
                  = -((xElem K n r * xElem K n i0.1) * xElem K n i0.1) := by ring
                _ = 0 := by rw [xElem_mul_xElem_of_ne K n hri0, zero_mul, neg_zero]
            · rw [mul_zero]
      intro q
      have hq : q = ∑ j : Q.idx ⟨1, h1lt⟩, q j • Pi.single j (1 : FermatAlg K n) := by
        funext r; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : f (P.eps (piLinearMap K n h0Vec q)) =
          ∑ j : Q.idx ⟨1, h1lt⟩, q j • f (P.eps (h0Vec j)) := by
        conv_lhs => rw [hq]
        simp [map_sum, map_smul, piLinearMap_single]
      have h2 : σ (Q.d 0 h0 q) =
          ∑ j : Q.idx ⟨1, h1lt⟩, q j • σ (Q.d 0 h0 (Pi.single j 1)) := by
        have hQd_sum : (Q.d 0 h0 q : Q.idx 0 → FermatAlg K n) =
            ∑ j : Q.idx ⟨1, h1lt⟩, q j • (Q.d 0 h0 (Pi.single j 1) : Q.idx 0 → FermatAlg K n) := by
          have hraw : Q.d 0 h0 q = ∑ j : Q.idx ⟨1, h1lt⟩, q j • Q.d 0 h0 (Pi.single j 1) := by
            conv_lhs => rw [hq]
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro j _
            exact (Q.d 0 h0).map_smul (q j) _
          exact hraw
        exact (congrArg σ hQd_sum).trans ((map_sum σ _ _).trans
          (Finset.sum_congr rfl fun j _ => σ.map_smul (q j) _))
      rw [h1, h2, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j _
      rw [← smul_add, hbasis j, smul_zero]
  let R := GoodResUpTo.horseshoe K n P Q f g hf_inj hker σ hσ h0_fn
  refine ⟨R, ?_, ?_⟩
  · intro k
    let _ := R.instFintype k
    let _ := P.instFintype k
    let _ := Q.instFintype k
    let _ := fun i : T => (RU i.1).res.instFintype k
    let _ := RS.res.instFintype k
    have hP : Fintype.card (P.idx k) = T.card * seqU n k.1 := by
      rw [show Fintype.card (P.idx k) = Fintype.card (Σ i : T, (RU i.1).res.idx k) from
        Fintype.card_congr (Equiv.refl _)]
      rw [Fintype.card_sigma]
      simp [fun i : T => (RU i.1).card_eq k]
    have hQ : Fintype.card (Q.idx k) = (T.card - 1) * seqA n k.1 := by
      rw [show Fintype.card (Q.idx k) = Fintype.card (Σ _ : T', RS.res.idx k) from
        Fintype.card_congr (Equiv.refl _)]
      rw [Fintype.card_sigma]
      have hcardT' : Fintype.card T' = T.card - 1 := by
        simp [T', Fintype.card_subtype_compl]
      simp [RS.card_eq k, hcardT']
    rw [show Fintype.card (R.idx k) = Fintype.card (P.idx k ⊕ Q.idx k) from
      Fintype.card_congr (Equiv.refl _)]
    rw [Fintype.card_sum, hP, hQ]
  · intro p
    let _ := fun i : T => (RU i.1).res.instDecEq 0
    let yP : (Σ t : T, (RU t.1).res.idx 0) → FermatAlg K n := fun ⟨t, w⟩ =>
      if w = (RU t.1).e0.symm (pickNe n hn t.1) then
        p t * xElem K n (pickNe n hn t.1).1 ^ 2
      else 0
    refine ⟨Sum.elim yP 0, ?_, ?_⟩
    · intro k; cases k with
      | inl kw =>
        rcases (kw : Σ t : T, (RU t.1).res.idx 0) with ⟨t, w⟩
        simp only [Sum.elim_inl, yP]
        split_ifs
        · exact inM2_mul_left K n (p t) (inM2_xElem_sq K n _)
        · exact inM2_zero K n
      | inr _ => simp [inM2_zero]
    · funext t
      change (f (P.eps yP) + σ 0).1 t = sElem K n hn * p t
      rw [map_zero, add_zero]
      change ((RU t.1).res.eps (fun w => yP ⟨t, w⟩)).1 = sElem K n hn * p t
      rw [(RU t.1).heps]
      change ∑ k : {k : Fin n // k ≠ t.1}, yP ⟨t, (RU t.1).e0.symm k⟩ * xElem K n k.1 =
        sElem K n hn * p t
      rw [Finset.sum_eq_single (pickNe n hn t.1)]
      · simp only [yP, ↓reduceIte]
        rw [mul_assoc, ← pow_succ, xElem_cube_eq_sElem K n hn, mul_comm]
      · intro k _ hk
        have hne : (RU t.1).e0.symm k ≠ (RU t.1).e0.symm (pickNe n hn t.1) :=
          fun heq => hk ((RU t.1).e0.symm.injective heq)
        simp [yP, hne]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Base case L = 0 for GoodResS. -/
noncomputable def buildResS0 (hn : 3 ≤ n) : GoodResS K n hn 0 where
  res :=
    { idx := fun _ => Unit
      instFintype := fun _ => inferInstance
      instDecEq := fun _ => inferInstance
      eps := epsS K n
      eps_surj := epsS_surj K n
      d := fun _ hl => absurd hl (Nat.not_lt_zero _)
      exact_zero := fun h0 => absurd h0 (Nat.not_lt_zero _)
      exact_succ := fun _ hl => absurd hl (Nat.not_lt_zero _)
      minimal := fun _ hl => absurd hl (Nat.not_lt_zero _)
      star := fun _ hl => absurd hl (Nat.not_lt_zero _) }
  e0 := Equiv.refl Unit
  heps := fun _ => rfl
  e1 := fun h0 => absurd h0 (Nat.not_lt_zero _)
  hd0 := fun h0 => absurd h0 (Nat.not_lt_zero _)
  card_eq := fun k => by
    have hk : k.1 = 0 := by omega
    rw [hk, seqA_zero]; rfl

/-- Base case L = 0 for GoodResU j. -/
noncomputable def buildResU0 (hn : 3 ≤ n) (j : Fin n) : GoodResU K n hn j 0 where
  res :=
    { idx := fun _ => {k : Fin n // k ≠ j}
      instFintype := fun _ => inferInstance
      instDecEq := fun _ => inferInstance
      eps := epsU K n j
      eps_surj := epsU_surj K n hn j
      d := fun _ hl => absurd hl (Nat.not_lt_zero _)
      exact_zero := fun h0 => absurd h0 (Nat.not_lt_zero _)
      exact_succ := fun _ hl => absurd hl (Nat.not_lt_zero _)
      minimal := fun _ hl => absurd hl (Nat.not_lt_zero _)
      star := fun _ hl => absurd hl (Nat.not_lt_zero _) }
  e0 := Equiv.refl _
  heps := fun _ => rfl
  card_eq := fun k => by
    have hk : k.1 = 0 := by omega
    rw [hk, seqU_zero]
    simp [Fintype.card_subtype_compl]

/-- Base case L = 1 for GoodResS. -/
noncomputable def buildResS1 (hn : 3 ≤ n) : GoodResS K n hn 1 where
  res :=
    { idx := fun k => match k with | ⟨0, _⟩ => Unit | ⟨_ + 1, _⟩ => Fin n
      instFintype := fun k => match k with | ⟨0, _⟩ => inferInstance | ⟨_ + 1, _⟩ => inferInstance
      instDecEq := fun k => match k with | ⟨0, _⟩ => inferInstance | ⟨_ + 1, _⟩ => inferInstance
      eps := epsS K n
      eps_surj := epsS_surj K n
      d := fun l hl => match l with | 0 => d0S K n | _ + 1 => absurd hl (by omega)
      exact_zero := fun _ => by
        ext q
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨x, rfl⟩
          change Submodule.Quotient.mk (∑ i : Fin n, x i * xElem K n i) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        · intro hq
          have hm : q () ∈ maxIdeal K n := (Submodule.Quotient.mk_eq_zero _).mp hq
          have hc0 : (toModel K n (q ())).c0 = 0 := (mem_maxIdeal_iff K n hn _).mp hm
          let x : Fin n → FermatAlg K n := fun i =>
            algebraMap K (FermatAlg K n) ((toModel K n (q ())).c1 i) +
            algebraMap K (FermatAlg K n) ((toModel K n (q ())).c2 i) * xElem K n i +
            if i = ⟨0, by omega⟩ then
              algebraMap K (FermatAlg K n) (toModel K n (q ())).c3 * xElem K n ⟨0, by omega⟩ ^ 2
            else 0
          refine ⟨x, ?_⟩
          funext u
          have hu : u = () := Subsingleton.elim u ()
          subst hu
          change ∑ i : Fin n, x i * xElem K n i = q ()
          rw [← ofModel_toModel K n hn (q ()), ofModel, hc0, map_zero, zero_add]
          simp only [x, add_mul, Finset.sum_add_distrib, mul_assoc, ← sq]
          congr 1
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp only [↓reduceIte, mul_assoc, ← pow_succ, xElem_cube_eq_sElem K n hn]
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
      exact_succ := fun _ hl => absurd hl (by omega)
      minimal := fun l hl => match l with
        | 0 => fun x _ => by
            change (∑ i : Fin n, x i * xElem K n i) ∈ maxIdeal K n
            exact Ideal.sum_mem _ fun i _ =>
              Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        | _ + 1 => absurd hl (by omega)
      star := fun l hl => match l with
        | 0 => fun p => by
          let y : Fin n → FermatAlg K n :=
            Pi.single ⟨0, by omega⟩ (p () * xElem K n ⟨0, by omega⟩ ^ 2)
          refine ⟨y, ?_, ?_⟩
          · intro j
            by_cases hj : j = ⟨0, by omega⟩
            · subst hj; simp [y, inM2_mul_left, inM2_xElem_sq]
            · simp [y, Pi.single_eq_of_ne hj, inM2_zero]
          · funext u
            have hu : u = () := Subsingleton.elim u ()
            subst hu
            change ∑ i : Fin n, y i * xElem K n i = sElem K n hn * p ()
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp only [y, Pi.single_eq_same, sElem]; ring
            · intro i _ hi; simp [y, Pi.single_eq_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ _) h
        | _ + 1 => absurd hl (by omega) }
  e0 := Equiv.refl Unit
  heps := fun _ => rfl
  e1 := fun _ => Equiv.refl (Fin n)
  hd0 := fun _ _ _ => rfl
  card_eq := fun k => by
    match k with
    | ⟨0, _⟩ => simp [seqA_zero]
    | ⟨1, _⟩ => simp [seqA_one]

/-- Inductive step for GoodResU j: from L to L + 1. -/
noncomputable def stepResU (hn : 3 ≤ n) (L : ℕ) (RS : GoodResS K n hn L)
    (RU : ∀ j : Fin n, GoodResU K n hn j L) (j : Fin n) :
    GoodResU K n hn j (L + 1) := by
  let T : Finset (Fin n) := Finset.univ.erase j
  have hTcard : T.card = n - 1 := by simp [T]
  have hT : 2 ≤ T.card := by omega
  let bKT := buildResKerT K n hn T hT L RS RU
  let eIdx : {k : Fin n // k ≠ j} ≃ T :=
    { toFun := fun ⟨k, hk⟩ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      invFun := fun ⟨k, hk⟩ => ⟨k, (Finset.mem_erase.mp hk).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Transport bKT.1 from LinearMap.ker (phiT T) to LinearMap.ker (epsU j).
  let eKer : LinearMap.ker (phiT K n T) ≃ₗ[FermatAlg K n] LinearMap.ker (epsU K n j) :=
    { toFun := fun ⟨q, hq⟩ =>
        ⟨fun k => q (eIdx k), by
          apply Subtype.ext
          change ∑ k : {k : Fin n // k ≠ j}, q (eIdx k) * xElem K n k.1 = 0
          have := Equiv.sum_comp eIdx (fun i : T => q i * xElem K n i.1)
          exact this.trans hq⟩
      invFun := fun ⟨q, hq⟩ =>
        ⟨fun i => q (eIdx.symm i), by
          change ∑ i : T, q (eIdx.symm i) * xElem K n i.1 = 0
          have := Equiv.sum_comp eIdx.symm (fun k : {k : Fin n // k ≠ j} => q k * xElem K n k.1)
          exact this.trans (congrArg Subtype.val hq)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Rker : GoodResUpTo K n hn (LinearMap.ker (epsU K n j)) L :=
    { idx := bKT.1.idx
      instFintype := bKT.1.instFintype
      instDecEq := bKT.1.instDecEq
      eps := eKer.toLinearMap.comp bKT.1.eps
      eps_surj := eKer.surjective.comp bKT.1.eps_surj
      d := bKT.1.d
      exact_zero := fun h0 => by
        have h1 : LinearMap.ker (eKer.toLinearMap.comp bKT.1.eps) = LinearMap.ker bKT.1.eps := by
          ext x; simp
        rw [h1]; exact bKT.1.exact_zero h0
      exact_succ := bKT.1.exact_succ
      minimal := bKT.1.minimal
      star := bKT.1.star }
  have hmin0 : ∀ (x : Rker.idx 0 → FermatAlg K n) (k : {k : Fin n // k ≠ j}),
      (Rker.eps x).1 k ∈ maxIdeal K n := by
    intro x k
    have hmem := bKT.1.eps x |>.2
    have hc0 := ((sum_mul_xElem_eq_zero_iff K n hn T _).mp hmem).1 (eIdx k) |>.1
    exact (mem_maxIdeal_iff K n hn _).mpr hc0
  have hstar0 : ∀ p : {k : Fin n // k ≠ j} → FermatAlg K n,
      ∃ y : Rker.idx 0 → FermatAlg K n,
        (∀ m, inM2 K n (y m)) ∧ (Rker.eps y).1 = sElem K n hn • p := by
    intro p
    obtain ⟨y, hy_m2, hy_eq⟩ := bKT.2.2 (fun i : T => p (eIdx.symm i))
    refine ⟨y, hy_m2, ?_⟩
    funext k
    change (bKT.1.eps y).1 (eIdx k) = sElem K n hn * p k
    rw [hy_eq]; rfl
  let Rfull := GoodResUpTo.prepend K n {k : Fin n // k ≠ j} (epsU K n j) (epsU_surj K n hn j)
    Rker hmin0 hstar0
  exact
    { res := Rfull
      e0 := Equiv.refl _
      heps := fun _ => rfl
      card_eq := fun k => by
        match k with
        | ⟨0, _⟩ =>
          change Fintype.card {k : Fin n // k ≠ j} = seqU n 0
          rw [seqU_zero]; simp [Fintype.card_subtype_compl]
        | ⟨l + 1, hl⟩ =>
          have hlt : l < L + 1 := by omega
          let _ := bKT.1.instFintype ⟨l, hlt⟩
          have hc := bKT.2.1 ⟨l, hlt⟩
          change Fintype.card (bKT.1.idx ⟨l, hlt⟩) = seqU n (l + 1)
          rw [hc, hTcard, seqU_succ]
          have : n - 1 - 1 = n - 2 := by omega
          rw [this] }

/-- Inductive step for GoodResS: from L to L + 2. -/
noncomputable def stepResS (hn : 3 ≤ n) (L : ℕ) (RS : GoodResS K n hn L)
    (RU : ∀ j : Fin n, GoodResU K n hn j L) :
    GoodResS K n hn (L + 2) := by
  let T : Finset (Fin n) := Finset.univ
  have hTcard : T.card = n := by simp [T]
  have hT : 2 ≤ T.card := by omega
  let bKT := buildResKerT K n hn T hT L RS RU
  -- Transport bKT.1 from LinearMap.ker (phiT Finset.univ) to LinearMap.ker (d0S K n).
  let eIdx : Fin n ≃ T :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := fun i => i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eKer : LinearMap.ker (phiT K n T) ≃ₗ[FermatAlg K n] LinearMap.ker (d0S K n) :=
    { toFun := fun ⟨q, hq⟩ =>
        ⟨fun i => q (eIdx i), by
          funext _
          change ∑ i : Fin n, q (eIdx i) * xElem K n i = 0
          have := Equiv.sum_comp eIdx (fun i : T => q i * xElem K n i.1)
          exact this.trans hq⟩
      invFun := fun ⟨q, hq⟩ =>
        ⟨fun i => q i.1, by
          change ∑ i : T, q i.1 * xElem K n i.1 = 0
          have := Equiv.sum_comp eIdx.symm (fun i : Fin n => q i * xElem K n i)
          exact this.trans (congrFun hq ())⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let RkerD0 : GoodResUpTo K n hn (LinearMap.ker (d0S K n)) L :=
    { idx := bKT.1.idx
      instFintype := bKT.1.instFintype
      instDecEq := bKT.1.instDecEq
      eps := eKer.toLinearMap.comp bKT.1.eps
      eps_surj := eKer.surjective.comp bKT.1.eps_surj
      d := bKT.1.d
      exact_zero := fun h0 => by
        have h1 : LinearMap.ker (eKer.toLinearMap.comp bKT.1.eps) = LinearMap.ker bKT.1.eps := by
          ext x; simp
        rw [h1]; exact bKT.1.exact_zero h0
      exact_succ := bKT.1.exact_succ
      minimal := bKT.1.minimal
      star := bKT.1.star }
  have hmin1 : ∀ (x : RkerD0.idx 0 → FermatAlg K n) (i : Fin n),
      (RkerD0.eps x).1 i ∈ maxIdeal K n := by
    intro x i
    have hmem := (bKT.1.eps x).2
    have hc0 := ((sum_mul_xElem_eq_zero_iff K n hn T _).mp hmem).1 (eIdx i) |>.1
    exact (mem_maxIdeal_iff K n hn _).mpr hc0
  have hstar1 : ∀ p : Fin n → FermatAlg K n,
      ∃ y : RkerD0.idx 0 → FermatAlg K n,
        (∀ m, inM2 K n (y m)) ∧ (RkerD0.eps y).1 = sElem K n hn • p := by
    intro p
    obtain ⟨y, hy_m2, hy_eq⟩ := bKT.2.2 (fun i : T => p i.1)
    refine ⟨y, hy_m2, ?_⟩
    funext i
    change (bKT.1.eps y).1 (eIdx i) = sElem K n hn * p i
    rw [hy_eq]; rfl
  -- Now prepend d0S : (Fin n → A) →ₗ[A] LinearMap.ker (epsS K n).
  let d0S_to_ker : (Fin n → FermatAlg K n) →ₗ[FermatAlg K n] LinearMap.ker (epsS K n) :=
    (d0S K n).codRestrict (LinearMap.ker (epsS K n)) fun q => by
      change Submodule.Quotient.mk (∑ i : Fin n, q i * xElem K n i) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hd0S_surj : Function.Surjective d0S_to_ker := by
    intro ⟨q, hq⟩
    have hm : q () ∈ maxIdeal K n := (Submodule.Quotient.mk_eq_zero _).mp hq
    have hc0 : (toModel K n (q ())).c0 = 0 := (mem_maxIdeal_iff K n hn _).mp hm
    let x : Fin n → FermatAlg K n := fun i =>
      algebraMap K (FermatAlg K n) ((toModel K n (q ())).c1 i) +
      algebraMap K (FermatAlg K n) ((toModel K n (q ())).c2 i) * xElem K n i +
      if i = ⟨0, by omega⟩ then
        algebraMap K (FermatAlg K n) (toModel K n (q ())).c3 * xElem K n ⟨0, by omega⟩ ^ 2
      else 0
    refine ⟨x, Subtype.ext ?_⟩
    funext u
    have hu : u = () := Subsingleton.elim u ()
    subst hu
    change ∑ i : Fin n, x i * xElem K n i = q ()
    rw [← ofModel_toModel K n hn (q ()), ofModel, hc0, map_zero, zero_add]
    simp only [x, add_mul, Finset.sum_add_distrib, mul_assoc, ← sq]
    congr 1
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, mul_assoc, ← pow_succ, xElem_cube_eq_sElem K n hn]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  let eKer2 : LinearMap.ker (d0S K n) ≃ₗ[FermatAlg K n] LinearMap.ker d0S_to_ker :=
    { toFun := fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩
      invFun := fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let RkerD0' : GoodResUpTo K n hn (LinearMap.ker d0S_to_ker) L :=
    { idx := RkerD0.idx
      instFintype := RkerD0.instFintype
      instDecEq := RkerD0.instDecEq
      eps := eKer2.toLinearMap.comp RkerD0.eps
      eps_surj := eKer2.surjective.comp RkerD0.eps_surj
      d := RkerD0.d
      exact_zero := fun h0 => by
        have h1 : LinearMap.ker (eKer2.toLinearMap.comp RkerD0.eps) = LinearMap.ker RkerD0.eps := by
          ext x; simp
        rw [h1]; exact RkerD0.exact_zero h0
      exact_succ := RkerD0.exact_succ
      minimal := RkerD0.minimal
      star := RkerD0.star }
  let RkerEps := GoodResUpTo.prepend K n (Fin n) d0S_to_ker hd0S_surj RkerD0' hmin1 hstar1
  have hmin0 : ∀ (x : RkerEps.idx 0 → FermatAlg K n) (u : Unit),
      (RkerEps.eps x).1 u ∈ maxIdeal K n := by
    intro x _
    change (∑ i : Fin n, x i * xElem K n i) ∈ maxIdeal K n
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hstar0 : ∀ p : Unit → FermatAlg K n,
      ∃ y : RkerEps.idx 0 → FermatAlg K n,
        (∀ m, inM2 K n (y m)) ∧ (RkerEps.eps y).1 = sElem K n hn • p := by
    intro p
    let y : Fin n → FermatAlg K n :=
      Pi.single ⟨0, by omega⟩ (p () * xElem K n ⟨0, by omega⟩ ^ 2)
    refine ⟨y, ?_, ?_⟩
    · intro (j : Fin n)
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj; simp [y, inM2_mul_left, inM2_xElem_sq]
      · simp [y, Pi.single_eq_of_ne hj, inM2_zero]
    · funext u
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      change ∑ i : Fin n, y i * xElem K n i = sElem K n hn * p ()
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [y, Pi.single_eq_same, sElem]; ring
      · intro i _ hi; simp [y, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  let Rfull := GoodResUpTo.prepend K n Unit (epsS K n) (epsS_surj K n) RkerEps hmin0 hstar0
  exact
    { res := Rfull
      e0 := Equiv.refl Unit
      heps := fun _ => rfl
      e1 := fun _ => Equiv.refl (Fin n)
      hd0 := fun _ _ _ => rfl
      card_eq := fun k => by
        match k with
        | ⟨0, _⟩ =>
          change Fintype.card Unit = seqA n 0
          simp [seqA_zero]
        | ⟨1, _⟩ =>
          change Fintype.card (Fin n) = seqA n 1
          simp [seqA_one]
        | ⟨l + 2, hl⟩ =>
          have hlt : l < L + 1 := by omega
          let _ := bKT.1.instFintype ⟨l, hlt⟩
          have hc := bKT.2.1 ⟨l, hlt⟩
          change Fintype.card (bKT.1.idx ⟨l, hlt⟩) = seqA n (l + 2)
          rw [hc, hTcard]
          exact (seqA_add_two n l).symm }

/-- Mutual induction constructing (GoodResS L, ∀ j, GoodResU j L) for every L : ℕ. -/
noncomputable def buildAllRes (hn : 3 ≤ n) :
    ∀ L : ℕ, (GoodResS K n hn L × (∀ j : Fin n, GoodResU K n hn j L)) ×
      (GoodResS K n hn (L + 1) × (∀ j : Fin n, GoodResU K n hn j (L + 1)))
  | 0 =>
    let rs0 := buildResS0 K n hn
    let ru0 := buildResU0 K n hn
    let rs1 := buildResS1 K n hn
    let ru1 := fun j => stepResU K n hn 0 rs0 ru0 j
    ((rs0, ru0), (rs1, ru1))
  | L + 1 =>
    let prev := buildAllRes hn L
    let rsL := prev.1.1
    let ruL := prev.1.2
    let rsL1 := prev.2.1
    let ruL1 := prev.2.2
    let rsL2 := stepResS K n hn L rsL ruL
    let ruL2 := fun j => stepResU K n hn (L + 1) rsL1 ruL1 j
    ((rsL1, ruL1), (rsL2, ruL2))

/-- For every l : ℕ, Ext^l_A(S, S) is K-linearly equivalent to (Fin (seqA n l) → K)
(or a Fintype of cardinality seqA n l). -/
lemma ext_finite_and_finrank (hn : 3 ≤ n) (l : ℕ) :
    FiniteDimensional K (Abelian.Ext (simpleMod K n) (simpleMod K n) l) ∧
      Module.finrank K (Abelian.Ext (simpleMod K n) (simpleMod K n) l) = seqA n l := by
  let RS := (buildAllRes K n hn l).2.1
  let _ := RS.res.instFintype ⟨l, by omega⟩
  have e : Abelian.Ext (simpleMod K n) (simpleMod K n) l ≃ₗ[K] (RS.res.idx ⟨l, by omega⟩ → K) := by
    have e0 := extEquivOfGoodRes K n RS.res 0 l (by omega)
    rw [dif_pos rfl] at e0
    have h0l : (⟨0 + l, by omega⟩ : Fin (l + 2)) = ⟨l, by omega⟩ := Fin.ext (zero_add l)
    rw [← h0l]
    exact e0
  have hfd : FiniteDimensional K (Abelian.Ext (simpleMod K n) (simpleMod K n) l) :=
    LinearEquiv.finiteDimensional e.symm
  have hfr : Module.finrank K (Abelian.Ext (simpleMod K n) (simpleMod K n) l) = seqA n l := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
    exact RS.card_eq ⟨l, by omega⟩
  exact ⟨hfd, hfr⟩

end MainConstruction

end OMA.P_mo_295443

theorem OMA.solution : type_of% @OMA.S_mo_295443.main := by
  intro K _ n hn
  refine ⟨fun l => (OMA.P_mo_295443.ext_finite_and_finrank K n hn l).1, ?_⟩
  intro l hl
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = k + 2 := ⟨l - 2, by omega⟩
  have h2 := (OMA.P_mo_295443.ext_finite_and_finrank K n hn (k + 2)).2
  have h1 := (OMA.P_mo_295443.ext_finite_and_finrank K n hn (k + 1)).2
  have h0 := (OMA.P_mo_295443.ext_finite_and_finrank K n hn k).2
  have hk1 : k + 2 - 1 = k + 1 := by omega
  have hk0 : k + 2 - 2 = k := by omega
  rw [hk1, hk0, h2, h1, h0]
  exact OMA.P_mo_295443.seqA_rec n hn k

