import OMAStatements.S_mo_111110

open OMA.S_mo_111110 Matrix

namespace OMA.P_mo_111110

noncomputable section

/-- Transpose skewness as an entry relation. -/
lemma skewEntry (A : So 7) (i j : Fin 7) : A.val j i = -A.val i j :=
  congrArg (fun M : Mat 7 7 => M i j) ((LieAlgebra.Orthogonal.mem_so _ _ _).mp A.property)

lemma skewDiag (A : So 7) (i : Fin 7) : A.val i i = 0 := by
  linear_combination (1 / 2 : ℂ) * skewEntry A i i

lemma planeEntry (i j k l : Fin 7) :
    (plane i j).val k l = (if i = k ∧ j = l then 1 else 0) -
      (if j = k ∧ i = l then 1 else 0) := rfl

lemma planeSame (i : Fin 7) : plane i i = 0 := by
  apply Subtype.ext
  change Matrix.single i i (1 : ℂ) - Matrix.single i i 1 = 0
  simp

lemma planeSwap (i j : Fin 7) : plane j i = -plane i j := by
  apply Subtype.ext
  change Matrix.single j i (1 : ℂ) - Matrix.single i j 1 = -(_ - _)
  rw [neg_sub]

lemma skewSum {ι : Type} [Fintype ι] (u : ι → So 7) :
    (∑ i, u i).val = ∑ i, (u i).val := by
  let _ : LieRing (Mat 7 7) := LieRing.ofAssociativeRing
  exact map_sum (So 7).incl.toLinearMap u Finset.univ

lemma planeUpper (i j k l : Fin 7) (hij : i < j) (hkl : k < l) :
    (plane i j).val k l = if k = i ∧ l = j then 1 else 0 := by
  have hn : ¬ (j = k ∧ i = l) := by
    rintro ⟨rfl, rfl⟩
    exact hij.asymm hkl
  rw [planeEntry, if_neg hn, sub_zero]
  congr 1
  exact propext ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩, fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩

def buildSkew (u : Fin 7 → Fin 7 → ℂ) : So 7 :=
  ∑ i : Fin 7, ∑ j : Fin 7, if i < j then u i j • plane i j else 0

lemma buildEntry (u : Fin 7 → Fin 7 → ℂ) (k l : Fin 7) (h : k < l) :
    (buildSkew u).val k l = u k l := by
  unfold buildSkew
  simp only [skewSum, Matrix.sum_apply]
  have aux (i j : Fin 7) :
      (if i < j then u i j • plane i j else 0).val k l =
        if k = i then if l = j then u k l else 0 else 0 := by
    by_cases hij : i < j
    · rw [if_pos hij]
      change u i j * (plane i j).val k l = _
      rw [planeUpper i j k l hij h]
      by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk, hl]
    · rw [if_neg hij]
      change (0 : ℂ) = _
      by_cases hk : k = i <;> by_cases hl : l = j
      · subst i
        subst j
        exact (hij h).elim
      all_goals simp [hk, hl]
  simp_rw [aux]
  simp

lemma skewExt {A B : So 7} (h : ∀ i j, i < j → A.val i j = B.val i j) : A = B := by
  apply Subtype.ext
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h i j hij
  · rw [skewDiag, skewDiag]
  · rw [skewEntry A j i, skewEntry B j i, h j i hji]

lemma buildEq (A : So 7) : buildSkew A.val = A :=
  skewExt fun i j h => buildEntry _ i j h

abbrev Upper := {p : Fin 7 × Fin 7 // p.1 < p.2}

lemma soDimension : 21 ≤ Module.finrank ℂ (So 7) := by
  let U (v : Upper → ℂ) (i j : Fin 7) := if h : i < j then v ⟨(i,j), h⟩ else 0
  have hlin : ∀ (x y : Upper → ℂ), buildSkew (U (x + y)) =
      buildSkew (U x) + buildSkew (U y) := by
    intro x y
    apply skewExt
    intro i j hij
    change (buildSkew (U (x + y))).val i j =
      (buildSkew (U x)).val i j + (buildSkew (U y)).val i j
    simp [buildEntry, U, hij]
  let L : (Upper → ℂ) →ₗ[ℂ] So 7 :=
    { toFun := fun v => buildSkew (U v)
      map_add' := hlin
      map_smul' := by
        intro c v
        apply skewExt
        intro i j hij
        change (buildSkew (U (c • v))).val i j = c * (buildSkew (U v)).val i j
        simp [buildEntry, U, hij] }
  have hinj : Function.Injective L := by
    intro a b hab
    ext ⟨⟨i,j⟩, hij⟩
    have he := congrArg (fun A : So 7 => A.val i j) hab
    change (buildSkew (U a)).val i j = (buildSkew (U b)).val i j at he
    simpa [buildEntry, U, hij] using he
  have ha : Fintype.card Upper = 21 := by decide
  simpa [Module.finrank_pi, ha] using LinearMap.finrank_le_finrank_of_injective hinj

abbrev diagUnit (i : Fin 7) : Mat 7 7 := Matrix.single i i 1

lemma planeSquare (i j : Fin 7) :
    (plane i j).val * (plane i j).val =
      if i = j then 0 else -(diagUnit i + diagUnit j) := by
  by_cases h : i = j
  · subst j
    simp [planeSame]
  · change (Matrix.single i j (1 : ℂ) - Matrix.single j i 1) *
        (Matrix.single i j 1 - Matrix.single j i 1) = _
    have h0 : Matrix.single i j (1 : ℂ) * Matrix.single i j 1 = (0 : Mat 7 7) := by
      apply Matrix.single_mul_single_of_ne
      exact Ne.symm h
    have h1 : Matrix.single j i (1 : ℂ) * Matrix.single j i 1 = (0 : Mat 7 7) := by
      apply Matrix.single_mul_single_of_ne
      exact h
    rw [sub_mul, mul_sub, mul_sub, h0, h1, if_neg h]
    simp only [Matrix.single_mul_single_same, one_mul, zero_sub, sub_zero, diagUnit]
    abel

lemma sumPlaneSquare (i : Fin 7) :
    ∑ j : Fin 7, (plane i j).val * (plane i j).val =
      -(1 + (5 : ℂ) • diagUnit i) := by
  have ht (j : Fin 7) : (if i = j then 0 else -(diagUnit i + diagUnit j)) =
      -(diagUnit i + diagUnit j) + if i = j then (2 : ℂ) • diagUnit i else 0 := by
    split_ifs with h
    · subst j
      module
    · simp
  have hd : (∑ j : Fin 7, diagUnit j) = 1 := Matrix.sum_single_one
  have hi : (∑ j : Fin 7, if i = j then (2 : ℂ) • diagUnit i else 0) =
      (2 : ℂ) • diagUnit i := by simp
  have hc : (∑ _j : Fin 7, diagUnit i) = (7 : ℂ) • diagUnit i := by
    simp [← Nat.cast_smul_eq_nsmul ℂ]
  simp_rw [planeSquare, ht]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib, hc, hd, hi]
  module

lemma sandwichPlane (A : So 7) (i j : Fin 7) :
    (plane i j).val * A.val * (plane i j).val =
      -(A.val i j) • (plane i j).val := by
  change (Matrix.single i j (1 : ℂ) - Matrix.single j i 1) * A.val *
      (Matrix.single i j 1 - Matrix.single j i 1) =
      -(A.val i j) • (Matrix.single i j 1 - Matrix.single j i 1)
  rw [sub_mul, sub_mul, mul_sub, mul_sub, smul_sub, Matrix.smul_single, Matrix.smul_single]
  simp only [Matrix.single_mul_mul_single, one_mul, mul_one, skewDiag, Matrix.single_zero,
    sub_zero, zero_sub, sub_neg_eq_add, smul_eq_mul, skewEntry A i j]
  simp only [← Matrix.single_neg, sub_eq_add_neg, neg_neg]

lemma diagLeft (A : Mat 7 7) (i k l : Fin 7) :
    (diagUnit i * A) k l = if i = k then A k l else 0 := by
  by_cases h : i = k
  · subst k
    simp
  · simp [Matrix.single_mul_apply_of_ne, h, Ne.symm h]

lemma diagRight (A : Mat 7 7) (i k l : Fin 7) :
    (A * diagUnit i) k l = if i = l then A k l else 0 := by
  by_cases h : i = l
  · subst l
    simp
  · simp [Matrix.mul_single_apply_of_ne, h, Ne.symm h]

lemma sumSandwich (A : So 7) (i : Fin 7) :
    ∑ j : Fin 7, (plane i j).val * A.val * (plane i j).val =
      -(diagUnit i * A.val + A.val * diagUnit i) := by
  simp_rw [sandwichPlane, neg_smul, Finset.sum_neg_distrib]
  congr 1
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, planeEntry, mul_sub,
    Matrix.add_apply, diagLeft, diagRight, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib]
  by_cases hk : i = k <;> by_cases hl : i = l
  · subst k
    subst l
    simp [skewDiag]
  · subst k
    simp [hl]
  · subst l
    simp [hk, skewEntry A i k]
  · simp [hk, hl]

def projectRowCol (i : Fin 7) (A : So 7) : So 7 :=
  (- (1 / 3 : ℂ)) • ((∑ j : Fin 7, ⁅plane i j, ⁅plane i j, A⁆⁆) + (2 : ℂ) • A)

lemma projectVal (i : Fin 7) (A : So 7) :
    (projectRowCol i A).val = diagUnit i * A.val + A.val * diagUnit i := by
  unfold projectRowCol
  change (- (1 / 3 : ℂ)) •
    ((∑ j : Fin 7, ⁅plane i j, ⁅plane i j, A⁆⁆).val + (2 : ℂ) • A.val) = _
  rw [skewSum]
  have h (j : Fin 7) :
      (⁅plane i j, ⁅plane i j, A⁆⁆ : So 7).val =
        ((plane i j).val * (plane i j).val) * A.val +
        A.val * ((plane i j).val * (plane i j).val) -
        (2 : ℂ) • ((plane i j).val * A.val * (plane i j).val) := by
    change (plane i j).val * ((plane i j).val * A.val - A.val * (plane i j).val) -
      ((plane i j).val * A.val - A.val * (plane i j).val) * (plane i j).val = _
    rw [two_smul]
    noncomm_ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.smul_sum, sumPlaneSquare, sumSandwich]
  simp only [neg_mul, mul_neg, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, smul_neg]
  module

lemma projectTwice (i j : Fin 7) (h : i ≠ j) (A : So 7) :
    projectRowCol j (projectRowCol i A) = (A.val i j) • plane i j := by
  apply Subtype.ext
  ext k l
  change (projectRowCol j (projectRowCol i A)).val k l = A.val i j * (plane i j).val k l
  simp only [projectVal, Matrix.add_apply, diagLeft, diagRight, planeEntry]
  by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l
  all_goals
    first
    | exact (h (hik.trans hjk.symm)).elim
    | exact (h (hil.trans hjl.symm)).elim
    | simp [hik, hil, hjk, hjl]
  · have hkl : k ≠ l := fun he => hil (hik.trans he)
    simp [hkl, Ne.symm hkl]
  · have hkl : k ≠ l := fun he => hik (hil.trans he.symm)
    simp [hkl, Ne.symm hkl, skewEntry A l k]

lemma planeBracket (i j k : Fin 7) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅plane i j, plane j k⁆ = plane i k := by
  apply Subtype.ext
  change (Matrix.single i j (1 : ℂ) - Matrix.single j i 1) *
      (Matrix.single j k 1 - Matrix.single k j 1) -
      (Matrix.single j k 1 - Matrix.single k j 1) *
      (Matrix.single i j 1 - Matrix.single j i 1) = _
  simp [plane, sub_mul, mul_sub, Matrix.single_mul_single_of_ne,
    hij, hjk, hik, hij.symm, hjk.symm, hik.symm]

/-- A nonzero kernel would contain a plane generator and hence every plane generator.
The two row and column projections isolate a nonzero entry of a kernel element. -/
lemma soNoFour (f : So 7 →ₗ[ℂ] Mat 4 4)
    (hf : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x) (A : So 7) : f A = 0 := by
  have hn : ¬ Function.Injective f := by
    intro hi
    have hdim := soDimension.trans (LinearMap.finrank_le_finrank_of_injective hi)
    rw [Module.finrank_matrix] at hdim
    norm_num at hdim
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨D, hD, hne⟩ := hn
  have hs : ∃ i j : Fin 7, i < j ∧ D.val i j ≠ 0 := by
    by_contra! he
    exact hne (skewExt fun i j hij => he i j hij)
  obtain ⟨i,j,hij,hc⟩ := hs
  have step (k : Fin 7) (x : So 7) (hx : f x = 0) : f (projectRowCol k x) = 0 := by
    simp [projectRowCol, hf, hx]
  have hh := step j _ (step i D hD)
  rw [projectTwice i j hij.ne, map_smul, smul_eq_zero] at hh
  have hzero : f (plane i j) = 0 := hh.resolve_left hc
  have col (k : Fin 7) : f (plane k j) = 0 := by
    by_cases hki : k = i
    · simpa [hki] using hzero
    by_cases hkj : k = j
    · simp [hkj, planeSame]
    rw [← planeBracket k i j hki hij.ne hkj, hf, hzero]
    simp
  have all (k l : Fin 7) : f (plane k l) = 0 := by
    by_cases hkj : k = j
    · subst k
      rw [planeSwap l j, map_neg, col, neg_zero]
    by_cases hlj : l = j
    · simpa [hlj] using col k
    by_cases hkl : k = l
    · simp [hkl, planeSame]
    rw [← planeBracket k j l hkj (Ne.symm hlj) hkl, hf, col]
    simp
  rw [← buildEq A]
  simp only [buildSkew, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  split_ifs <;> simp [all]

abbrev IMat := Matrix (Fin 8) (Fin 8) ℤ

def pairGamma (i j : Fin 7) : IMat := gamma i * gamma j

def castRing : IMat →+* Mat 8 8 := (Int.castRingHom ℂ).mapMatrix

lemma spinOnPlane (i j : Fin 7) (hij : i < j) : spin (plane i j) = spinPlane i j := by
  unfold spin
  have aux (k l : Fin 7) :
      (if k < l then (plane i j).val k l • spinPlane k l else 0) =
        if k = i then if l = j then spinPlane i j else 0 else 0 := by
    by_cases hkl : k < l
    · rw [if_pos hkl, planeUpper i j k l hij hkl]
      by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk, hl]
    · rw [if_neg hkl]
      by_cases hk : k = i <;> by_cases hl : l = j
      · subst k
        subst l
        exact (hkl hij).elim
      all_goals simp [hk, hl]
  simp_rw [aux]
  simp

lemma gammaIn (S : Subalgebra ℂ (Mat 8 8))
    (hS : ∀ i j, i < j → spinPlane i j ∈ S) (i j : Fin 7) (hij : i < j) :
    castRing (pairGamma i j) ∈ S := by
  have h := S.smul_mem (hS i j hij) (-2 : ℂ)
  convert h using 1
  change castMat (gamma i * gamma j) = (-2 : ℂ) • spinPlane i j
  rw [spinPlane, smul_smul]
  norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma flipTop : tensorPauli 1 0 0 = -(pairGamma 3 4 * pairGamma 5 6) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma flipMid : tensorPauli 0 1 0 = pairGamma 1 2 * pairGamma 3 6 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma flipBot : tensorPauli 0 0 1 = pairGamma 0 2 * pairGamma 3 4 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma signTop : tensorPauli 2 0 0 = pairGamma 2 4 * pairGamma 5 6 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma signMid : tensorPauli 0 2 0 = -(pairGamma 1 2 * pairGamma 3 5) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma signBot : tensorPauli 0 0 2 = -(pairGamma 0 1 * pairGamma 5 6) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma projectorCertificate :
    (1 + tensorPauli 2 0 0) * (1 + tensorPauli 0 2 0) * (1 + tensorPauli 0 0 2) =
      (8 : ℤ) • Matrix.single (0 : Fin 8) (0 : Fin 8) (1 : ℤ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def flipWord (i : Fin 8) : IMat :=
  (if i.val / 4 % 2 = 1 then tensorPauli 1 0 0 else 1) *
  (if i.val / 2 % 2 = 1 then tensorPauli 0 1 0 else 1) *
  (if i.val % 2 = 1 then tensorPauli 0 0 1 else 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma wordColumn : ∀ i j : Fin 8, flipWord i j 0 = if i = j then 1 else 0 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma wordRow : ∀ i j : Fin 8, flipWord i 0 j = if i = j then 1 else 0 := by decide

lemma castSingleZero :
    castRing (Matrix.single (0 : Fin 8) (0 : Fin 8) (1 : ℤ)) =
      Matrix.single 0 0 1 := by
  ext i j
  change ((Matrix.single (0 : Fin 8) (0 : Fin 8) (1 : ℤ) i j : ℤ) : ℂ) = _
  simp [Matrix.single_apply, apply_ite]

/-- The sign matrices isolate a basis vector. Bit flips move its row and column
to produce each matrix unit. -/
lemma spinGenerates (S : Subalgebra ℂ (Mat 8 8))
    (hS : ∀ i j, i < j → spinPlane i j ∈ S) (i j : Fin 8) :
    Matrix.single i j 1 ∈ S := by
  have hg (a b : Fin 7) (h : a < b) := gammaIn S hS a b h
  have hz0 : castRing (tensorPauli 2 0 0) ∈ S := by
    rw [signTop, map_mul]
    exact S.mul_mem (hg 2 4 (by decide)) (hg 5 6 (by decide))
  have hz1 : castRing (tensorPauli 0 2 0) ∈ S := by
    rw [signMid, map_neg, map_mul]
    exact S.neg_mem (S.mul_mem (hg 1 2 (by decide)) (hg 3 5 (by decide)))
  have hz2 : castRing (tensorPauli 0 0 2) ∈ S := by
    rw [signBot, map_neg, map_mul]
    exact S.neg_mem (S.mul_mem (hg 0 1 (by decide)) (hg 5 6 (by decide)))
  have hP := S.mul_mem (S.mul_mem (S.add_mem S.one_mem hz0) (S.add_mem S.one_mem hz1))
    (S.add_mem S.one_mem hz2)
  have hcert := congrArg castRing projectorCertificate
  simp only [map_mul, map_add, map_one, map_zsmul, castSingleZero] at hcert
  rw [hcert] at hP
  have h00 : Matrix.single (0 : Fin 8) (0 : Fin 8) (1 : ℂ) ∈ S := by
    have h := S.smul_mem hP (1 / 8 : ℂ)
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul] at h
    norm_num at h
    exact h
  have hx0 : castRing (tensorPauli 1 0 0) ∈ S := by
    rw [flipTop, map_neg, map_mul]
    exact S.neg_mem (S.mul_mem (hg 3 4 (by decide)) (hg 5 6 (by decide)))
  have hx1 : castRing (tensorPauli 0 1 0) ∈ S := by
    rw [flipMid, map_mul]
    exact S.mul_mem (hg 1 2 (by decide)) (hg 3 6 (by decide))
  have hx2 : castRing (tensorPauli 0 0 1) ∈ S := by
    rw [flipBot, map_mul]
    exact S.mul_mem (hg 0 2 (by decide)) (hg 3 4 (by decide))
  have hw (k : Fin 8) : castRing (flipWord k) ∈ S := by
    simp only [flipWord, map_mul]
    apply S.mul_mem
    · apply S.mul_mem <;> split_ifs <;> simp_all
    · split_ifs <;> simp_all
  have heq : castRing (flipWord i) * Matrix.single 0 0 1 * castRing (flipWord j) =
      Matrix.single i j 1 := by
    ext a b
    have hl (M : Mat 8 8) (k l : Fin 8) :
        (M * (Matrix.single 0 0 1 : Mat 8 8)) k l = if l = 0 then M k 0 else 0 := by
      by_cases hh : l = 0
      · subst l
        simp
      · simp [Matrix.mul_single_apply_of_ne, hh]
    rw [Matrix.mul_apply]
    simp_rw [hl, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change (↑(flipWord i a 0) : ℂ) * (↑(flipWord j 0 b) : ℂ) = _
    rw [wordColumn, wordRow, Matrix.single_apply]
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
  rw [← heq]
  exact S.mul_mem (S.mul_mem (hw i) h00) (hw j)

def stabilizes (K : Submodule ℂ (Vec 8)) : Subalgebra ℂ (Mat 8 8) where
  carrier := {M | ∀ v ∈ K, M *ᵥ v ∈ K}
  mul_mem' := by
    intro a b ha hb v hv
    change (a * b) *ᵥ v ∈ K
    rw [← Matrix.mulVec_mulVec]
    exact ha _ (hb _ hv)
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb v hv
    change (a + b) *ᵥ v ∈ K
    rw [Matrix.add_mulVec]
    exact K.add_mem (ha _ hv) (hb _ hv)
  zero_mem' := by simp
  algebraMap_mem' := by
    intro c v hv
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact K.smul_mem c hv

lemma intertwinerInj (T : Vec 8 →ₗ[ℂ] Vec 8) (hT : T ≠ 0) (g : So 7 → Mat 8 8)
    (h : ∀ A v, T (spin A *ᵥ v) = g A *ᵥ T v) : Function.Injective T := by
  let K := LinearMap.ker T
  have hs (i j : Fin 7) (hij : i < j) : spinPlane i j ∈ stabilizes K := by
    intro v hv
    change T v = 0 at hv
    change T (spinPlane i j *ᵥ v) = 0
    rw [← spinOnPlane i j hij, h, hv, Matrix.mulVec_zero]
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j : Fin 8, v j ≠ 0 := by
    by_contra! hh
    exact hne (funext hh)
  have allBasis (i : Fin 8) : T (Pi.single i 1) = 0 := by
    have hm : Matrix.single i j (1 : ℂ) ∈ stabilizes K := spinGenerates _ hs i j
    have hr := hm v hv
    change T ((Matrix.single i j (1 : ℂ)) *ᵥ v) = 0 at hr
    rw [Matrix.single_mulVec_eq, one_mul] at hr
    rw [map_smul, smul_eq_zero] at hr
    exact hr.resolve_left hj
  apply hT
  apply LinearMap.ext
  intro u
  have hu : u = ∑ i : Fin 8, u i • Pi.single i (1 : ℂ) := by
    ext k
    simp [Pi.single_apply, apply_ite]
  rw [hu]
  simp [allBasis]

lemma commutesWithSpinScalar (M : Mat 8 8)
    (hc : ∀ A : So 7, spin A * M = M * spin A) : M = M 0 0 • 1 := by
  have hh (i j : Fin 7) (hij : i < j) :
      spinPlane i j ∈ Subalgebra.centralizer ℂ {M} := by
    rw [Subalgebra.mem_centralizer_iff]
    intro N hN
    have hNM : N = M := hN
    rw [hNM, ← spinOnPlane i j hij, hc]
  have all (i j : Fin 8) :
      Matrix.single i j (1 : ℂ) * M = M * Matrix.single i j 1 := by
    have hm := spinGenerates _ hh i j
    rw [Subalgebra.mem_centralizer_iff] at hm
    exact (hm M (by simp)).symm
  ext i j
  by_cases hij : i = j
  · subst j
    have he := congrArg (fun N : Mat 8 8 => N i 0) (all i 0)
    simpa [Matrix.one_apply] using he.symm
  · have he := congrArg (fun N : Mat 8 8 => N i j) (all i i)
    simpa [Matrix.mul_single_apply_of_ne, Ne.symm hij, Matrix.one_apply, hij] using he

def testOdd : FOdd := (Pi.single 0 1, Pi.single 1 1)

def squareInt : IMat := pairGamma 1 3 - pairGamma 2 5 - pairGamma 4 6

def inverseInt : IMat :=
  !![0,-1,0,0,0,0,0,0;1,0,0,0,0,0,0,0;0,0,0,3,0,0,0,0;0,0,-3,0,0,0,0,0;
     0,0,0,0,0,3,0,0;0,0,0,0,-3,0,0,0;0,0,0,0,0,0,0,3;0,0,0,0,0,0,-3,0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma inverseCertificate : squareInt * inverseInt = (3 : ℤ) • (1 : IMat) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
lemma coeffCertificate : ∀ i j : Fin 7, i < j →
    pairGamma i j 0 1 - pairGamma i j 1 0 =
      (if i = 1 ∧ j = 3 then 2 else 0) -
      (if i = 2 ∧ j = 5 then 2 else 0) -
      (if i = 4 ∧ j = 6 then 2 else 0) := by decide

lemma testSpin : spin (fOdd testOdd testOdd).1 = (1 / 2 : ℂ) • castRing squareInt := by
  unfold spin
  have aux (i j : Fin 7) (hij : i < j) :
      (fOdd testOdd testOdd).1.val i j =
        spinPlane i j 0 1 - spinPlane i j 1 0 := by
    change (buildSkew (fun a b => testOdd.1 ⬝ᵥ (spinPlane a b *ᵥ testOdd.2))).val i j -
      (buildSkew (fun a b => testOdd.2 ⬝ᵥ (spinPlane a b *ᵥ testOdd.1))).val i j = _
    rw [buildEntry _ _ _ hij, buildEntry _ _ _ hij]
    simp [testOdd, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  have hterm (i j : Fin 7) :
      (if i < j then (fOdd testOdd testOdd).1.val i j • spinPlane i j else 0) =
        (1 / 2 : ℂ) •
          ((if i = 1 ∧ j = 3 then castRing (pairGamma i j) else 0) -
           (if i = 2 ∧ j = 5 then castRing (pairGamma i j) else 0) -
           (if i = 4 ∧ j = 6 then castRing (pairGamma i j) else 0)) := by
    by_cases h : i < j
    · rw [if_pos h, aux i j h, spinPlane, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_sub, smul_smul]
      change ((-(1 / 2 : ℂ)) *
          ((↑(pairGamma i j 0 1) : ℂ) - ↑(pairGamma i j 1 0)) * (-(1 / 2 : ℂ))) •
          castRing (pairGamma i j) = _
      rw [← Int.cast_sub, coeffCertificate _ _ h]
      by_cases h₁ : i = 1 ∧ j = 3 <;> by_cases h₂ : i = 2 ∧ j = 5 <;>
        by_cases h₃ : i = 4 ∧ j = 6
      all_goals
        simp [h₁, h₂, h₃]
    · have h₁ : ¬ (i = 1 ∧ j = 3) := fun ⟨hi,hj⟩ => h (by subst i; subst j; decide)
      have h₂ : ¬ (i = 2 ∧ j = 5) := fun ⟨hi,hj⟩ => h (by subst i; subst j; decide)
      have h₃ : ¬ (i = 4 ∧ j = 6) := fun ⟨hi,hj⟩ => h (by subst i; subst j; decide)
      simp [h, h₁, h₂, h₃]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib, ite_and]
  simp [squareInt, map_sub]

lemma testSpinRightInv :
    spin (fOdd testOdd testOdd).1 * ((2 / 3 : ℂ) • castRing inverseInt) = 1 := by
  have h := congrArg castRing inverseCertificate
  simp only [map_mul, map_zsmul, map_one] at h
  rw [testSpin, mul_smul_comm, smul_mul_assoc, smul_smul, h,
    ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  norm_num

def spinSlot (b : Bool) : Vec 8 →ₗ[ℂ] FOdd :=
  if b then LinearMap.inl ℂ _ _ else LinearMap.inr ℂ _ _

def getColumn (j : Fin 4) : OOdd →ₗ[ℂ] Vec 8 where
  toFun M i := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A nonzero column of the odd map identifies the eight-dimensional orthogonal module
with the spin module. The chosen odd square is invertible there, but the square of
an odd orthosymplectic matrix factors through the four-dimensional symplectic module. -/
lemma noComplexEmbedding
    (even : FEven →ₗ[ℂ] OEven) (odd : FOdd →ₗ[ℂ] OOdd)
    (hi : Function.Injective odd) (he : ∀ A, oEven (even A))
    (hEE : ∀ A B, even ⁅A,B⁆ =
      ((even A).1 * (even B).1 - (even B).1 * (even A).1,
       (even A).2 * (even B).2 - (even B).2 * (even A).2))
    (hEO : ∀ A x, odd (fMixed A x) = oMixed (even A) (odd x))
    (hOO : ∀ x y, even (fOdd x y) = oOdd (odd x) (odd y)) : False := by
  let g (A : So 7) := (even (A, 0)).1
  let f := (LinearMap.snd ℂ (Mat 8 8) (Mat 4 4)).comp
    (even.comp (LinearMap.inl ℂ (So 7) Sl₂))
  have hf (A B : So 7) : f ⁅A,B⁆ = f A * f B - f B * f A := by
    simpa [f, show (⁅(A, (0 : Sl₂)), (B, 0)⁆ : FEven) = (⁅A,B⁆, 0) by
      simp [LieAlgebra.Prod.bracket_apply]] using congrArg Prod.snd (hEE (A, 0) (B, 0))
  have hzero (A : So 7) : (even (A, 0)).2 = 0 := soNoFour f hf A
  let T (b : Bool) (j : Fin 4) := (getColumn j).comp (odd.comp (spinSlot b))
  obtain ⟨b, j, hT⟩ : ∃ b j, T b j ≠ 0 := by
    by_contra! hn
    have hz : odd (Pi.single 0 1, 0) = 0 := by
      ext i j
      exact congrArg (fun L : Vec 8 →ₗ[ℂ] Vec 8 => L (Pi.single 0 1) i) (hn true j)
    have hv := hi (hz.trans (map_zero odd).symm)
    have hbad := congrArg (fun x : FOdd => x.1 (0 : Fin 8)) hv
    simp at hbad
  have hTIntertwine (A : So 7) (v : Vec 8) : T b j (spin A *ᵥ v) = g A *ᵥ T b j v := by
    have hsplit : fMixed (A, 0) (spinSlot b v) = spinSlot b (spin A *ᵥ v) := by
      cases b <;> simp [fMixed, spinSlot, LinearMap.inl, LinearMap.inr]
    have hm := hEO (A, 0) (spinSlot b v)
    rw [hsplit, oMixed, hzero, Matrix.mul_zero, sub_zero] at hm
    ext i
    exact congrArg (fun M : OOdd => M i j) hm
  let e : Vec 8 ≃ₗ[ℂ] Vec 8 :=
    LinearEquiv.ofInjectiveEndo (T b j) (intertwinerInj _ hT g hTIntertwine)
  let P := LinearMap.toMatrix' e.toLinearMap
  let Q := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext e.apply_symm_apply
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext e.symm_apply_apply
  have hP (A : So 7) : P * spin A = g A * P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [LinearMap.toMatrix'_mulVec, P]
    exact hTIntertwine A _
  have hQ (A : So 7) : spin A * Q = Q * g A := by
    calc
      _ = (Q * (P * spin A)) * Q := by simp [← mul_assoc, hQP]
      _ = _ := by simp [hP, mul_assoc, hPQ]
  have slZero (B : Sl₂) : (even (0, B)).1 = 0 := by
    let M := (even (0, B)).1
    have hcomm (A : So 7) : g A * M = M * g A := by
      have hp : ⁅(A, (0 : Sl₂)), (0, B)⁆ = (0 : FEven) := by simp [LieAlgebra.Prod.bracket_apply]
      have hz := congrArg Prod.fst (hEE (A, 0) (0, B))
      simp only [hp, map_zero, Prod.fst_zero] at hz
      exact sub_eq_zero.mp hz.symm
    have hC (A : So 7) : spin A * (Q * M * P) = (Q * M * P) * spin A := by
      calc
        _ = (Q * g A) * M * P := by rw [← mul_assoc, ← mul_assoc, hQ]
        _ = (Q * M) * (g A * P) := by simp [mul_assoc, hcomm A]
        _ = _ := by rw [← hP]; simp only [mul_assoc]
    let c := (Q * M * P) 0 0
    have hsc : Q * M * P = c • 1 := commutesWithSpinScalar _ hC
    have hmeq : M = c • (1 : Mat 8 8) := by
      calc
        M = P * (Q * M * P) * Q := by
          calc
            M = (P * Q) * M * (P * Q) := by rw [hPQ, one_mul, mul_one]
            _ = _ := by simp only [mul_assoc]
        P * (Q * M * P) * Q = P * (c • 1) * Q := by
          exact congrArg (fun N : Mat 8 8 => P * N * Q) hsc
        _ = _ := by rw [mul_smul_comm, smul_mul_assoc, mul_one, hPQ]
    have hm := (he (0,B)).1
    change Mᵀ = -M at hm
    rw [hmeq, Matrix.transpose_smul, Matrix.transpose_one] at hm
    have hh := congrArg (fun R : Mat 8 8 => R 0 0) hm
    have hval : c = 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
        Matrix.neg_apply] at hh
      linear_combination (1 / 2 : ℂ) * hh
    change M = 0
    rw [hmeq, hval, zero_smul]
  let A := (fOdd testOdd testOdd).1
  have hIg : g A = (odd testOdd) * lower (odd testOdd) +
      (odd testOdd) * lower (odd testOdd) := by
    have hd : fOdd testOdd testOdd = (A, 0) + (0, (fOdd testOdd testOdd).2) := by
      ext <;> simp [A]
    have h := congrArg Prod.fst (hOO testOdd testOdd)
    change (even (fOdd testOdd testOdd)).1 = _ at h
    rw [hd, map_add] at h
    change g A + (even (0, (fOdd testOdd testOdd).2)).1 = _ at h
    rw [slZero, add_zero] at h
    exact h
  let B := odd testOdd
  have hsmall : (g A).rank ≤ 4 := by
    have htwo : g A = (B + B) * lower B := by
      rw [Matrix.add_mul]
      exact hIg
    rw [htwo]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  have hlarge : 8 ≤ (g A).rank := by
    have hconj : spin A = Q * g A * P := by
      rw [mul_assoc, ← hP, ← mul_assoc, hQP, one_mul]
    let U := (2 / 3 : ℂ) • castRing inverseInt
    calc
      8 = (1 : Mat 8 8).rank := by simp
      _ = (spin A * U).rank := congrArg Matrix.rank testSpinRightInv.symm
      _ ≤ (spin A).rank := Matrix.rank_mul_le_left _ _
      _ = (Q * g A * P).rank := congrArg Matrix.rank hconj
      _ ≤ (Q * g A).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (g A).rank := Matrix.rank_mul_le_right _ _
  omega

end

end OMA.P_mo_111110

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111110.main) := by
  rintro ⟨even, odd, _, hi, he, hEE, hEO, hOO, _, _⟩
  exact OMA.P_mo_111110.noComplexEmbedding even odd hi he hEE hEO hOO
